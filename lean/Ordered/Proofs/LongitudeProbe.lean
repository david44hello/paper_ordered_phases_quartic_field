-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeChangeLoop

/-! Fixed ring count. Simultaneously average one density and a bounded
linear probe. The two terms are evaluated on the same random field. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace Ordered.Longitude

structure Probe (T : Type) [MeasurableSpace T] where
  read : T → ℝ
  meas : Measurable read
  cap : ℝ
  bound : ∀ t, |read t| ≤ cap

namespace GaussianSites
variable {T : Type} [MeasurableSpace T] {X : Interaction} (F : GaussianSites T X)
    (ν : Measure T) [IsProbabilityMeasure ν] (p : Probe T)

def observed (z : X.Ω) (t : T) := p.read t * F.φ z t

def smear (z : X.Ω) := ∫ t, F.observed p z t ∂ν

theorem obs_meas : Measurable (Function.uncurry (F.observed p)) :=
  (p.meas.comp measurable_snd).mul F.field_meas

theorem smear_meas : Measurable (F.smear ν p) :=
  (F.obs_meas p).stronglyMeasurable.integral_prod_right'.measurable

theorem obs_second (t : T) :
    Mean X.μ (fun z => F.observed p z t ^ 2) ((p.read t)^2 * F.K t t) := by
  refine ((F.mean_product t t).scale ((p.read t)^2)).congr (fun z => ?_) ?_
  · unfold observed; ring
  unfold selfCov; ring

def linear {C : ℝ} (h : F.dataBound C) : Average.Process T X (p.cap^2 * C) where
  f := F.observed p
  meas := F.obs_meas p
  sq_int t := (F.obs_second p t).integrable
  sq_bound t := by
    rw [(F.obs_second p t).value]
    have h₁ := (h t).2.2.2.2
    have he := pow_le_pow_left₀ (abs_nonneg _) (p.bound t) 2
    rw [sq_abs] at he
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right he ((abs_nonneg _).trans h₁))

theorem obs_int {C : ℝ} (h : F.dataBound C) :
    ∀ᵐ z ∂X.μ, Integrable (F.observed p z) ν :=
  ((F.linear p h).joint ν).prod_right_ae

variable (c : ℝ)

def blend {C D : ℝ} (h : F.dataBound C) (hs : F.secondBound D) :
    Average.Process T X (2*c^2*D+2*(p.cap^2*C)) := by
  let Y := F.linear p h
  let Z := F.process hs
  let f := fun z t => c * F.density z t + F.observed p z t
  have hm : Measurable (Function.uncurry f) :=
    (measurable_const.mul F.site_meas).add (F.obs_meas p)
  let g := fun t z => 2*c^2*(Z.f z t)^2 + 2*(Y.f z t)^2
  have hi (t) : Integrable (g t) X.μ :=
    ((Z.sq_int t).const_mul _).add ((Y.sq_int t).const_mul _)
  have he (t z) : (f z t)^2 ≤ g t z := by
    change (c * F.density z t + F.observed p z t)^2 ≤
      2*c^2*(F.density z t)^2 + 2*(F.observed p z t)^2
    linarith [sq_nonneg (c * F.density z t - F.observed p z t)]
  have hk (t) : Integrable (fun z => (f z t)^2) X.μ := by
    refine (hi t).mono'
      (((hm.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact he t z
  refine ⟨f,hm,hk,fun t => (integral_mono (hk t) (hi t) (he t)).trans ?_⟩
  unfold g
  rw [integral_add ((Z.sq_int t).const_mul _) ((Y.sq_int t).const_mul _),
    integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Z.sq_bound t) (by positivity))
    (mul_le_mul_of_nonneg_left (Y.sq_bound t) two_pos.le)

theorem blend_avg {C D : ℝ} (h : F.dataBound C) (hs : F.secondBound D) :
    (F.blend p c h hs).avg ν =ᵐ[X.μ] fun z => c*F.action ν z + F.smear ν p z := by
  have hi : ∀ᵐ z ∂X.μ, Integrable (F.density z) ν := ((F.process hs).joint ν).prod_right_ae
  filter_upwards [hi,F.obs_int ν p h] with z hz hy
  change (∫ t, c*F.density z t + F.observed p z t ∂ν) = _
  rw [integral_add (hz.const_mul c) hy,integral_const_mul]
  rfl

end GaussianSites
end Ordered.Longitude
end
