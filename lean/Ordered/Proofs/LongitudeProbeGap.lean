-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeProbe

/-! The free observation error is controlled by the covariance of the
omitted modes. The same row estimate already controls the Wick density. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace Ordered.Longitude

theorem GaussianPair.mean_xy {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : Ω → ℝ} {a b c : ℝ} (h : GaussianPair μ x y a b c) :
    Mean μ (fun z => x z*y z) c := by
  refine ((((h.moment 1 1 2).sub (h.left 2)).sub (h.right 2)).scale (1/2)).congr
    (fun z => by ring) ?_
  norm_num [gaussMoment]
  ring

namespace GaussianSites
variable {T : Type} [MeasurableSpace T] {X : Interaction} (F G : GaussianSites T X)
    (ν : Measure T) [IsProbabilityMeasure ν] (p : Probe T)

def increment (z : X.Ω) (t : T) := F.observed p z t - G.observed p z t
def delta (t s : T) := p.read t * p.read s * (F.selfCov t s - G.selfCov t s)

theorem increment_mean (h : F.Coupled G G.selfCov) (t s : T) :
    Mean X.μ (fun z => F.increment G p z t * F.increment G p z s) (F.delta G p t s) := by
  have h₁ := F.mean_product t s
  have h₂ := (h t s).mean_xy
  have h₃ := (h s t).symm.mean_xy
  have h₄ := G.mean_product t s
  refine ((((h₁.sub h₂).sub h₃).add h₄).scale (p.read t * p.read s)).congr
    (fun z => ?_) ?_
  · unfold increment observed; ring
  unfold delta selfCov
  ring

variable {A B δ M : ℝ}

def diffProcess (h : F.Coupled G G.selfCov) (hf : F.dataBound A) (hg : G.dataBound B) :
    Average.Process T X (2*(p.cap^2*A) + 2*(p.cap^2*B)) := by
  have he (t) : Integrable (fun z => F.increment G p z t ^ 2) X.μ := by
    simp only [sq]
    exact (F.increment_mean G p h t t).integrable
  refine ⟨F.increment G p,(F.obs_meas p).sub (G.obs_meas p),he,fun t => ?_⟩
  let Y := F.linear p hf
  let Z := G.linear p hg
  have hy := (Y.sq_int t).const_mul (2:ℝ)
  have hz := (Z.sq_int t).const_mul (2:ℝ)
  refine (integral_mono (he t) (hy.add hz) (fun z => ?_)).trans ?_
  · change (Y.f z t - Z.f z t)^2 ≤ 2 * (Y.f z t)^2 + 2 * (Z.f z t)^2
    linarith [sq_nonneg (Y.f z t + Z.f z t)]
  rw [integral_add' hy hz,integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Y.sq_bound t) two_pos.le)
    (mul_le_mul_of_nonneg_left (Z.sq_bound t) two_pos.le)

theorem delta_bound (hd : 0 < δ) (t s : T) :
    ‖F.delta G p t s‖ ≤ p.cap^2 * rowCost δ (F.selfCov t s) (G.selfCov t s) := by
  have hh (x y : ℝ) : |x-y| ≤ rowCost δ x y := by
    have he := sq_nonneg (|x-y|/δ-δ)
    rw [sub_sq,div_pow,sq_abs,mul_assoc (2:ℝ),div_mul_cancel₀ _ hd.ne'] at he
    unfold rowCost
    rw [div_pow]
    have hu : δ^2 ≤ δ^2 * (1 + x^2 + y^2 + x^6 + y^6) :=
      le_mul_of_one_le_right (sq_nonneg _) (by
        linarith [sq_nonneg x,sq_nonneg y,show 0 ≤ x^6 by positivity,show 0 ≤ y^6 by positivity])
    linarith [abs_nonneg (x-y)]
  rw [Real.norm_eq_abs,delta,abs_mul,abs_mul]
  have hp := (abs_nonneg _).trans (p.bound t)
  exact mul_le_mul (by rw [sq]; exact mul_le_mul (p.bound t) (p.bound s) (abs_nonneg _) hp)
    (hh _ _) (abs_nonneg _) (sq_nonneg _)

theorem smear_gap (h : F.Coupled G G.selfCov) (hf : F.dataBound A) (hg : G.dataBound B)
    (hd : 0 < δ) (hr : F.Rows G ν δ M) :
    Integrable (fun z => |F.smear ν p z - G.smear ν p z|^2) X.μ ∧
    (∫ z, |F.smear ν p z - G.smear ν p z|^2 ∂X.μ) ≤ p.cap^2*M*δ^2 := by
  let H := F.diffProcess G p h hf hg
  have he := H.avg_product ν H (F.increment_mean G p h)
  have ha : (fun z => |F.smear ν p z - G.smear ν p z|^2) =ᵐ[X.μ]
      fun z => H.avg ν z * H.avg ν z := by
    filter_upwards [F.obs_int ν p hf,G.obs_int ν p hg] with z hz hw
    have hv : H.avg ν z = F.smear ν p z - G.smear ν p z := integral_sub hz hw
    rw [hv,sq_abs,sq]
  refine ⟨he.integrable.congr ha.symm, ?_⟩
  rw [integral_congr_ae ha,he.value]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have ht (t : T) : ‖∫ s, F.delta G p t s ∂ν‖ ≤ p.cap^2*M*δ^2 := by
    refine (norm_integral_le_of_norm_le ((hr.integrable t).const_mul (p.cap^2))
      (ae_of_all _ fun s => F.delta_bound G p hd t s)).trans ?_
    rw [integral_const_mul,mul_assoc _ M]
    exact mul_le_mul_of_nonneg_left (hr.estimate t) (sq_nonneg _)
  simpa using! norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall ht)

end GaussianSites
end Ordered.Longitude
end
