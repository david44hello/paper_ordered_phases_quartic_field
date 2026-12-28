-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTransferBridge
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Ordered.Proofs.SlabTransferNetwork

/-! Section 24. Strong continuity for jointly measurable circle actions. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.SlabTransfer
open Angular PairEntropy

variable {X Y S T Ω : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure X} {ν : Measure Y} {σ : Measure S} {τ : Measure T}

open scoped Real
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

abbrev circle : Measure Angle := AddCircle.haarAddCircle

theorem diff_sq (g : H μ) {r s : S → X} (hr : MeasurePreserving r σ μ)
    (hs : MeasurePreserving s σ μ) :
    (∫ z, ‖g (r z) - g (s z)‖ ^ 2 ∂σ) =
      ‖Lp.compMeasurePreserving r hr g - Lp.compMeasurePreserving s hs g‖ ^ 2 := by
  rw [l2_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving g hr, Lp.coeFn_compMeasurePreserving g hs,
    Lp.coeFn_sub (Lp.compMeasurePreserving r hr g) (Lp.compMeasurePreserving s hs g)]
    with z hz hz' he
  rw [he, Pi.sub_apply, hz, hz']
  rfl

def shift : C(Angle, C(Angle,Angle)) :=
  (⟨fun p : Angle × Angle => p.2 + p.1, continuous_snd.add continuous_fst⟩ :
    C(Angle × Angle,Angle)).curry

theorem shift_mp (t : Angle) : MeasurePreserving (shift t) circle circle :=
  measurePreserving_add_right circle t

def translate (v : H circle) (t : Angle) :=
  Lp.compMeasurePreserving (shift t) (shift_mp t) v

theorem translate_continuous (v : H circle) : Continuous (translate v) :=
  continuous_const.compMeasurePreservingLp shift.continuous shift_mp (by simp)

theorem translation_identity {f : Angle → ℂ} (hf : MemLp f 2 circle) (t a : Angle) :
    (∫ θ, ‖f (θ + t) - f (θ + a)‖ ^ 2 ∂circle) =
      ‖translate (hf.toLp _) t - translate (hf.toLp _) a‖ ^ 2 := by
  refine Eq.trans ?_ (diff_sq _ (shift_mp t) (shift_mp a))
  apply integral_congr_ae
  filter_upwards [(shift_mp t).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp,
    (shift_mp a).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp] with θ ht ha
  simp only [Function.comp_apply] at ht ha
  rw [ht,ha]
  rfl

theorem translation_bound {f : Angle → ℂ} (hf : MemLp f 2 circle) (t a : Angle) :
    ‖∫ θ, ‖f (θ + t) - f (θ + a)‖ ^ 2 ∂circle‖ ≤ 4 * ∫ θ, ‖f θ‖ ^ 2 ∂circle := by
  let v := hf.toLp f
  have he : (∫ θ, ‖f θ‖ ^ 2 ∂circle) = ‖v‖ ^ 2 := by
    rw [l2_sq]
    exact integral_congr_ae (hf.coeFn_toLp.symm.fun_comp fun z => ‖z‖ ^ 2)
  rw [translation_identity hf, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), he]
  have h := norm_sub_le (translate v t) (translate v a)
  have hv (x) : ‖translate v x‖ = ‖v‖ := Lp.norm_compMeasurePreserving v (shift_mp x)
  rw [hv,hv] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)

theorem translation_limit {f : Angle → ℂ} (hf : MemLp f 2 circle) (a : Angle) :
    Tendsto (fun t => ∫ θ, ‖f (θ + t) - f (θ + a)‖ ^ 2 ∂circle) (𝓝 a) (𝓝 0) := by
  simp_rw [translation_identity hf]
  have h := (((translate_continuous (hf.toLp _)).sub
    (continuous_const (y := translate (hf.toLp _) a))).norm.pow 2).tendsto a
  simpa [Pi.pow_def] using h

section Orbit

variable (σ : Measure S) (U : Angle → S → S)
  (mp : ∀ t, MeasurePreserving (U t) σ σ)
  (meas : Measurable (Function.uncurry U))
  (add : ∀ t u, U (t+u) = U u ∘ U t)

def atAngle (U : Angle → S → S) (t : Angle) (p : Angle × S) := U (p.1 + t) p.2

include meas mp in
theorem atAngle_mp [SFinite σ] (t : Angle) : MeasurePreserving (atAngle U t) (circle.prod σ) σ := by
  have hm : Measurable (atAngle U t) :=
    meas.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  refine ⟨hm,Measure.ext_of_lintegral _ ?_⟩
  intro h hh
  rw [lintegral_map hh hm]
  change (∫⁻ p, (h ∘ atAngle U t) p ∂circle.prod σ) = _
  rw [lintegral_prod _ (hh.comp hm).aemeasurable]
  change (∫⁻ θ, ∫⁻ s, h (U (θ + t) s) ∂σ ∂circle) = _
  simp_rw [fun θ => (mp (θ + t)).lintegral_comp hh]
  simp

variable [SFinite σ]

include mp meas in
theorem orbit_mem (v : H σ) : ∀ᵐ s ∂σ, MemLp (fun θ => v (U θ s)) 2 circle := by
  have hm := (Lp.memLp v).comp_measurePreserving (atAngle_mp σ U mp meas 0)
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  filter_upwards [hi.prod_left_ae] with s hs
  have hmeas : Measurable (fun θ => v (U θ s)) :=
    (Lp.stronglyMeasurable v).measurable.comp
      (meas.comp (measurable_id.prodMk measurable_const))
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  simpa only [Function.comp_apply, atAngle, add_zero] using hs

include mp meas add in
theorem orbital_identity (v : H σ) (t a : Angle) :
    (∫ s, ∫ θ, ‖v (U (θ+t) s) - v (U (θ+a) s)‖ ^ 2 ∂circle ∂σ) =
      ‖Lp.compMeasurePreserving (U t) (mp t) v - Lp.compMeasurePreserving (U a) (mp a) v‖ ^ 2 := by
  let D := fun p : Angle × S => ‖v (atAngle U t p) - v (atAngle U a p)‖ ^ 2
  let F := fun s => ‖v (U t s) - v (U a s)‖ ^ 2
  have hm : Measurable F :=
    (((Lp.stronglyMeasurable v).measurable.comp (mp t).measurable).sub
      ((Lp.stronglyMeasurable v).measurable.comp (mp a).measurable)).norm.pow_const 2
  have h := ((Lp.memLp v).comp_measurePreserving (atAngle_mp σ U mp meas t)).sub
    ((Lp.memLp v).comp_measurePreserving (atAngle_mp σ U mp meas a))
  have hi : Integrable D (circle.prod σ) :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have eq (θ : Angle) : (∫ s, D (θ,s) ∂σ) = ∫ s, F s ∂σ := by
    have e := integral_map (μ := σ) (mp θ).measurable.aemeasurable hm.aestronglyMeasurable
    rw [(mp θ).map_eq] at e
    simpa only [D,atAngle,add θ t,add θ a,Function.comp_apply,F] using e.symm
  refine (integral_prod_symm D hi).symm.trans ?_
  rw [integral_prod D hi]
  simp_rw [eq]
  rw [integral_const, probReal_univ, one_smul]
  exact diff_sq v (mp t) (mp a)

include mp meas add in
/-- Strong continuity follows from joint measurability, with no topology
or countable-generation requirement on the slab space. For almost every s,
the orbit belongs to L² of the circle. Average the displacement over a
common translation, then use strong continuity on the circle and dominated
convergence over s. -/
theorem strong_continuity (v : H σ) :
    Continuous (fun t => Lp.compMeasurePreserving (U t) (mp t) v) := by
  rw [continuous_iff_continuousAt]
  intro a
  let b := fun s => 4 * ∫ θ, ‖v (U θ s)‖ ^ 2 ∂circle
  let D := fun (t : Angle) (s : S) => ∫ θ, ‖v (U (θ+t) s) - v (U (θ+a) s)‖ ^ 2 ∂circle
  have hi : Integrable b σ := by
    have hm := (Lp.memLp v).comp_measurePreserving (atAngle_mp σ U mp meas 0)
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    simpa only [b, Function.comp_apply, atAngle, add_zero] using
      hi.integral_prod_right.const_mul (4 : ℝ)
  have hmeas (t : Angle) : AEStronglyMeasurable (D t) σ := by
    have hm := ((Lp.memLp v).comp_measurePreserving (atAngle_mp σ U mp meas t)).sub
      ((Lp.memLp v).comp_measurePreserving (atAngle_mp σ U mp meas a))
    exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp
      hm).integral_prod_right.aestronglyMeasurable
  have hv := orbit_mem σ U mp meas v
  have ht : Tendsto (fun t => ∫ s, D t s ∂σ) (𝓝 a) (𝓝 (∫ _s, (0 : ℝ) ∂σ)) :=
    tendsto_integral_filter_of_dominated_convergence (F := D) (f := fun _ => 0)
      b (Eventually.of_forall hmeas) (Eventually.of_forall fun t =>
        hv.mono fun _ hs => translation_bound hs t a) hi
      (hv.mono fun _ hs => translation_limit hs a)
  simp only [integral_zero,D,orbital_identity σ U mp meas add] at ht
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

end Orbit

def rotationOfMeasurable [IsProbabilityMeasure σ] (U : Angle → S → S)
    (mp : ∀ θ, MeasurePreserving (U θ) σ σ) (meas : Measurable (Function.uncurry U))
    (zero : U 0 = id) (add : ∀ θ φ, U (θ+φ) = U φ ∘ U θ) :
    SlabRotation σ where
  U := U
  preserves := mp
  zero := zero
  add := add
  continuous := strong_continuity σ U mp meas add

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K : X × Y → ℝ} {G : H ν →L[ℂ] H μ}
  {R : SlabRotation μ} {U : SlabRotation ν} {d : EndpointLaw σ μ ν K}

/-- Complete single-site constructor. Only a joint measurable rotation action,
the projected endpoint law, nonvanishing, and one complex integral contraction
are required. In particular no weighted continuity, reverse-operator bounds
or angular estimates are needed on a retained interval. -/
def Symmetry.site (A : Symmetry d R U) (n : ℕ)
    (meas : Measurable (Function.uncurry A.act)) (hne : σ ≠ 0)
    (h : Represents K G) (hn : ∀ v, ‖G v‖ ≤ ‖v‖) : Site n σ μ ν :=
  let b := A.bridge h hn hne
  let w := (A.blocks h hn).scaling n
  let a := A.action h hn hne
  b.site w a (strong_continuity (base (b.scaled w)).toMeasure A.act
    (a.preserves_prob w) meas A.add)

end Ordered.SlabTransfer
end
