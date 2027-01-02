-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinSource

/-! Identify the independent observation noise with Mathlib's product
of centered real Gaussians. The equality is for the entire law. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal NNReal Real

variable {I : Type} [Fintype I] {w : I → ℝ}
namespace Noise

def var (w : I → ℝ) (i : I) : ℝ≥0 := Real.toNNReal (w i)⁻¹

omit [Fintype I] in
lemma var_val (hw : ∀ i, 0 < w i) (i : I) : (var w i : ℝ) = (w i)⁻¹ :=
  Real.coe_toNNReal _ (inv_pos.mpr (hw i)).le

omit [Fintype I] in
lemma var_pos (hw : ∀ i, 0 < w i) (i : I) : 0 < var w i :=
  Real.toNNReal_pos.mpr (inv_pos.mpr (hw i))

lemma factor (hw : ∀ i, 0 < w i) (x : I → ℝ) :
    pdf w x = ∏ i, gaussianPDFReal 0 (var w i) (x i) := by
  let c := ∏ i, (Real.sqrt (2 * π * (var w i : ℝ)))⁻¹
  have he (y : I → ℝ) : (∏ i, gaussianPDFReal 0 (var w i) (y i)) = c * raw w y := by
    simp only [gaussianPDFReal,sub_zero,Finset.prod_mul_distrib,← Real.exp_sum]
    refine congrArg (c * ·) (congrArg Real.exp ?_)
    rw [energy,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [var_val hw]
    field_simp [(hw i).ne']
  have hn : c * norm w = 1 := by
    rw [norm,← integral_const_mul]
    simp_rw [← he]
    rw [integral_fintype_prod_volume_eq_prod (fun i => gaussianPDFReal 0 (var w i))]
    simp only [fun i => integral_gaussianPDFReal_eq_one 0 (var_pos hw i).ne',Finset.prod_const_one]
  rw [he,pdf,← eq_inv_of_mul_eq_one_left hn]

omit [Fintype I] in
lemma of_prod (f : I → ℝ) (hp : ∀ i, 0 ≤ f i) (s : Finset I) :
    ENNReal.ofReal (∏ i ∈ s, f i) = ∏ i ∈ s, ENNReal.ofReal (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,ENNReal.ofReal_mul (hp i),ih]

theorem gaussian (hw : ∀ i, 0 < w i) :
    law w = Measure.pi (fun i => gaussianReal 0 (var w i)) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hi : Integrable (pdf w) := (raw_int hw).const_mul _
  rw [law,withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ fun x => (pdf_pos hw x).le)]
  simp_rw [factor hw]
  rw [volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i => gaussianPDFReal 0 (var w i))]
  simp_rw [fun i => gaussianReal_apply_eq_integral 0 (var_pos hw i).ne' (s i)]
  exact of_prod _ (fun i => integral_nonneg (gaussianPDFReal_nonneg _ _)) _

theorem independent (hw : ∀ i, 0 < w i) :
    iIndepFun (fun i (z : I → ℝ) => z i) (law w) := by
  rw [gaussian hw]
  exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

theorem coordinate (hw : ∀ i, 0 < w i) (i : I) :
    (law w).map (fun z => z i) = gaussianReal 0 (var w i) := by
  rw [gaussian hw]
  exact (measurePreserving_eval (fun j => gaussianReal 0 (var w j)) i).map_eq

end Noise

theorem Channel.vector_independent (d : Channel I) :
    IndepFun (fun z => fun i => Channel.Z i z) (fun z => fun i => d.X i z) d.joint := by
  have := Noise.prob d.volume_pos
  have hf : Measurable (fun x => fun i => d.center i x) :=
    Measurable.of_eval (fun i => d.center_meas i)
  exact (indepFun_prod hf
    (measurable_id : Measurable (id : (I → ℝ) → I → ℝ))).symm

theorem Channel.gaussian (d : Channel I) :
    d.joint = d.prior.prod (Measure.pi (fun i => gaussianReal 0 (Noise.var d.w i))) := by
  rw [Channel.joint,Noise.gaussian d.volume_pos]

variable {k r u : I → ℝ} {L : I → I → ℝ} {k₁ a₀ : ℝ}

theorem observation_law (hw : ∀ i, 0 < w i) (hL : Thermal.GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (hu : ∀ i, k i ≤ k₁)
    (hr : ∀ i, r i - u i ∈ Icc 0 a₀) (k₀ : ℝ) (hd : 0 < a₀ → Mixed w k r L)
    (a : ℝ) (ha : a ∈ Icc 0 a₀) :
    ((ofMixed hw hL hk hu hr k₀ hd).observation a ha).μ.toMeasure =
      (gas w k r L (Thermal.lowMassField k₀ a₀) a).prod
        (Measure.pi (fun i => gaussianReal 0 (Noise.var w i))) :=
  (channel hw hL hk r (Thermal.lowMassField k₀ a₀) ha.1).gaussian

theorem observation_variables (hw : ∀ i, 0 < w i) (hL : Thermal.GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (hu : ∀ i, k i ≤ k₁)
    (hr : ∀ i, r i - u i ∈ Icc 0 a₀) (k₀ : ℝ) (hd : 0 < a₀ → Mixed w k r L)
    (a : ℝ) (ha : a ∈ Icc 0 a₀) :
    let D := (ofMixed hw hL hk hu hr k₀ hd).observation a ha
    let d := channel hw hL hk r (Thermal.lowMassField k₀ a₀) ha.1
    D.X = d.X ∧ D.Z = Channel.Z ∧ D.f = d.regression ∧ D.K = d.K :=
  ⟨rfl,rfl,rfl,rfl⟩

end Ordered.PhysicalSpin
end
