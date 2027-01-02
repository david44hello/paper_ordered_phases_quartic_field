-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleMeshGraph

/-! The physical quartic Gibbs measure transforms by field scaling. The constant from Lebesgue measure cancels in every normalized integral. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
namespace Conformal
variable {G : Mesh I} {f : I → ℝ} {k₀ : I → ℝ}

def change (hf : ∀ i, 0 < f i) : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) where
  toFun := Mesh.liftField f
  invFun x i := x i / √(f i)
  left_inv x := by
    ext i
    exact mul_div_cancel_left₀ _ (sqrt_pos.mpr (hf i)).ne'
  right_inv x := by
    ext i
    exact mul_div_cancel₀ _ (sqrt_pos.mpr (hf i)).ne'
  map_add' x y := by ext i; simp [Mesh.liftField,mul_add]
  map_smul' x y := by ext i; simp [Mesh.liftField,mul_left_comm]

lemma scaled_volume (hf : ∀ i, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : (I → ℝ) → ℝ, Measurable F →
      (∫ x, F (Mesh.liftField f x)) = c * ∫ x, F x := by
  let e := (change hf).toContinuousLinearEquiv
  let μ := (volume : Measure (I → ℝ)).map e
  let ν := (volume : Measure (I → ℝ))
  let _ : Measure.IsAddHaarMeasure μ := e.isAddHaarMeasure_map volume
  let c := Measure.addHaarScalarFactor μ ν
  have ha : μ = c • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  refine ⟨(c:ℝ),?_,fun F hF => ?_⟩
  · exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  · change (∫ x, F (e x)) = _
    rw [← integral_map e.continuous.measurable.aemeasurable hF.aestronglyMeasurable]
    change (∫ y, F y ∂μ) = _
    rw [ha,integral_smul_nnreal_measure]
    rfl

def weight (G : Mesh I) (k m x : I → ℝ) := exp (-G.action k m x)

def gas (G : Mesh I) (k m : I → ℝ) := PhysicalSpin.gas G.w k m G.matrix 0 0

lemma weight_eq (hv : G.Valid) (k m : I → ℝ) :
    PhysicalSpin.physicalWeight G.w k m G.matrix 0 0 = weight G k m := by
  funext x
  rw [PhysicalSpin.physicalWeight,Thermal.Kinetic.quadratic hv.graph,weight]
  congr 1
  simp only [G.matrix_action,Mesh.action,zero_mul,sub_zero,Finset.sum_div,← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma gas_mean (hv : G.Valid) (hk : ∀ i, 0 < k₀ i) (m : I → ℝ) (F : (I → ℝ) → ℝ) :
    (∫ x, F x ∂gas G k₀ m) =
      (∫ x, F x * weight G k₀ m x) / (∫ x, weight G k₀ m x) := by
  rw [gas,PhysicalSpin.gas_integral hv.pos hv.graph hk,weight_eq hv]

lemma weight_meas (G : Mesh I) (k m : I → ℝ) : Measurable (weight G k m) := by
  unfold weight Mesh.action Mesh.lap
  fun_prop

def coupling (f k : I → ℝ) (i : I) := k i / f i

def mass (G : Mesh I) (f m : I → ℝ) (i : I) := G.pot f i + (m i - 1) / f i ^ 2

theorem weight_change (hf : ∀ i, 0 < f i) (k m x : I → ℝ) :
    weight G k m (Mesh.liftField f x) = weight (G.change f) (coupling f k) (mass G f m) x :=
  congrArg (fun y => exp (-y)) (G.action_change f hf k m x)

theorem law (hv : G.Valid) (hf : ∀ i, 0 < f i) (hk : ∀ i, 0 < k₀ i) (m : I → ℝ) :
    (gas (G.change f) (coupling f k₀) (mass G f m)).map (Mesh.liftField f) = gas G k₀ m := by
  have hk' : ∀ i, 0 < coupling f k₀ i := fun i => div_pos (hk i) (hf i)
  have hm : Measurable (Mesh.liftField f) := (change hf).toContinuousLinearEquiv.continuous.measurable
  have h₀ : IsProbabilityMeasure (gas G k₀ m) := PhysicalSpin.gas_prob hv.pos hk _ _
  have h₁ : IsProbabilityMeasure (gas (G.change f) (coupling f k₀) (mass G f m)) :=
    PhysicalSpin.gas_prob (hv.change hf).pos hk' _ _
  have h₂ := (Measure.isProbabilityMeasure_map_iff (μ := gas (G.change f)
    (coupling f k₀) (mass G f m)) hm.aemeasurable).mpr h₁
  obtain ⟨c,hc,h⟩ := scaled_volume hf
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable,
    gas_mean (hv.change hf) hk',gas_mean hv hk]
  have he := h (fun y => F y * weight G k₀ m y) (F.continuous.measurable.mul (weight_meas ..))
  have hd := h (weight G k₀ m) (weight_meas ..)
  simp_rw [weight_change hf] at he hd
  rw [he,hd,mul_div_mul_left _ _ hc.ne']

end Conformal

end Ordered.ScaleEvolution
end
