-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Model
public import QuarticField.Coordinates
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section
noncomputable section
namespace Ordered.Smoothing

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

open scoped Classical

variable {W : Set Space} {P T : State}

/-! A realization with simultaneous control on one chart.

The reference law is a pushforward from distributions. Absolute continuity
transfers the countably many data for reconstructing their continuous
version. We replace local coordinates only. Equality in law of the *whole*
field follows from coordinatewise equality almost surely, preserving all
correlations with arbitrary exterior values. -/

abbrev Readings (W : Set Space) := ↥(regionTests W) → ℝ

def Controlled (x : Readings W) : Prop :=
  ∃ C : ℝ, ∀ i j, dist (x i) (x j) ≤ C * dist (jet i.val) (jet j.val)

theorem controlled_observe (hW : Bornology.IsBounded W) (X : SobolevField) :
    Controlled (observe W X.val) := by
  obtain ⟨C, _, hc⟩ := X.property.2.2 _ hW.isCompact_closure
  refine ⟨C, fun i j => ?_⟩
  rw [Real.dist_eq]
  exact hc _ (i.property.trans subset_closure) _ (j.property.trans subset_closure)

private theorem dense_tests (hW : Bornology.IsBounded W) :
    ∃ a : ℕ → ↥(regionTests W), ∀ i : ↥(regionTests W), ∃ b : ℕ → ℕ,
      Tendsto (fun k => jet (a (b k)).val) atTop (𝓝 (jet i.val)) := by
  obtain ⟨R, hR⟩ := hW.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hz : ∃ i : ↥(regionTests W), i.val = 0 :=
    ⟨⟨0, by simp [regionTests]⟩, rfl⟩
  obtain ⟨a, _, ha⟩ := Coordinates.family Subtype.val hz N
  exact ⟨a, fun i => ha i (i.property.trans
    (hR.trans (Metric.closedBall_subset_closedBall hN.le)))⟩

/-- A Borel reconstruction which always yields a jet-Lipschitz reading,
including on exceptional data, and fixes every such reading. -/
theorem reconstruction (hW : Bornology.IsBounded W) :
    ∃ D : Readings W → Readings W, Measurable D ∧
      (∀ x, Controlled (D x)) ∧ ∀ x, Controlled x → D x = x := by
  obtain ⟨a, ha⟩ := dense_tests hW
  choose b hb using ha
  let ok : Set (Readings W) := {x | ∃ n : ℕ, ∀ i j : ℕ,
    dist (x (a i)) (x (a j)) ≤ (n : ℝ) * dist (jet (a i).val) (jet (a j).val)}
  have hm : MeasurableSet ok := by
    simp only [ok, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => measurableSet_le
        ((measurable_pi_apply _).dist (measurable_pi_apply _)) measurable_const
  let d : Readings W → Readings W :=
    fun x i => limsup (fun k => x (a (b i k))) atTop
  refine ⟨ok.indicator d, Measurable.indicator ?_ hm, ?_, ?_⟩
  · exact Measurable.of_eval fun i => Measurable.limsup fun k => measurable_pi_apply _
  · intro x
    by_cases hx : x ∈ ok
    · rw [indicator_of_mem hx]
      obtain ⟨n, hn⟩ := hx
      have hl (i : ↥(regionTests W)) :
          Tendsto (fun k => x (a (b i k))) atTop (𝓝 (d x i)) := by
        have hc : CauchySeq (fun k => x (a (b i k))) := by
          rw [cauchySeq_iff_tendsto_dist_atTop_0]
          have h := (cauchySeq_iff_tendsto_dist_atTop_0.mp
            (hb i).cauchySeq).const_mul (n : ℝ)
          rw [mul_zero] at h
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
            (fun _ => dist_nonneg) (fun _ => hn _ _)
        obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
        simpa only [d, hy.limsup_eq] using hy
      exact ⟨n, fun i j => le_of_tendsto_of_tendsto
        ((hl i).dist (hl j)) (((hb i).dist (hb j)).const_mul (n : ℝ))
        (.of_forall fun k => hn _ _)⟩
    · rw [indicator_of_notMem hx]
      exact ⟨0, by simp⟩
  · rintro x ⟨C, hc⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hx : x ∈ ok := ⟨n, fun i j => (hc _ _).trans
      (mul_le_mul_of_nonneg_right hn.le dist_nonneg)⟩
    rw [indicator_of_mem hx]
    funext i
    apply Tendsto.limsup_eq
    rw [tendsto_iff_dist_tendsto_zero]
    have h := (tendsto_iff_dist_tendsto_zero.mp (hb i)).const_mul C
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => dist_nonneg) (fun _ => hc _ _)

/-- The realization need not assert any regularity outside the chart. -/
def localFields (W : Set Space) := {X : Field | Controlled (observe W X)}

theorem realization (hW : Bornology.IsBounded W) (hT : FieldLaw T)
    (hac : marginal P W ≪ marginal T W) :
    ∃ ν : ProbabilityMeasure ↥(localFields W), ν.map Subtype.val = P := by
  obtain ⟨D, hm, hD, he⟩ := reconstruction hW
  let R : Field → Field := fun X f =>
    if hf : f ∈ regionTests W then D (observe W X) ⟨f, hf⟩ else X f
  have hmR : Measurable R := by
    apply Measurable.of_eval
    intro f
    by_cases hf : f ∈ regionTests W
    · simp only [R, dite_eq_left hf]
      exact (measurable_pi_apply _).comp (hm.comp (measurable_observe W))
    · simp only [R, dite_eq_right hf]
      exact measurable_pi_apply _
  have hR (X : Field) : R X ∈ localFields W := by
    change Controlled (observe W (R X))
    have h : observe W (R X) = D (observe W X) := by
      funext i
      simp only [observe, R, dite_eq_left i.property]
    exact h.symm ▸ hD _
  let r : Field → ↥(localFields W) := fun X => ⟨R X, hR X⟩
  have hr : Measurable r := hmR.subtype_mk
  have heq (f : Test) : (fun X => R X f) =ᵐ[P.toMeasure] fun X => X f := by
    by_cases hf : f ∈ regionTests W
    · let i : ↥(regionTests W) := ⟨f, hf⟩
      have ht : ∀ᵐ x ∂marginal T W, D x i = x i := by
        obtain ⟨ν, rfl⟩ := hT
        unfold marginal
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_observe W)
          measurable_subtypeVal]
        apply (ae_map_iff ((measurable_observe W).comp measurable_subtypeVal).aemeasurable
          (measurableSet_eq_fun ((measurable_pi_apply i).comp hm) (measurable_pi_apply i))).mpr
        exact .of_forall fun X => congrFun (he _ (controlled_observe hW X)) i
      filter_upwards [ae_of_ae_map (measurable_observe W).aemeasurable
        (hac.ae_le ht)] with X hX
      simp only [R, dite_eq_left hf]
      exact hX
    · simp only [R, dite_eq_right hf]
      exact .rfl
  refine ⟨P.map r, ?_⟩
  apply Subtype.ext
  change (P.map r).toMeasure.map Subtype.val = P.toMeasure
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_subtypeVal hr]
  exact (ProbabilityTheory.map_eq_of_forall_ae_eq
    (X := fun f X => R X f) (Y := fun f (X : Field) => X f)
    hmR.aemeasurable measurable_id.aemeasurable heq).trans Measure.map_id

end Ordered.Smoothing
end
