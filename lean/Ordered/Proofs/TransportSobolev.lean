-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TransportGeometry

/-! The norm of a derivative in the model uses the lattice sup norm on
its arguments. A bounded operator estimate suffices for local H⁻³. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

namespace Ordered.Transport

variable (g : O) (h : E)

private theorem translate_derivative (f : Test) (v : Space) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y => f (y + v)) =
      fun y => iteratedFDeriv ℝ j f (y + v) := by
  induction j with
  | zero =>
    ext x m
    simp
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih, iteratedFDeriv_succ_eq_comp_left]
    funext x
    have hd := f.contDiff.differentiable_iteratedFDeriv (m := j) (by simp) (x + v)
    have he := (hd.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const v)).fderiv
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      congrArg (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => Space) ℝ).symm he

theorem pull_derivative (f : Test) (j : ℕ) (x : Space) :
    iteratedFDeriv ℝ j (pull g h f) x =
      (iteratedFDeriv ℝ j f (move g h x)).compContinuousLinearMap
        (fun _ => (linear g).toContinuousLinearMap) := by
  have he : ⇑(pull g h f) = (fun y => f (y + coord h)) ∘ (linear g).toContinuousLinearMap :=
    funext fun y => congrArg f (move_affine g h y)
  have hd : ContDiff ℝ ∞ (fun y : Space => f (y + coord h)) :=
    f.contDiff.comp (contDiff_id.add contDiff_const)
  rw [he, ContinuousLinearMap.iteratedFDeriv_comp_right _ hd x (by simp),
    translate_derivative, move_affine]
  rfl

private theorem jet_ae (f : Test) (j : Fin 4) :
    ⇑(jet f j) =ᵐ[volume] iteratedFDeriv ℝ j.val f :=
  MemLp.coeFn_toLp _

private theorem jet_sub_ae (f k : Test) (j : Fin 4) :
    ⇑(jet f j - jet k j) =ᵐ[volume]
      fun x => iteratedFDeriv ℝ j.val f x - iteratedFDeriv ℝ j.val k x := by
  filter_upwards [Lp.coeFn_sub (jet f j) (jet k j), jet_ae f j, jet_ae k j] with x hx hf hk
  rw [hx, Pi.sub_apply, hf, hk]

/-- Bound each component of the jet after the volume preserving change of variables. -/
theorem jet_component_le (f k : Test) (j : Fin 4) :
    ‖jet (pull g h f) j - jet (pull g h k) j‖ ≤
      ‖(linear g).toContinuousLinearMap‖ ^ j.val * ‖jet f j - jet k j‖ := by
  have hv := move_volume g h
  rw [← Lp.norm_compMeasurePreserving (jet f j - jet k j) hv]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [jet_sub_ae (pull g h f) (pull g h k) j,
    Lp.coeFn_compMeasurePreserving (jet f j - jet k j) hv,
    hv.quasiMeasurePreserving.ae (jet_sub_ae f k j)] with x hx hy hz
  rw [hx, hy, Function.comp_apply, hz, pull_derivative, pull_derivative, mul_comm]
  let d := iteratedFDeriv ℝ j.val f (move g h x) - iteratedFDeriv ℝ j.val k (move g h x)
  have hb := d.norm_compContinuousLinearMap_le (fun _ => (linear g).toContinuousLinearMap)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  exact hb

def jetBound : ℝ := ‖fun j : Fin 4 => ‖(linear g).toContinuousLinearMap‖ ^ j.val‖

theorem jet_dist_pull (f k : Test) :
    dist (jet (pull g h f)) (jet (pull g h k)) ≤ jetBound g * dist (jet f) (jet k) := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ?_
  intro j
  refine (jet_component_le g h f k j).trans (mul_le_mul ?_
    (norm_le_pi_norm (jet f - jet k) j) (norm_nonneg _) (norm_nonneg _))
  exact (le_abs_self _).trans (norm_le_pi_norm
    (fun i : Fin 4 => ‖(linear g).toContinuousLinearMap‖ ^ i.val) j)

theorem locallyHMinus3_act {X : Field} (hx : LocallyHMinus3 X) :
    LocallyHMinus3 (act g h X) := by
  refine ⟨fun f k => ?_, fun c f => ?_, ?_⟩
  · have he : pull g h (f + k) = pull g h f + pull g h k :=
      TestFunction.ext fun _ => rfl
    rw [act, he, hx.1]
    rfl
  · have he : pull g h (c • f) = c • pull g h f :=
      TestFunction.ext fun _ => rfl
    rw [act, he, hx.2.1]
    rfl
  intro W hw
  obtain ⟨C,hC,hb⟩ := hx.2.2 _ (compact_preimage g h hw)
  refine ⟨C * jetBound g, mul_nonneg hC (norm_nonneg _), ?_⟩
  intro f hf k hk
  exact (hb _ (pull_mem g h hf) _ (pull_mem g h hk)).trans
    ((mul_le_mul_of_nonneg_left (jet_dist_pull g h f k) hC).trans_eq
      (mul_assoc _ _ _).symm)

theorem fieldLaw_act {P : State} (hp : FieldLaw P) : FieldLaw (P.map (act g h)) := by
  obtain ⟨ν, rfl⟩ := hp
  let F : SobolevField → SobolevField := fun X => ⟨act g h X.val, locallyHMinus3_act g h X.property⟩
  have hm : Measurable F :=
    ((measurable_act g h).comp measurable_subtypeVal).subtype_mk
  refine ⟨ν.map F, ?_⟩
  apply Subtype.ext
  change ((ν.toMeasure.map F).map Subtype.val) =
    (ν.toMeasure.map Subtype.val).map (act g h)
  rw [Measure.map_map measurable_subtypeVal hm,
    Measure.map_map (measurable_act g h) measurable_subtypeVal]
  rfl

end Ordered.Transport
end
