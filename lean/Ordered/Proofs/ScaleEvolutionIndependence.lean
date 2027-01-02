-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionMarginals
public import Mathlib.Probability.Independence.Process.Basic

/-! The terminal tilt changes only the law of the terminal field. The
entire auxiliary Brownian path retains its law and independence. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem weighted_independent {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : Ω → A} {g : Ω → B} {w : A → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hw : Measurable w) (hi : IndepFun f g μ)
    [IsProbabilityMeasure (tilt μ (w ∘ f))] :
    (tilt μ (w ∘ f)).map g = μ.map g ∧ IndepFun f g (tilt μ (w ∘ f)) := by
  let ν := tilt μ (w ∘ f)
  let R := fun x => (f x,g x)
  have hR : Measurable R := hf.prodMk hg
  have h : ν.map R = (ν.map f).prod (μ.map g) := by
    have hs := map_tilt (μ := μ) hR (hw.comp measurable_fst)
    refine hs.trans ?_
    rw [show μ.map R = _ from hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
      show ν.map f = _ from map_tilt hf hw]
    exact (prod_withDensity_left hw.ennreal_ofReal).symm
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have he := congrArg (Measure.map Prod.snd) h
  rw [Measure.map_map measurable_snd hR,Measure.map_snd_prod,measure_univ,one_smul] at he
  have hm : ν.map g = μ.map g := he
  refine ⟨hm,(indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mpr ?_⟩
  rw [show (tilt μ (w ∘ f)).map g = _ from hm]
  exact h

namespace Input

variable {M : Modes E I} (B : Input M μ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma indep_finite {J : Type} [Fintype J] (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) :
    IndepFun B.Y (fun x j => B.W (t j) x) μ := by
  let L : ((I → ℝ) × (J → I → ℝ)) →L[ℝ] ((I → ℝ) × (J × I → ℝ)) :=
    LinearMap.toContinuousLinearMap {
      toFun := fun p => (p.1, fun a => p.2 a.1 a.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
    }
  let Z := fun (a : J × I) x => B.W (t a.1) x a.2
  let Y := fun i x => B.Y x i
  have h := (B.normal J t ht).map_fun L
  have hi : IndepFun B.Y (fun x a => Z a x) μ := by
    refine HasGaussianLaw.indepFun_of_covariance_eval (X := Y) (Y := Z) h (fun i a => ?_)
    let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
    let Q := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) a.2
    have hy : HasGaussianLaw (Y i) μ := ((B.joint (ht a.1)).fst.map_fun P)
    have hw : HasGaussianLaw (Z a) μ := ((B.joint (ht a.1)).snd.map_fun Q)
    have h0 : (∫ x, Y i x ∂μ) = 0 := by
      change (∫ x, P (B.Y x) ∂μ) = 0
      rw [P.integral_comp_comm (B.joint (ht a.1)).fst.integrable,B.meanY,map_zero]
    rw [covariance_eq_sub hy.memLp_two hw.memLp_two,h0,zero_mul,sub_zero]
    exact B.yw (t a.1) (ht a.1) i a.2
  let g := fun (z : J × I → ℝ) j i => z (j,i)
  have hg : Measurable g := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => measurable_pi_apply (j,i)
  exact hi.comp measurable_id hg

def brown (x : Ω) (t : ℝ) := B.W (max 0 t) x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
lemma brown_meas : Measurable B.brown := Measurable.of_eval fun _ => B.mw _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem indep : IndepFun B.Y B.brown μ :=
  IndepFun.indepFun_process (Y := fun t => B.W (max 0 t)) B.my
    (fun _ => B.mw _) (fun J => B.indep_finite (fun j : J => max 0 (j:ℝ)) (fun _ => le_max_left ..))

variable [MeasurableSpace E] [BorelSpace E]

theorem true_noise {w : E → ℝ} (hw : Measurable w)
    [IsProbabilityMeasure (tilt μ (w ∘ B.Φ))] :
    (tilt μ (w ∘ B.Φ)).map B.brown = μ.map B.brown ∧
    IndepFun B.Φ B.brown (tilt μ (w ∘ B.Φ)) :=
  weighted_independent (M.synth.continuous.measurable.comp B.my) B.brown_meas hw
    (B.indep.comp M.synth.continuous.measurable measurable_id)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Independence of the observation increment from the full past
in mode coordinates, including arbitrary non-grid times. -/
theorem indep_past {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    IndepFun (fun x (r : Icc 0 s) => B.coord r x)
      (fun x i => B.coord t x i - B.coord s x i) μ := by
  let g := fun x i => B.coord t x i - B.coord s x i
  have hg : Measurable g := (B.coord_meas t).sub (B.coord_meas s)
  apply IndepFun.symm
  refine IndepFun.indepFun_process (Y := fun r : Icc 0 s => B.coord r) hg
    (fun _ => B.coord_meas _) (fun J => ?_)
  let r := fun j : J => (j.val:ℝ)
  let f := fun (z : J × I → ℝ) j i => z (j,i)
  have hf : Measurable f := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => measurable_pi_apply (j,i)
  exact ((B.independent hs ht r (fun j => j.val.property)).comp hf measurable_id).symm

end Input
end Ordered.ScaleEvolution
end
