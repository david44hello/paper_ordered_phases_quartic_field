-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionIndependence
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Martingale.Basic

/-! The preserved Brownian coordinates on the true probability space.
Linear tests of their graph image are martingales in one common filtration. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open ProbabilityTheory
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

variable {Ω : Type} [m : MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

structure Motion (W : ℝ → Ω → I → ℝ) (μ : Measure Ω) : Prop where
  meas : ∀ t, Measurable (W t)
  cont : ∀ x, ContinuousOn (fun t => W t x) (Ici 0)
  joint : ∀ J : Type, ∀ [Fintype J], ∀ t : J → ℝ, (∀ j, 0 ≤ t j) →
    HasGaussianLaw (fun x j => W (t j) x) μ
  mean : ∀ t ≥ 0, (∫ x, W t x ∂μ) = 0
  second : ∀ s ≥ 0, ∀ t ≥ s, ∀ i j, (∫ x, W s x i * W t x j ∂μ) = s * e i j

namespace Input
variable {M : Modes E I} (B : Input M μ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma motion (he : ν.map B.brown = μ.map B.brown) : Motion B.W ν := by
  have law {J : Type} [Fintype J] (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) :
      ν.map (fun x j => B.W (t j) x) = μ.map (fun x j => B.W (t j) x) := by
    let R := fun (z : ℝ → I → ℝ) j => z (t j)
    have hm : Measurable R := Measurable.of_eval fun _ => measurable_pi_apply _
    have h := congrArg (Measure.map R) he
    rw [Measure.map_map hm B.brown_meas,Measure.map_map hm B.brown_meas] at h
    simpa only [R, Function.comp_def,brown,max_eq_right (ht _)] using h
  refine ⟨B.mw,B.cw,?_,?_,?_⟩
  · intro J _ t ht
    refine ⟨(Measurable.of_eval fun _ => B.mw _).aemeasurable,?_⟩
    rw [law t ht]
    exact (B.normal J t ht).snd.isGaussian_map
  · intro t ht
    have hh := congrArg (Measure.map (fun z : ℝ → I → ℝ => z t)) he
    rw [Measure.map_map (measurable_pi_apply _) B.brown_meas,
      Measure.map_map (measurable_pi_apply _) B.brown_meas] at hh
    have ht' : ν.map (B.W t) = μ.map (B.W t) := by
      simpa only [Function.comp_def,brown,max_eq_right ht] using hh
    rw [← B.meanW t ht]
    change (∫ x, id (B.W t x) ∂ν) = ∫ x, id (B.W t x) ∂μ
    rw [← integral_map (B.mw t).aemeasurable measurable_id.aestronglyMeasurable, ht',
      integral_map (B.mw t).aemeasurable measurable_id.aestronglyMeasurable]
  · intro s hs t ht i j
    let r := fun z : ℝ → I → ℝ => z s i * z t j
    have hr : Measurable r := by unfold r; fun_prop
    have hh : (∫ x, r (B.brown x) ∂ν) = ∫ x, r (B.brown x) ∂μ := by
      rw [← integral_map B.brown_meas.aemeasurable hr.aestronglyMeasurable,he,
        integral_map B.brown_meas.aemeasurable hr.aestronglyMeasurable]
    simp only [r, brown,max_eq_right hs,max_eq_right (hs.trans ht)] at hh
    exact hh.trans (B.ww s hs t ht i j)

end Input

namespace Motion
variable {W : ℝ → Ω → I → ℝ} (h : Motion W μ)
include h

omit [IsProbabilityMeasure μ] in
lemma normal {t : ℝ} (ht : 0 ≤ t) : HasGaussianLaw (W t) μ :=
  (h.joint Unit (fun _ => t) (fun _ => ht)).map_fun
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => I → ℝ) ())

omit [IsProbabilityMeasure μ] in
lemma L2 {t : ℝ} (ht : 0 ≤ t) (i : I) : MemLp (fun x => W t x i) 2 μ :=
  ((h.normal ht).map_fun
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)).memLp_two

lemma cov {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (i j : I) :
    cov[fun x => W s x i,fun x => W t x j; μ] = s * e i j := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  have hm : (∫ x, W s x i ∂μ) = 0 := by
    change (∫ x, L (W s x) ∂μ) = 0
    rw [L.integral_comp_comm (h.normal hs).integrable,h.mean s hs,map_zero]
  rw [covariance_eq_sub (h.L2 hs i) (h.L2 (hs.trans ht) j),hm,zero_mul,sub_zero]
  exact h.second s hs t ht i j

lemma future {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    {J : Type} (r : J → ℝ) (hr : ∀ j, r j ∈ Icc 0 s) :
    IndepFun (fun x => W t x - W s x) (fun x j => W (r j) x) μ := by
  refine IndepFun.indepFun_process (Y := fun j => W (r j)) ((h.meas t).sub (h.meas s))
    (fun _ => h.meas _) (fun S => ?_)
  let T := Option (Option ↥S)
  let time : T → ℝ := fun a => a.elim t (fun b => b.elim s (fun j => r j.val))
  have hp (j) : 0 ≤ time j := by
    rcases j with _|(_|i)
    · exact hs.trans ht
    · exact hs
    · exact (hr i.val).1
  let L : (T → I → ℝ) →L[ℝ] ((↥S × I → ℝ) × (I → ℝ)) :=
    LinearMap.toContinuousLinearMap {
      toFun := fun z => (fun p => z (some (some p.1)) p.2, z none - z (some none))
      map_add' := by intros; ext <;> simp; ring
      map_smul' := by intros; ext <;> simp; ring
    }
  have hi : IndepFun (fun x (p : ↥S × I) => W (r p.1.val) x p.2)
      (fun x i => W t x i - W s x i) μ := by
    refine HasGaussianLaw.indepFun_of_covariance_eval
      (X := fun (p : ↥S × I) x => W (r p.1.val) x p.2)
      (Y := fun i x => W t x i - W s x i)
      ((h.joint T time hp).map_fun L) (fun p i => ?_)
    have hr' := hr p.1.val
    rw [covariance_fun_sub_right (h.L2 hr'.1 p.2)
      (h.L2 (hs.trans ht) i) (h.L2 hs i),
      h.cov hr'.1 (hr'.2.trans ht),h.cov hr'.1 hr'.2, sub_self]
  let f := fun (z : ↥S × I → ℝ) j i => z (j,i)
  have hf : Measurable f := Measurable.of_eval fun j =>
    Measurable.of_eval fun i => measurable_pi_apply (j,i)
  exact (hi.comp hf measurable_id).symm

variable {T : Type} [Preorder T] (r : T → ℝ)

omit h in
theorem linear_martingale (u : T → Ω → I → ℝ)
    (hu : ∀ i, Measurable (u i))
    (hi : ∀ i, Integrable (u i) μ) (hz : ∀ i, (∫ x, u i x ∂μ) = 0)
    (ind : ∀ i j, i ≤ j → IndepFun (fun x => u j x - u i x)
      (fun x (k : Iic i) => u k x) μ)
    (L : (I → ℝ) →L[ℝ] ℝ) :
    Martingale (fun i x => L (u i x))
      (Filtration.natural u (fun _ => (hu _).stronglyMeasurable)) μ := by
  let ℱ := Filtration.natural u (fun _ => (hu _).stronglyMeasurable)
  have ha : StronglyAdapted ℱ (fun i x => L (u i x)) := by
    intro i
    exact L.continuous.comp_stronglyMeasurable
      (Filtration.stronglyAdapted_natural (u := u) (fun _ => (hu _).stronglyMeasurable) i)
  have hj (i) : Integrable (fun x => L (u i x)) μ :=
    L.integrable_comp (hi i)
  refine ⟨ha, ?_⟩
  intro i j hij
  let d := fun x => L (u j x) - L (u i x)
  have h0 : (∫ x, d x ∂μ) = 0 := by
    unfold d
    rw [integral_sub (hj j) (hj i), L.integral_comp_comm (hi j),
      L.integral_comp_comm (hi i), hz, hz, sub_self]
  have hp : IndepFun d (fun x (k : Iic i) => u k x) μ := by
    have hi' := (ind i j hij).comp L.continuous.measurable measurable_id
    simpa only [d,Function.comp_def,id_eq,map_sub] using hi'
  have hd : Measurable d := (L.continuous.measurable.comp (hu _)).sub
    (L.continuous.measurable.comp (hu _))
  have hind : Indep (MeasurableSpace.comap d inferInstance) (ℱ i) μ := by
    unfold ℱ
    rw [Filtration.natural_eq_comap]
    exact hp
  have he := condExp_indep_eq (μ := μ) (Measurable.comap_le hd) (ℱ.le i)
    (measurable_iff_comap_le.mpr le_rfl : Measurable[MeasurableSpace.comap d inferInstance] d
      ).stronglyMeasurable hind
  rw [h0] at he
  have hs := condExp_sub (hj j) (hj i) (ℱ i)
  rw [condExp_of_stronglyMeasurable (ℱ.le i) (ha i) (hj i)] at hs
  filter_upwards [he,hs] with x hx hy
  exact sub_eq_zero.mp (hy.symm.trans hx)

theorem martingale (L : (I → ℝ) →L[ℝ] ℝ) (hr : ∀ i, 0 ≤ r i) (hm : Monotone r) :
    Martingale (fun i x => L (W (r i) x))
      (Filtration.natural (fun i => W (r i)) (fun _ => (h.meas _).stronglyMeasurable)) μ :=
  linear_martingale (fun i => W (r i)) (fun _ => h.meas _) (fun i => (h.normal (hr i)).integrable)
    (fun i => h.mean _ (hr i))
    (fun i _ hij => h.future (hr i) (hm hij) (fun k : Iic i => r k)
      (fun k => ⟨hr _,hm k.property⟩)) L

end Motion
end Ordered.ScaleEvolution
end
