-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxClosure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.Polynomial.Basic
public import Std.Tactic.BVDecide.Normalize.Prop

/-! Section 22. Generating Gaussian events by finite smear polynomials. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ι → Ω → ℝ} {p : ℝ≥0∞} {f g : Ω → ℝ}
open ProbabilityTheory

/-- Only the individual one-dimensional Gaussian laws are needed here. -/
structure Gaussian (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  law : ∀ i, ∃ m : ℝ, ∃ v : ℝ≥0, μ.map (X i) = gaussianReal m v

omit [IsProbabilityMeasure μ] in
theorem Gaussian.mem (h : Gaussian μ X) (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (X i) p μ := by
  obtain ⟨m,v,e⟩ := h.law i
  have hm : MemLp id p (μ.map (X i)) := by rw [e]; exact memLp_id_gaussianReal' p hp
  exact hm.comp_measurePreserving ⟨h.meas i,rfl⟩

omit [IsProbabilityMeasure μ] in
theorem Gaussian.exp (h : Gaussian μ X) (i : ι) (r : ℝ) :
    Integrable (fun x => Real.exp (r * X i x)) μ := by
  obtain ⟨m,v,e⟩ := h.law i
  have hm : Integrable (fun x => Real.exp (r * x)) (μ.map (X i)) := by
    rw [e]; exact integrable_exp_mul_gaussianReal _
  exact hm.comp_measurable (h.meas i)

namespace Good

omit [IsProbabilityMeasure μ] in
theorem var (h : Gaussian μ X) (i) : Good μ X (X i) :=
  basic (.var i) (fun p _ hp => h.mem i p hp)

theorem neg (h : Good μ X f) : Good μ X (-f) := by
  simpa using (show Good μ X ((-1 : Ω → ℝ) * f) from (const (-1)).mul h)

theorem sub (hf : Good μ X f) (hg : Good μ X g) : Good μ X (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pow (h : Good μ X f) (n : ℕ) : Good μ X (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const _
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem sum {α : Type} (s : Finset α) (F : α → Ω → ℝ)
    (h : ∀ i, Good μ X (F i)) : Good μ X (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem polynomial (hf : Good μ X f) (P : _root_.Polynomial ℝ) :
    Good μ X (fun x => P.eval (f x)) := by
  induction P using _root_.Polynomial.induction_on' with
  | add p q hp hq => simp only [_root_.Polynomial.eval_add]; exact hp.add hq
  | monomial n c =>
    simp only [_root_.Polynomial.eval_monomial]
    exact (const c).mul (hf.pow n)

theorem continuous (hf : Good μ X f) (hm : Measurable f)
    {a b : ℝ} (hb : ∀ x, f x ∈ Icc a b)
    (u : ℝ → ℝ) (hu : Continuous u) : Good μ X (u ∘ f) := by
  choose P hP using fun n : ℕ =>
    exists_polynomial_near_of_continuousOn a b u hu.continuousOn
      (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hu.continuousOn
  refine limit (fun n => hf.polynomial (P n)) (hu.measurable.comp hm)
    (g := fun _ => C+1) (fun _ _ _ => memLp_const _) ?_ ?_
  · intro n x
    have h : 1 / ((n:ℝ) + 1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    have hd : ‖(P n).eval (f x) - u (f x)‖ ≤ 1 := (hP n _ (hb x)).le.trans h
    exact (norm_le_norm_sub_add _ (u (f x))).trans
      ((add_le_add hd (hC _ (hb x))).trans_eq (add_comm 1 C))
  · intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
      with n hn
    rw [Real.dist_eq]
    exact (hP n _ (hb x)).trans hn

open scoped Nat

def trig (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, (-1 : ℝ)^i * x^(2*i+1) / (2*i+1)!

theorem trig_bound (n : ℕ) (x : ℝ) : ‖trig n x‖ ≤ Real.exp |x| := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (Real.sum_le_exp_of_nonneg (abs_nonneg x) (2*n)))
  refine Finset.sum_le_sum_of_injOn (fun i => 2*i+1) ?_ ?_ ?_ ?_
  · intro i _ j _ h
    dsimp at h
    omega
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range] at *
    omega
  · intro i _
    simp
  · intro i _ _
    positivity

theorem sin (hf : Good μ X f) (hm : Measurable f)
    (he : ∀ r : ℝ, Integrable (fun x => Real.exp (r * f x)) μ) :
    Good μ X (fun x => Real.sin (f x)) := by
  have h (n) : Good μ X (fun x => trig n (f x)) := by
    unfold trig
    refine sum (Finset.range n) (fun i x =>
      (-1:ℝ)^i * f x^(2*i+1) / (2*i+1)!) ?_
    intro i
    simp only [div_eq_mul_inv]
    exact ((const _).mul (hf.pow _)).mul (const _)
  refine limit h hm.sin (g := fun x => Real.exp |f x|) ?_
    (fun n x => trig_bound n (f x)) (fun x => (Real.hasSum_sin (f x)).tendsto_sum_nat)
  intro p h₁ hp
  rw [← integrable_norm_rpow_iff hm.abs.exp.aestronglyMeasurable
    (zero_lt_one.trans_le h₁.out).ne' hp]
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),← Real.exp_mul,mul_comm _ p.toReal]
  exact integrable_exp_mul_abs (he _) (he _)

theorem gt_zero (hf : Good μ X f) (hm : Measurable f) (hb : ∀ x, f x ∈ Icc (-1) 1) :
    Good μ X ({x | 0 < f x}.indicator (fun _ => (1:ℝ))) := by
  let u (n : ℕ) (t : ℝ) := min 1 (max 0 (n * t))
  refine limit (fun n => hf.continuous hm hb (u n) (by unfold u; fun_prop))
    (measurable_const.indicator (measurableSet_lt measurable_const hm))
    (g := fun _ => 1) (fun _ _ _ => memLp_const _) ?_ ?_
  · intro n x
    have h0 : (0:ℝ) ≤ min 1 (max 0 ((n:ℝ)*f x)) := le_min zero_le_one (le_max_left _ _)
    simp only [u, Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg h0]
    exact min_le_left _ _
  · intro x
    apply tendsto_const_nhds.congr'
    by_cases hx : 0 < f x
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/f x))]
        with n hn
      have hle : 1 ≤ max 0 ((n:ℝ)*f x) := ((div_le_iff₀ hx).mp hn).trans (le_max_right _ _)
      simp only [u,Function.comp_apply,min_eq_left hle]
      exact indicator_of_mem hx _
    · refine Eventually.of_forall fun n => ?_
      simp [u,hx,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (not_lt.mp hx))]

end Good

theorem Gaussian.threshold (h : Gaussian μ X) (i : ι) (c : ℝ) :
    Good μ X ((X i ⁻¹' Ioi c).indicator (fun _ => (1:ℝ))) := by
  let F (n : ℕ) (x : Ω) := (1 / ((n:ℝ)+1)) * (X i x - c)
  have hf (n) : Good μ X (F n) :=
    (Good.const _).mul ((Good.var h i).sub (Good.const c))
  have hm (n) : Measurable (F n) := measurable_const.mul ((h.meas i).sub measurable_const)
  have he (n) (r : ℝ) : Integrable (fun x => Real.exp (r * F n x)) μ := by
    let d := r * (1 / ((n:ℝ)+1))
    refine ((h.exp i d).mul_const (Real.exp (-(d*c)))).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    dsimp [d,F]
    ring
  let s (n : ℕ) := {x | 0 < Real.sin (F n x)}
  have hs (n) : Good μ X ((s n).indicator (fun _ => (1:ℝ))) :=
    ((hf n).sin (hm n) (he n)).gt_zero (hm n).sin fun _ =>
      abs_le.mp (Real.abs_sin_le_one _)
  refine Good.limit hs (measurable_const.indicator ((h.meas i) measurableSet_Ioi))
    (g := fun _ => 1) (fun _ _ _ => memLp_const _) ?_ ?_
  · intro n x
    by_cases hx : x ∈ s n <;> simp [hx]
  · intro x
    have ht : Tendsto (fun n => F n x) atTop (𝓝 0) := by
      simpa only [F,zero_mul] using
        tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (X i x - c)
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (gt_mem_nhds Real.pi_pos),
      ht.eventually (lt_mem_nhds (neg_neg_of_pos Real.pi_pos))] with n hn hn'
    rcases lt_trichotomy c (X i x) with hlt | heq | hgt
    · have hpos := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos (by positivity) (sub_pos.mpr hlt) : 0 < F n x) hn
      have hxs : x ∈ s n := hpos
      rw [indicator_of_mem (show x ∈ X i ⁻¹' Ioi c from hlt),indicator_of_mem hxs]
    · simp [s,F,heq]
    · have hneg := Real.sin_neg_of_neg_of_neg_pi_lt
        (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hgt) : F n x < 0) hn'
      have hxs : x ∉ s n := not_lt.mpr hneg.le
      rw [indicator_of_notMem (show x ∉ X i ⁻¹' Ioi c from not_lt.mpr hgt.le),
        indicator_of_notMem hxs]

/-- The sub-sigma-field generated by the positive-half smears. -/
@[instance_reducible] def generated (X : ι → Ω → ℝ) :=
  MeasurableSpace.generateFrom {s | ∃ i c, s = X i ⁻¹' Ioi c}

omit [IsProbabilityMeasure μ] in
theorem generated_le (h : Gaussian μ X) : generated X ≤ ‹MeasurableSpace Ω› := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨i,c,rfl⟩
  exact h.meas i measurableSet_Ioi

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem measurable_generated (X : ι → Ω → ℝ) (i) : Measurable[generated X] (X i) :=
  measurable_of_Ioi fun c => MeasurableSpace.measurableSet_generateFrom ⟨i,c,rfl⟩

def flag (A : Set Ω) := A.indicator (fun _ => (1:ℝ))

theorem union {A B : Set Ω} (ha : Good μ X (flag A)) (hb : Good μ X (flag B)) :
    Good μ X (flag (A ∪ B)) := by
  have he : flag (A ∪ B) = flag A + flag B - flag A * flag B := by
    funext x
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [flag,hx,hy]
  rw [he]
  exact (ha.add hb).sub (ha.mul hb)

theorem Gaussian.event (h : Gaussian μ X) {A : Set Ω} (hA : MeasurableSet[generated X] A) :
    Good μ X (flag A) := by
  unfold generated at hA
  induction A,hA using MeasurableSpace.generateFrom_induction with
  | hC A hA =>
    obtain ⟨i,c,rfl⟩ := hA
    exact h.threshold i c
  | empty =>
    rw [flag,indicator_empty]
    exact Good.const _
  | compl A _ ha =>
    have he : flag Aᶜ = (fun _ => (1:ℝ)) - flag A := by
      funext x
      by_cases hx : x ∈ A <;> simp [flag,hx]
    rw [he]
    exact (Good.const _).sub ha
  | iUnion s hs ih =>
    let S (n : ℕ) := ⋃ k ∈ Finset.range n, s k
    have hf (n) : Good μ X (flag (S n)) := by
      induction n with
      | zero =>
        simp only [S,Finset.range_zero,Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
          flag,indicator_empty]
        exact Good.const _
      | succ n hind =>
        have he : S (n+1) = s n ∪ S n := by
          ext x
          simp only [S,Finset.range_add_one,Finset.mem_insert,mem_iUnion,mem_union]
          grind
        rw [he]
        exact union (ih n) hind
    refine Good.limit hf (measurable_const.indicator
      ((generated_le h) _ (MeasurableSet.iUnion hs))) (g := fun _ => 1)
      (fun _ _ _ => memLp_const _) ?_ ?_
    · intro n x
      by_cases hx : x ∈ S n <;> simp [flag,hx]
    · intro x
      apply tendsto_const_nhds.congr'
      by_cases hx : x ∈ ⋃ i, s i
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        filter_upwards [eventually_gt_atTop i] with n hn
        have hxn : x ∈ S n := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr hn,hi⟩⟩
        simp only [flag,indicator_of_mem hx,indicator_of_mem hxn]
      · apply Eventually.of_forall
        intro n
        have hxn : x ∉ S n := by
          intro he
          obtain ⟨k,hk⟩ := mem_iUnion.mp he
          exact hx (mem_iUnion.mpr ⟨k,(mem_iUnion.mp hk).choose_spec⟩)
        simp only [flag,indicator_of_notMem hx,indicator_of_notMem hxn]

theorem Gaussian.simple (h : Gaussian μ X) (s : @SimpleFunc Ω (generated X) ℝ) :
    Good μ X s := by
  induction s using SimpleFunc.induction with
  | @const c A hA =>
    have he := (Good.const c).mul (h.event hA)
    convert he using 1
    funext x
    by_cases hx : x ∈ A <;> simp [SimpleFunc.piecewise_apply,flag,hx]
  | add _ hf hg => exact hf.add hg

theorem simple_sequence (hf : Measurable f) :
    ∃ F : ℕ → SimpleFunc Ω ℝ, (∀ n x, ‖F n x‖ ≤ ‖f x‖ + ‖f x‖) ∧
      ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
  ⟨SimpleFunc.approxOn f hf univ (0:ℝ) (mem_univ _),
    fun n x => SimpleFunc.norm_approxOn_zero_le hf (mem_univ _) x n,
    fun _ => SimpleFunc.tendsto_approxOn hf (mem_univ _) (subset_closure (mem_univ _))⟩

/-- The polynomial closure contains every half-measurable Lp function.
No finite-dimensional projection or independence assumption is needed. -/
theorem Gaussian.closure (h : Gaussian μ X)
    (hf : Measurable[generated X] f) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hm : MemLp f p μ) :
    hm.toLp _ ∈ closure (polynomials μ X p) := by
  obtain ⟨F,hbF,ht⟩ := @simple_sequence Ω (generated X) f hf
  have hF (n) := h.simple (F n)
  have hb : MemLp (fun x => ‖f x‖ + ‖f x‖) p μ := hm.norm.add hm.norm
  refine isClosed_closure.mem_of_tendsto
    (dominated_lp hp (F := fun n => F n) (fun n => (hF n).mem p hp) hm hb ?_ ?_)
    (Eventually.of_forall fun n => (hF n).close p hp)
  · exact hbF
  · exact ht

theorem Gaussian.approx (h : Gaussian μ X) (hf : Measurable[generated X] f)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (hm : MemLp f p μ) :
    ∃ v : ℕ → Lp ℝ p μ, (∀ n, v n ∈ polynomials μ X p) ∧
      Tendsto v atTop (𝓝 (hm.toLp _)) :=
  mem_closure_iff_seq_limit.mp (h.closure hf hp hm)

/-- Function-valued version with all finite moments, for insertion into
a finite list of polynomial expectations. -/
theorem Poly.good (h : Gaussian μ X) (hp : Poly X f) : Good μ X f := by
  induction hp with
  | const => exact Good.const _
  | var i => exact Good.var h i
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem Gaussian.functions (h : Gaussian μ X) (hf : Measurable[generated X] f)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (hm : MemLp f p μ) :
    ∃ F : ℕ → Ω → ℝ, ∃ hF : ∀ n, Poly X (F n),
      Tendsto (fun n => (((hF n).good h).mem p hp).toLp _) atTop (𝓝 (hm.toLp _)) := by
  obtain ⟨v,hv,ht⟩ := h.approx hf hp hm
  choose F hF he using fun n => (show ∃ u, Poly X u ∧ ⇑(v n) =ᵐ[μ] u from hv n)
  exact ⟨F,hF,ht.congr' (Eventually.of_forall fun n =>
    Lp.ext ((he n).trans (((hF n).good h).mem p hp).coeFn_toLp.symm))⟩

end Ordered.MeridianApprox
end
