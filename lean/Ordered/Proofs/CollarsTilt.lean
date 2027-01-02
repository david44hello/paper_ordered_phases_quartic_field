-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsCost

/-!
# Finite-graph pressure differentiation and spin centering

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Scale

/-- Complete the square in x². No sign constraint on the quadratic term. -/
def floorCost (v k b : ℝ) := (b - 6*k*v)^2 / (4*k) - (3*k*v^2 - b*v)

theorem wick_floor {k : ℝ} (hk : 0 < k) (v b x : ℝ) :
    -(k * wick v x true + b * wick v x false) ≤ floorCost v k b := by
  simp only [floorCost,wick,Bool.false_eq_true,ite_true,ite_false]
  apply (mul_le_mul_iff_right₀ (show 0 < 4*k by positivity)).mp
  rw [mul_sub (4*k), mul_div_cancel₀ _ (by positivity)]
  linarith only [sq_nonneg (2*k*x^2 + b - 6*k*v)]

namespace Grid

variable {ι : Type} [Fintype ι] (G : Grid ι) (k l b : ι → ℝ)

def polynomial (K B : ι → ℝ) (x : ι → ℝ) := single G.w fun i =>
  K i * wick (G.C i i) (x i) true + B i * wick (G.C i i) (x i) false

/-- Uniform in the interpolation parameter at fixed graph. The resulting
constant can diverge with the number of sites. -/
theorem bounded {K B : ℝ → ι → ℝ} (hK : ∀ i, Continuous (fun u => K u i))
    (hB : ∀ i, Continuous (fun u => B u i)) (hp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, 0 < K u i) :
    ∃ L : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, -G.polynomial (K u) (B u) x ≤ L := by
  let f := fun u => ∑ i, G.w i * floorCost (G.C i i) (K u i) (B u i)
  have hf : ContinuousOn f (Icc 0 1) := by
    unfold f
    apply continuousOn_finsetSum
    intro i _
    have hi := hK i
    have hj := hB i
    unfold floorCost
    fun_prop (disch := intro u hu; exact (mul_pos (by norm_num : (0:ℝ)<4) (hp u hu i)).ne')
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨L,fun u hu x => le_trans ?_ ((Real.le_norm_self _).trans (hL u hu))⟩
  unfold polynomial single f
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (wick_floor (hp u hu i) _ _ _) (G.weight i)

def coeff (u : ℝ) (i : ι) :=
  b i + 48 * interpolate k l u i * G.cube (interpolate k l u) i

def coeffDot (u : ℝ) (i : ι) :=
  48 * (k i-l i) * G.cube (interpolate k l u) i +
    48 * interpolate k l u i * G.cube (k-l) i

def actionDot (u : ℝ) := G.polynomial (k-l) (G.coeffDot k l u)

omit [Fintype ι] in
theorem interp_pos (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : ι) : 0 < interpolate k l u i := by
  unfold interpolate
  rcases hu.1.eq_or_lt with h | h
  · rw [← h]; simpa using hl i
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) (hl i).le) (mul_pos h (hk i))

omit [Fintype ι] in
theorem interpolate_deriv (u : ℝ) (i : ι) :
    HasDerivAt (fun t => interpolate k l t i) (k i-l i) u := by
  unfold interpolate
  convert ((((hasDerivAt_id' u).const_sub 1).mul_const (l i)).add
    ((hasDerivAt_id' u).mul_const (k i))) using 1
  ring

theorem cube_deriv (u : ℝ) (i : ι) :
    HasDerivAt (fun t => G.cube (interpolate k l t) i) (G.cube (k-l) i) u := by
  unfold cube
  exact HasDerivAt.fun_sum fun j _ =>
    (((interpolate_deriv k l u j).mul_const _).const_mul _)

theorem coeff_deriv (u : ℝ) (i : ι) :
    HasDerivAt (fun t => G.coeff k l b t i) (G.coeffDot k l u i) u := by
  exact ((((interpolate_deriv k l u i).const_mul 48).mul (G.cube_deriv k l u i)).const_add _)

theorem action_deriv (u : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun t => G.action (interpolate k l t) b x) (G.actionDot k l u x) u := by
  unfold action actionDot polynomial single
  exact HasDerivAt.fun_sum fun i _ => (((interpolate_deriv k l u i).mul_const _).add
    ((G.coeff_deriv k l b u i).mul_const _)).const_mul _

theorem weight_deriv (u : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun t => G.weightFn (interpolate k l t) b x)
      (G.weightFn (interpolate k l u) b x * -G.actionDot k l u x) u :=
  (G.action_deriv k l b u x).neg.exp

theorem perturbed {δ : ℝ}
    (hδ : ∀ i, 0 < k i + δ*(k i-l i) ∧ 0 < l i + δ*(k i-l i)) :
    ∃ L : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x,
      -(G.action (interpolate k l u) b x + δ*G.actionDot k l u x) ≤ L := by
  let K := fun u i => interpolate k l u i + δ*(k i-l i)
  let B := fun u i => G.coeff k l b u i + δ*G.coeffDot k l u i
  have hp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (i : ι) : 0 < K u i := by
    have h := interp_pos (fun i => k i + δ*(k i-l i)) (fun i => l i + δ*(k i-l i))
      (fun i => (hδ i).1) (fun i => (hδ i).2) hu i
    unfold K interpolate at *
    linarith
  obtain ⟨L,hL⟩ := G.bounded (K := K) (B := B)
    (by intro i; unfold K interpolate; fun_prop)
    (by intro i; unfold B coeff coeffDot cube interpolate; fun_prop) hp
  refine ⟨L,fun u hu x => le_trans (le_of_eq ?_) (hL u hu x)⟩
  congr 1
  unfold action actionDot polynomial single
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [K,B,coeff,Pi.sub_apply]
  ring

/-- Bound the differentiated weight by the two positive perturbations
of the quartic along its derivative. -/
theorem weight_dom (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i) :
    ∃ L : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖G.weightFn (interpolate k l u) b x * -G.actionDot k l u x‖ ≤ L := by
  let ok (δ : ℝ) := ∀ i, 0 < k i + δ*(k i-l i) ∧ 0 < l i + δ*(k i-l i)
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ok δ := by
    unfold ok
    apply eventually_all.mpr
    intro i
    have hv : Tendsto (fun δ : ℝ => δ*(k i-l i)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.tendsto (0:ℝ)).mul_const (k i-l i)
    exact ((hv.const_add _).eventually (lt_mem_nhds (by simpa using hk i : 0 < k i + 0))).and
      ((hv.const_add _).eventually (lt_mem_nhds (by simpa using hl i : 0 < l i + 0)))
  have he' : ∀ᶠ δ in 𝓝 (0 : ℝ), ok (-δ) :=
    (show Tendsto (fun δ : ℝ => -δ) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg.tendsto (0:ℝ))).eventually he
  have hright : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hp,hm⟩ := (hright.and ((he.and he').filter_mono nhdsWithin_le_nhds)).exists
  have hd : 0 < δ := hδ
  obtain ⟨A,hA⟩ := G.perturbed k l b hp
  obtain ⟨B,hB⟩ := G.perturbed k l b hm
  refine ⟨Real.exp (max A B) / δ,fun u hu x => ?_⟩
  rw [Real.norm_eq_abs,abs_mul,weightFn,abs_of_pos (Real.exp_pos _),abs_neg,le_div_iff₀ hd,
    mul_assoc]
  have ht : -G.action (interpolate k l u) b x + |G.actionDot k l u x| * δ ≤ max A B := by
    rcases le_total 0 (G.actionDot k l u x) with h | h
    · rw [abs_of_nonneg h]; linarith [hB u hu x, le_max_right A B]
    · rw [abs_of_nonpos h]; linarith [hA u hu x, le_max_left A B]
  apply le_trans _ (Real.exp_le_exp.mpr ht)
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le

end Grid
namespace Grid

variable {ι : Type} [Fintype ι] (G : Grid ι) (k l b : ι → ℝ)

theorem weight_meas : Measurable (G.weightFn k b) := by
  unfold weightFn
  simp only [action,single,wick,Bool.false_eq_true,ite_false,ite_true]
  fun_prop

theorem weight_uniform (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i) :
    ∃ B : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ‖G.weightFn (interpolate k l u) b x‖ ≤ B := by
  obtain ⟨L,hL⟩ := G.bounded (K := interpolate k l) (B := G.coeff k l b)
    (by intro i; unfold interpolate; fun_prop)
    (by intro i; unfold coeff cube interpolate; fun_prop)
    (fun _ hu => interp_pos k l hk hl hu)
  refine ⟨Real.exp L, fun u hu x => ?_⟩
  rw [weightFn,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact hL u hu x

variable [IsProbabilityMeasure G.μ]

theorem weight_int (hk : ∀ i, 0 < k i) : Integrable (G.weightFn k b) G.μ := by
  obtain ⟨B,hB⟩ := G.weight_uniform k k b hk hk
  refine (integrable_const B).mono' (G.weight_meas k b).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simpa only [show interpolate k k 0 = k by ext i; simp [interpolate]] using
    hB 0 (left_mem_Icc.mpr zero_le_one) x

theorem partition_pos (hk : ∀ i, 0 < k i) : 0 < G.Z k b :=
  integral_exp_pos (f := fun x => -G.action k b x) (G.weight_int k b hk)

theorem F_cont (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i) :
    ContinuousOn (fun u => G.F (interpolate k l u) b) (Icc 0 1) := by
  obtain ⟨B,hB⟩ := G.weight_uniform k l b hk hl
  have hc : ContinuousOn (fun u => G.Z (interpolate k l u) b) (Icc 0 1) := by
    refine continuousOn_of_dominated (F := fun u => G.weightFn (interpolate k l u) b)
      (fun u _ => (G.weight_meas _ _).aestronglyMeasurable)
      (fun u hu => Eventually.of_forall (hB u hu)) (integrable_const B) ?_
    exact Eventually.of_forall fun x u _ => (G.weight_deriv k l b u x).continuousAt.continuousWithinAt
  exact hc.log (fun _ hu => (G.partition_pos _ _ (interp_pos k l hk hl hu)).ne')

/-- The terminal expectation of the quartic derivative, including the
derivative of both factors in the cubic counterterm. -/
def terminal (u : ℝ) :=
  (∫ x, G.weightFn (interpolate k l u) b x * G.actionDot k l u x ∂G.μ) /
    G.Z (interpolate k l u) b

/-- Differentiation under the finite-graph integral needs no exterior
analytic assumptions. The whole interpolation stays in the positive cone. -/
theorem F_deriv (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => G.F (interpolate k l t) b) (-G.terminal k l b u) u := by
  let f := fun t => G.weightFn (interpolate k l t) b
  let g := fun t x => f t x * -G.actionDot k l t x
  have hmeas : Measurable (g u) := by
    have hm : Measurable (f u) := G.weight_meas _ _
    unfold g actionDot polynomial
    simp only [single,wick,Bool.false_eq_true,ite_false,ite_true]
    fun_prop
  obtain ⟨B,hB⟩ := G.weight_dom k l b hk hl
  have hpos := interp_pos k l hk hl (Ioo_subset_Icc_self hu)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (Icc_mem_nhds hu.1 hu.2)
    (Eventually.of_forall fun _ => (G.weight_meas _ _).aestronglyMeasurable)
    (G.weight_int _ _ hpos) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x t ht => hB t ht x)
    (integrable_const B) (Eventually.of_forall fun x t _ => G.weight_deriv k l b t x)
  have hd := h.2.log (G.partition_pos _ _ hpos).ne'
  simp only [g,mul_neg,integral_neg,neg_div] at hd
  exact hd

end Grid

namespace Grid

variable {ι : Type} [Fintype ι] (G : Grid ι) (k l b : ι → ℝ)

def lower (u : ℝ) :=
  (G.graph (interpolate k l u) b).P + (G.graph (interpolate k l u) b).S

def upper (u : ℝ) := (G.graph (interpolate k l u) b).T

theorem lower_smooth : Differentiable ℝ (G.lower k l b) := by
  unfold lower
  simp only [Graph.P,Graph.S,Graph.first,Graph.second,Graph.beta,Graph.Q,Graph.D,
    graph,interpolate,single,pair]
  fun_prop

theorem upper_smooth : Differentiable ℝ (G.upper k l b) := by
  unfold upper
  simp only [Graph.T,Graph.third,Graph.beta,Graph.Q,Graph.D,graph,interpolate,triple]
  fun_prop

/-- Explicit inputs from the two evolution equations. Both sides have
fixed meanings on this graph. No pressure derivative is assumed. -/
structure Evolution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (P : ScalePath E c) (M u : ℝ) : Prop where
  drift : IntegrableOn P.drift (Ioi 1)
  gaussian : IntegrableOn (fun t => P.J t 0) (Ioi 1)
  ito : G.terminal k l b u = deriv (G.lower k l b) u + M * ∫ s in Ioi (1:ℝ), P.drift s
  heat : deriv (G.upper k l b) u = -(M * ∫ s in Ioi (1:ℝ), P.J s 0)

variable [IsProbabilityMeasure G.μ]

theorem path_of_evolution (hk : ∀ i, 0 < k i) (hl : ∀ i, 0 < l i)
    {A c M : ℝ} (hM : 0 ≤ M) (hm : M ≤ c*A)
    (he : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ (E : Type) (_ : NormedAddCommGroup E)
      (_ : InnerProductSpace ℝ E) (P : ScalePath E c), G.Evolution k l b P M u) :
    G.Path k l b A c := by
  refine ⟨(G.F_cont k l b hk hl).add
    (((G.lower_smooth k l b).continuous.add (G.upper_smooth k l b).continuous).continuousOn),
    M,hM,hm,fun u hu => ?_⟩
  obtain ⟨E,e₁,e₂,P,hP⟩ := he u hu
  refine ⟨E,e₁,e₂,P,hP.drift,hP.gaussian,_,_,G.F_deriv k l b hk hl hu,hP.ito,?_⟩
  have hv := ((G.lower_smooth k l b) u).hasDerivAt.add
    ((G.upper_smooth k l b) u).hasDerivAt
  rw [hP.heat,← sub_eq_add_neg] at hv
  exact hv

/-- Spin diagonal under the tilted law. -/
def spin (i : ι) := (∫ x, G.weightFn k b x * x i ^ 2 ∂G.μ) / G.Z k b

theorem spins_of_pair {D : ℝ} (hk : ∀ i, 0 < k i)
    (hi : ∀ i : ι, Integrable (fun x => x i ^ 2) G.μ)
    (hp : ∀ i, |G.spin k b i - G.C i i| ≤ D) : G.Spins k b D := by
  have hz := G.partition_pos k b hk
  refine ⟨hz,fun i => ⟨G.spin k b i, ⟨?_, ?_⟩,hp i⟩⟩
  · obtain ⟨B,hB⟩ := G.weight_uniform k k b hk hk
    apply ((hi i).norm.const_mul B).mono'
    · exact (G.weight_meas k b).aestronglyMeasurable.mul (hi i).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [show interpolate k k 0 = k by ext i; simp [interpolate]] using
        hB 0 (left_mem_Icc.mpr zero_le_one) x
  · rw [spin,mul_div_cancel₀ _ hz.ne']

end Grid

end Ordered.Collars
