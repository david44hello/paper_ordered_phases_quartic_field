-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressurePair

@[expose] public section
noncomputable section

namespace Ordered.Pressure

open Filter Topology

/-! ## Passing the finite-profile trace estimates to a varying transfer

A finite Schatten Hölder inequality for the step approximants suffices.
No convergence of the whole Schatten series is assumed. Operator-norm
convergence passes each finite partial sum by Lipschitz continuity of the
approximation numbers. The right side is an ordinary Riemann sum after
taking logs.
-/

open MeasureTheory Set
open scoped Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem singular_le_dist (K F : H →L[ℂ] H) (i : ℕ)
    (hr : LinearMap.rank F.toLinearMap ≤ i) : singular K i ≤ ‖K - F‖ := by
  unfold singular
  refine csInf_le ⟨0, ?_⟩ ⟨F, hr, rfl⟩
  rintro _ ⟨T, _, rfl⟩
  exact norm_nonneg _

private theorem singular_sub_le (K A : H →L[ℂ] H) (i : ℕ) :
    singular K i - ‖K - A‖ ≤ singular A i := by
  unfold singular
  refine le_csInf ⟨‖A - 0‖, 0, by simp, rfl⟩ ?_
  rintro _ ⟨F, hr, rfl⟩
  rw [sub_le_iff_le_add', ← dist_eq_norm, ← dist_eq_norm]
  apply (singular_le_dist K F i hr).trans
  rw [← dist_eq_norm]
  exact dist_triangle K A F

theorem singular_lipschitz (i : ℕ) :
    LipschitzWith 1 (fun K : H →L[ℂ] H => singular K i) := by
  apply LipschitzWith.of_dist_le_mul
  intro K A
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, abs_sub_le_iff]
  have ha := singular_sub_le A K i
  rw [norm_sub_rev] at ha
  constructor <;> linarith [singular_sub_le K A i]

theorem schatten_limit {K : H →L[ℂ] H} {U : ℕ → H →L[ℂ] H} {p c : ℝ} {d : ℕ → ℝ}
    (hp : 0 < p) (hk : Tendsto U atTop (𝓝 K)) (hd : Tendsto d atTop (𝓝 c))
    (h : ∀ k (s : Finset ℕ), (∑ i ∈ s, singular (U k) i ^ p) ≤ Real.exp (d k * p)) :
    SchattenBound K p c := by
  have hsum : ∀ s : Finset ℕ, ∑ i ∈ s, singular K i ^ p ≤ Real.exp (c * p) := by
    intro s
    have hlim : Tendsto (fun k => ∑ i ∈ s, singular (U k) i ^ p) atTop
        (𝓝 (∑ i ∈ s, singular K i ^ p)) := by
      apply tendsto_finsetSum
      intro i _
      have hi : Tendsto (fun k => singular (U k) i) atTop (𝓝 (singular K i)) :=
        ((singular_lipschitz i).continuous.tendsto K).comp hk
      exact hi.rpow_const (.inr hp.le)
    exact le_of_tendsto_of_tendsto' hlim (hd.mul_const p).rexp (fun k => h k s)
  have hnonneg : 0 ≤ (fun i => singular K i ^ p) :=
    fun i => Real.rpow_nonneg (singular_nonneg _ _) _
  exact ⟨_, (summable_of_sum_le hnonneg hsum).hasSum, Real.tsum_le_of_sum_le hnonneg hsum⟩

/-- A finite partition. Only indices from 0 through m will be used. -/
structure Mesh (a b : ℝ) where
  t : ℕ → ℝ
  m : ℕ
  mono : Monotone t
  start : t 0 = a
  stop : t m = b

namespace Mesh

variable {a b : ℝ}

def width (P : Mesh a b) (i : ℕ) := P.t (i + 1) - P.t i

def leftSum (P : Mesh a b) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range P.m, P.width i * f (P.t i)

def Refines (P : ℕ → Mesh a b) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ i < (P k).m, (P k).width i < δ

theorem mem (P : Mesh a b) {i : ℕ} (hi : i ≤ P.m) : P.t i ∈ Icc a b :=
  ⟨P.start.ge.trans (P.mono (Nat.zero_le i)), (P.mono hi).trans P.stop.le⟩

theorem widths_sum (P : Mesh a b) : ∑ i ∈ Finset.range P.m, P.width i = b - a := by
  exact (Finset.sum_range_sub P.t P.m).trans (by rw [P.stop, P.start])

theorem leftSum_error (P : Mesh a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    {ε δ : ℝ} (hu : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ → dist (f x) (f y) < ε)
    (hw : ∀ i < P.m, P.width i < δ) :
    ‖P.leftSum f - ∫ x in a..b, f x‖ ≤ ε * (b - a) := by
  have hi : ∀ i < P.m, IntervalIntegrable f volume (P.t i) (P.t (i + 1)) :=
    fun i h => ContinuousOn.intervalIntegrable_of_Icc (P.mono (Nat.le_succ i))
      (hf.mono (Icc_subset_Icc (P.mem h.le).1 (P.mem h).2))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [P.start, P.stop] at hsum
  rw [leftSum, ← hsum, ← Finset.sum_sub_distrib, ← P.widths_sum, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i h => ?_
  have him := Finset.mem_range.mp h
  have hit := P.mono (Nat.le_succ i)
  have hbd : ∀ x ∈ Ι (P.t i) (P.t (i + 1)), ‖f (P.t i) - f x‖ ≤ ε := by
    rw [uIoc_of_le hit]
    intro x hx
    rw [← dist_eq_norm]
    apply le_of_lt (hu _ (P.mem him.le) x ⟨(P.mem him.le).1.trans hx.1.le,
      hx.2.trans (P.mem him).2⟩ ?_)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
    have hh := hw i him
    unfold width at hh
    linarith [hx.2]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi i him),
    intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hit)] at he
  exact he

theorem tendsto_leftSum {P : ℕ → Mesh a b} (hP : Refines P) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun k => (P k).leftSum f) atTop (𝓝 (∫ x in a..b, f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd := sub_pos.mpr hab
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf)
    (ε / 2 / (b - a)) (by positivity)
  filter_upwards [hP δ hδ] with k hk
  rw [dist_eq_norm]
  apply ((P k).leftSum_error hf hu hk).trans_lt
  rw [div_mul_cancel₀ _ hd.ne']
  exact half_lt_self hε

end Mesh

/-- Discrete physical input on the left-step transfers for [a,b]. The
right side is the product of the constant reference traces at period L
with exponents given by the respective fractions of the interval.
`finite` is precisely where noncommutative Schatten Hölder is needed. -/
structure StepTraces (D : Traces) (R a b : ℝ) (K : H →L[ℂ] H) where
  partitions : ℕ → Mesh a b
  refines : Mesh.Refines partitions
  transfers : ℕ → H →L[ℂ] H
  convergence : Tendsto transfers atTop (𝓝 K)
  finite : ∀ k (s : Finset ℕ),
    (∑ i ∈ s, singular (transfers k) i ^ (halfTime R / (b - a))) ≤
      ∏ j ∈ Finset.range (partitions k).m,
        D.short (rise R ((partitions k).t j)) ^ ((partitions k).width j / (b - a))

theorem StepTraces.schatten {D : Traces} {R a b : ℝ} {K : H →L[ℂ] H}
    (S : StepTraces D R a b K) (hR : 0 < R) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ halfTime R) : SchattenBound K (halfTime R / (b - a)) (D.cost R a b) := by
  let f := fun t => D.logL (rise R t) / halfTime R
  have hf : ContinuousOn f (Icc a b) :=
    (D.logL_cont.comp (show Continuous (rise R) by unfold rise; fun_prop).continuousOn
      (fun _ ht => rise_mem hR (Icc_subset_Icc ha hb ht))).div_const _
  have hL := halfTime_pos hR
  have hd := sub_pos.mpr hab
  rw [D.cost_integral hR ha hab.le hb]
  refine schatten_limit (div_pos hL hd) S.convergence
    (Mesh.tendsto_leftSum S.refines hab hf) ?_
  intro k s
  apply (S.finite k s).trans_eq
  rw [Mesh.leftSum, Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_congr rfl fun j hj => ?_
  have ht := (S.partitions k).mem (Finset.mem_range.mp hj).le
  have hp := D.short_pos _ (rise_mem hR (Icc_subset_Icc ha hb ht))
  rw [Real.rpow_def_of_pos hp]
  unfold Traces.logL
  congr 1
  field_simp

end Ordered.Pressure
