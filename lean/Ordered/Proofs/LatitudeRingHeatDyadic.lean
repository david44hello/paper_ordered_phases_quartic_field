-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatApplication
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init

/-! Sections of a contractive semigroup at all positive times, built from dyadic times off one null set. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Contractive symmetric semigroup at positive times, continuous at zero. -/
structure Semigroup (T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop where
  add : ∀ s > 0, ∀ t > 0, ∀ x, T s (T t x) = T (s+t) x
  symm : ∀ t > 0, ∀ x y, ⟪T t x, y⟫ = ⟪x, T t y⟫
  norm : ∀ t > 0, ∀ x, ‖T t x‖ ≤ ‖x‖
  zero : ∀ x, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x)

/-- Sections of the kernel at one time. -/
structure Sections (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (k : X → Lp ℝ 2 μ) (C : ℝ) : Prop where
  meas : StronglyMeasurable k
  bound : ∀ᵐ x ∂μ, ‖k x‖ ≤ C
  apply : ∀ g, ⇑(A g) =ᵐ[μ] fun x => ⟪k x, g⟫

namespace Semigroup

variable {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (h : Semigroup T)
include h

theorem modulus {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Lp ℝ 2 μ) :
    ‖T (s+t) x - T s x‖ ≤ ‖T t x - x‖ := by
  rw [← h.add s hs t ht, ← map_sub]
  exact h.norm s hs _

theorem continuousOn (x : Lp ℝ 2 μ) : ContinuousOn (fun t => T t x) (Ioi 0) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨d,hd,h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (h.zero x) ε hε
  refine ⟨d,hd,fun {t} ht hts => ?_⟩
  rw [mem_Ioi] at ht hs
  rcases lt_trichotomy t s with hl | he | hl
  · have h2 := h1 (show s-t ∈ Ioi 0 from sub_pos.mpr hl) (by
      rw [Real.dist_eq, sub_zero, abs_sub_comm, ← Real.dist_eq]; exact hts)
    rw [dist_comm, dist_eq_norm]
    have h3 := h.modulus ht (sub_pos.mpr hl) x
    rw [add_sub_cancel] at h3
    rw [dist_eq_norm] at h2
    exact h3.trans_lt h2
  · rw [he, dist_self]; exact hε
  · have h2 := h1 (show t-s ∈ Ioi 0 from sub_pos.mpr hl) (by
      rw [Real.dist_eq, sub_zero, ← Real.dist_eq]; exact hts)
    have h3 := h.modulus hs (sub_pos.mpr hl) x
    rw [add_sub_cancel] at h3
    rw [dist_eq_norm] at h2 ⊢
    exact h3.trans_lt h2

end Semigroup

/-- Dyadic times. -/
def tau (n : ℕ) : ℝ := (1/2)^n

theorem tau_pos (n : ℕ) : 0 < tau n := by unfold tau; positivity
theorem tau_next (n : ℕ) : tau n = tau (n+1) + tau (n+1) := by unfold tau; rw [pow_succ]; ring
theorem tau_limit : Tendsto tau atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem tau_exists {s : ℝ} (hs : 0 < s) : ∃ n, tau n < s :=
  (tau_limit.eventually (gt_mem_nhds hs)).exists

section Build
variable {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (h : Semigroup T)
  {k : ℕ → X → Lp ℝ 2 μ} {C : ℕ → ℝ} (hk : ∀ n, Sections (T (tau n)) (k n) (C n))
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]

include h hk

theorem good_set : ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧
    ∀ x ∈ S, ∀ n, ‖k n x‖ ≤ C n ∧ T (tau (n+1)) (k (n+1) x) = k n x := by
  have ha : ∀ᵐ x ∂μ, ∀ n, ‖k n x‖ ≤ C n ∧ T (tau (n+1)) (k (n+1) x) = k n x := by
    rw [ae_all_iff]
    intro n
    have hd : ∀ᵐ x ∂μ, ∀ j, ⟪T (tau (n+1)) (k (n+1) x), TopologicalSpace.denseSeq (Lp ℝ 2 μ) j⟫ =
        ⟪k n x, TopologicalSpace.denseSeq (Lp ℝ 2 μ) j⟫ := by
      rw [ae_all_iff]
      intro j
      let g := TopologicalSpace.denseSeq (Lp ℝ 2 μ) j
      have h1 := (hk (n+1)).apply (T (tau (n+1)) g)
      rw [h.add _ (tau_pos _) _ (tau_pos _), ← tau_next] at h1
      filter_upwards [h1, (hk n).apply g] with x a b
      change ⟪T (tau (n+1)) (k (n+1) x), g⟫ = ⟪k n x, g⟫
      rw [h.symm _ (tau_pos _), ← a, b]
    filter_upwards [(hk n).bound, hd] with x a b
    refine ⟨a, ?_⟩
    apply ext_inner_right ℝ
    intro g
    have hc : Dense {g : Lp ℝ 2 μ | ⟪T (tau (n+1)) (k (n+1) x), g⟫ = ⟪k n x, g⟫} :=
      (TopologicalSpace.denseRange_denseSeq (Lp ℝ 2 μ)).mono (by rintro _ ⟨j,rfl⟩; exact b j)
    have hcl : IsClosed {g : Lp ℝ 2 μ | ⟪T (tau (n+1)) (k (n+1) x), g⟫ = ⟪k n x, g⟫} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have := hc.closure_eq
    rw [hcl.closure_eq] at this
    exact (this ▸ mem_univ g : g ∈ {g : Lp ℝ 2 μ | _})
  obtain ⟨Z,hZ,hZm,hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  refine ⟨Zᶜ, hZm.compl, measure_eq_zero_iff_ae_notMem.mp hZ0, fun x hx => ?_⟩
  by_contra hn
  exact hx (hZ hn)

variable {S : Set X} (hS : MeasurableSet S) (hSa : ∀ᵐ x ∂μ, x ∈ S)
  (hSg : ∀ x ∈ S, ∀ n, ‖k n x‖ ≤ C n ∧ T (tau (n+1)) (k (n+1) x) = k n x)

omit hk [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
include hSg in
theorem section_step {x : X} (hx : x ∈ S) {s : ℝ} (n : ℕ) (hs : tau n < s) (m : ℕ) :
    T (s - tau (n+m)) (k (n+m) x) = T (s - tau n) (k n x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : tau (n+m+1) < tau (n+m) := by
      have := tau_next (n+m); have := tau_pos (n+m+1); linarith
    have h2 : tau (n+m) ≤ tau n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [← ih, ← (hSg x hx (n+m)).2, h.add _ (by linarith) _ (tau_pos _)]
    congr 2
    have := tau_next (n+m)
    change s - tau (n+m+1) = _
    linarith

omit h hk

/-- Least dyadic index below a positive time. -/
def index (s : Ioi (0:ℝ)) : ℕ := Nat.find (tau_exists s.2)

theorem index_lt (s : Ioi (0:ℝ)) : tau (index s) < s.1 := Nat.find_spec (tau_exists s.2)

variable (T k S) in
/-- Sections at every positive time, zero on the exceptional set. -/
def flowSection (s : Ioi (0:ℝ)) : X → Lp ℝ 2 μ :=
  S.indicator fun x => T (s.1 - tau (index s)) (k (index s) x)

include h hSg

omit [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem flowSection_eq {x : X} (hx : x ∈ S) (s : Ioi (0:ℝ)) (n : ℕ) (hn : tau n < s.1) :
    flowSection T k S s x = T (s.1 - tau n) (k n x) := by
  rw [flowSection, indicator_of_mem hx]
  have hi : index s ≤ n := Nat.find_min' _ hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact (section_step h hSg hx (index s) (index_lt s) m).symm

omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem flowSection_cont (x : X) : Continuous fun s => flowSection T k S s x := by
  by_cases hx : x ∈ S
  · rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨n,hn⟩ := tau_exists s.2
    have h1 : ContinuousAt (fun r : Ioi (0:ℝ) => T (r.1 - tau n) (k n x)) s := by
      have h2 := (h.continuousOn (k n x)).continuousAt (Ioi_mem_nhds (sub_pos.mpr hn))
      exact ContinuousAt.comp (f := fun r : Ioi (0:ℝ) => r.1 - tau n) h2 (by fun_prop)
    refine h1.congr ?_
    filter_upwards [(continuous_subtype_val.tendsto s).eventually (lt_mem_nhds hn)] with r hr
    exact (flowSection_eq h hSg hx r n hr).symm
  · have : (fun s => flowSection T k S s x) = fun _ => 0 := by
      funext s; exact indicator_of_notMem hx _
    rw [this]
    exact continuous_const

omit [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem flowSection_add {x : X} (s t : Ioi (0:ℝ)) :
    T t.1 (flowSection T k S s x) = flowSection T k S ⟨t.1+s.1, add_pos t.2 s.2⟩ x := by
  by_cases hx : x ∈ S
  · have h1 := index_lt s
    have h2 : (0:ℝ) < t.1 := t.2
    rw [flowSection_eq h hSg hx s _ h1, h.add _ h2 _ (sub_pos.mpr h1),
      flowSection_eq h hSg hx ⟨t.1+s.1,_⟩ (index s) (by change _ < t.1+s.1; linarith)]
    congr 2
    change _ = t.1 + s.1 - _
    ring
  · unfold flowSection
    rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]

include hSa hk

omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem flowSection_apply (s : Ioi (0:ℝ)) (g : Lp ℝ 2 μ) :
    ⇑(T s.1 g) =ᵐ[μ] fun x => ⟪flowSection T k S s x, g⟫ := by
  have h1 := index_lt s
  have h2 := (hk (index s)).apply (T (s.1 - tau (index s)) g)
  rw [h.add _ (tau_pos _) _ (sub_pos.mpr h1), add_sub_cancel] at h2
  filter_upwards [h2, hSa] with x a hx
  rw [a, flowSection_eq h hSg hx s _ h1, h.symm _ (sub_pos.mpr h1)]

omit hSa in
include hS in
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem flowSection_meas (s : Ioi (0:ℝ)) : StronglyMeasurable (flowSection T k S s) :=
  ((T (s.1 - tau (index s))).continuous.comp_stronglyMeasurable (hk (index s)).meas).indicator hS

omit hSa hk in
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem flowSection_bound (s : Ioi (0:ℝ)) (x : X) :
    ‖flowSection T k S s x‖ ≤ |C (index s)| := by
  by_cases hx : x ∈ S
  · rw [flowSection, indicator_of_mem hx]
    exact (h.norm _ (sub_pos.mpr (index_lt s)) _).trans
      (((hSg x hx _).1).trans (le_abs_self _))
  · rw [flowSection, indicator_of_notMem hx, norm_zero]
    exact abs_nonneg _

end Build

end Ordered.Charts.RingHeat
end
