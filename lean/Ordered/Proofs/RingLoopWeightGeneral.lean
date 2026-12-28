-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopCutoff
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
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
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! Two general facts for Section 22. A Bochner integral of a continuous
curve in L¹ is the pointwise integral of a jointly measurable version.
Convergence of seminorms on a bounded set of coefficient vectors in a
finite-dimensional space is uniform on this set. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace Ordered.RingLoop

section Version
variable {Λ : Type} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]

/-- The integral over a set as a continuous functional on L¹. -/
def overSet (ν : Measure Λ) (s : Set Λ) : Lp ℝ 1 ν →L[ℝ] ℝ :=
  (L1.integralCLM (μ := ν.restrict s) (E := ℝ)).comp (LpToLpRestrictCLM Λ ℝ ℝ ν 1 s)

omit [IsProbabilityMeasure ν] in
theorem overSet_apply (s : Set Λ) (u : Lp ℝ 1 ν) : overSet ν s u = ∫ ω in s, u ω ∂ν := by
  change L1.integralCLM (LpToLpRestrictCLM Λ ℝ ℝ ν 1 s u) = _
  rw [← L1.integral_eq,L1.integral_eq_integral]
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s u)

theorem integral_version {f : ℝ → Lp ℝ 1 ν} (hf : Continuous f) {F : Λ × ℝ → ℝ}
    (hF : Measurable F) {a c : ℝ} (h : a ≤ c)
    (he : ∀ t ∈ Icc a c, ⇑(f t) =ᵐ[ν] fun ω => F (ω,t)) :
    ⇑(∫ t in a..c, f t) =ᵐ[ν] fun ω => ∫ t in a..c, F (ω,t) := by
  let τ := (volume : Measure ℝ).restrict (Ioc a c)
  have hc : IntegrableOn f (Ioc a c) := hf.integrableOn_Ioc
  have hae : ∀ᵐ t ∂τ, t ∈ Ioc a c := ae_restrict_mem measurableSet_Ioc
  have hi : Integrable F (ν.prod τ) := by
    rw [integrable_prod_iff' hF.aestronglyMeasurable]
    constructor
    · filter_upwards [hae] with t ht
      exact (L1.integrable_coeFn (f t)).congr (he t (Ioc_subset_Icc_self ht))
    · refine hc.norm.congr ?_
      filter_upwards [hae] with t ht
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [he t (Ioc_subset_Icc_self ht)] with ω hω
      rw [hω]
  simp only [intervalIntegral.integral_of_le h]
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _)
    hi.integral_prod_left fun s hs _ => ?_
  rw [← overSet_apply,← (overSet ν s).integral_comp_comm hc]
  have hr : Integrable (Function.uncurry fun ω t => F (ω,t)) ((ν.restrict s).prod τ) :=
    by
      have hp := Measure.prod_restrict (μ := ν) (ν := τ) s univ
      rw [Measure.restrict_univ] at hp
      rw [hp]
      exact hi.restrict
  rw [integral_integral_swap hr]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  change overSet ν s (f t) = _
  rw [overSet_apply]
  exact integral_congr_ae (ae_restrict_of_ae (he t (Ioc_subset_Icc_self ht)))

end Version

section Uniform
variable {τ I : Type} [Fintype I] {c : τ → I → ℝ} {M : ℝ} {N : ℕ → (I → ℝ) → ℝ≥0∞}

omit [Fintype I] in
theorem sum_seminorm {J : Type} (s : Finset J) {N : (I → ℝ) → ℝ≥0∞}
    (hadd : ∀ x y, N (x+y) ≤ N x + N y) (hsmul : ∀ (r : ℝ) x, N (r • x) ≤ ‖r‖ₑ * N x)
    (r : J → ℝ) (x : J → I → ℝ) :
    N (∑ j ∈ s, r j • x j) ≤ ∑ j ∈ s, ‖r j‖ₑ * N (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hsmul 0 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (hadd _ _).trans (add_le_add (hsmul _ _) ih)

/-- Pointwise convergence at bounded coefficient vectors is uniform. -/
theorem uniform_seminorm (hc : ∀ t i, |c t i| ≤ M)
    (hadd : ∀ l x y, N l (x+y) ≤ N l x + N l y) (hsmul : ∀ l (r : ℝ) x, N l (r • x) ≤ ‖r‖ₑ * N l x)
    (h : ∀ t, Tendsto (fun l => N l (c t)) atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ t, N l (c t) ≤ ε := by
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent ℝ (range c)
  have : Fintype s := hi.setFinite.fintype
  let B := Module.Basis.span hi
  let φ := LinearMap.toContinuousLinearMap B.equivFun.toLinearMap
  have hmem (t : τ) : c t ∈ Submodule.span ℝ (range (Subtype.val : s → I → ℝ)) := by
    rw [Subtype.range_coe,he]
    exact Submodule.subset_span (mem_range_self t)
  let K := ‖φ‖ * max M 0
  have hb (t : τ) (j : s) : ‖φ ⟨c t,hmem t⟩ j‖ₑ ≤ ENNReal.ofReal K := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_le_pi_norm _ j).trans ((φ.le_opNorm _).trans ?_))
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i =>
      (hc t i).trans (le_max_left _ _)
  have hx (t : τ) : c t = ∑ j : s, φ ⟨c t,hmem t⟩ j • (j : I → ℝ) := by
    have hr := congrArg Subtype.val (B.sum_equivFun ⟨c t,hmem t⟩)
    rw [Submodule.coe_sum] at hr
    refine hr.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Submodule.coe_smul,Module.Basis.span_apply]
    rfl
  have hl : Tendsto (fun l => ∑ j : s, ENNReal.ofReal K * N l (j : I → ℝ)) atTop (𝓝 0) := by
    have hz : (0:ℝ≥0∞) = ∑ _j : s, ENNReal.ofReal K * 0 := by simp
    rw [hz]
    refine tendsto_finsetSum _ fun j _ => ?_
    obtain ⟨t,ht⟩ := hs j.property
    rw [← ht]
    exact ENNReal.Tendsto.const_mul (h t) (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hl.eventually (Iic_mem_nhds hε)] with l hq t
  refine le_trans ?_ hq
  rw [hx t]
  exact (sum_seminorm _ (hadd l) (hsmul l) _ _).trans
    (Finset.sum_le_sum fun j _ => mul_le_mul' (hb t j) le_rfl)

end Uniform

end Ordered.RingLoop
end
