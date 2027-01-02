-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Convex.Contractible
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
public import Mathlib.Topology.Sheaves.Init

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace QuarticField.Continuation

/-- The interval of convergence determines the real-axis ratios of all analytic limits. -/
theorem ratios {A B C D : ℂ → ℂ}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hC : Differentiable ℂ C) (hD : Differentiable ℂ D)
    (hb : ∀ x : ℝ, B x ≠ 0) (hd : ∀ x : ℝ, D x ≠ 0)
    {u v : ℝ} (huv : u < v)
    (h : ∀ x : ℝ, x ∈ Ioo u v → A x / B x = C x / D x) :
    ∀ x : ℝ, A x / B x = C x / D x := by
  have he : (u : ℂ) ∈ closure ({z : ℂ | A z * D z = C z * B z} \
      {(u : ℂ)}) := by
    have ht : Tendsto Complex.ofReal (𝓝[>] u) (𝓝 (u : ℂ)) :=
      (Complex.continuous_ofReal.tendsto u).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds huv)]
      with x hx hx'
    have lt : u < x := hx
    exact ⟨(div_eq_div_iff (hb x) (hd x)).mp (h x ⟨lt, hx'⟩),
      fun heq => lt.ne' (Complex.ofReal_injective heq)⟩
  have a : AnalyticOnNhd ℂ (fun z => A z * D z) univ :=
    (hA.mul hD).differentiableOn.analyticOnNhd isOpen_univ
  have b : AnalyticOnNhd ℂ (fun z => C z * B z) univ :=
    (hC.mul hB).differentiableOn.analyticOnNhd isOpen_univ
  intro x
  exact (div_eq_div_iff (hb x) (hd x)).mpr
    (a.eqOn_of_preconnected_of_mem_closure b isPreconnected_univ (mem_univ _) he (mem_univ _))

/-- Normal subsequences of numerator-denominator pairs give full pointwise convergence. -/
theorem propagate (N D : ℕ → ℂ → ℂ) {u v : ℝ} (huv : u < v)
    (h : ∀ x : ℝ, x ∈ Ioo u v → ∃ z, Tendsto (fun n => N n x / D n x) atTop (𝓝 z))
    (hsub : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ (τ : ℕ → ℕ) (A B : ℂ → ℂ),
      StrictMono τ ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∀ x : ℝ, B x ≠ 0) ∧
      (∀ x : ℝ, Tendsto (fun n => N (σ (τ n)) x) atTop (𝓝 (A x))) ∧
      (∀ x : ℝ, Tendsto (fun n => D (σ (τ n)) x) atTop (𝓝 (B x)))) :
    ∀ x : ℝ, ∃ z, Tendsto (fun n => N n x / D n x) atTop (𝓝 z) := by
  obtain ⟨τ, A, B, ht, ha, hb, hn, hN, hD⟩ := hsub id strictMono_id
  intro x
  refine ⟨A x / B x, tendsto_of_subseq_tendsto ?_⟩
  intro σ hσ
  obtain ⟨ρ, _, hρ⟩ := strictMono_subseq_of_tendsto_atTop hσ
  obtain ⟨κ, C, E, hk, hc, he, he0, hC, hE⟩ := hsub (σ ∘ ρ) hρ
  have eq : ∀ y : ℝ, A y / B y = C y / E y := by
    refine ratios ha hb hc he hn he0 huv ?_
    intro y hy
    obtain ⟨z, hz⟩ := h y hy
    have h₁ : A y / B y = z := tendsto_nhds_unique ((hN y).div (hD y) (hn y))
      (hz.comp ht.tendsto_atTop)
    have h₂ : C y / E y = z := tendsto_nhds_unique ((hC y).div (hE y) (he0 y))
      (hz.comp (hρ.comp hk).tendsto_atTop)
    exact h₁.trans h₂.symm
  rw [eq x]
  exact ⟨ρ ∘ κ, (hC x).div (hE x) (he0 x)⟩

end QuarticField.Continuation
end
