-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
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
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

/-! Centered Gaussian processes on any index set. The covariance determines
the law on the product space, and short linear combinations stay jointly
Gaussian. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
namespace Ordered.RingLoop.Cut

variable {T S Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {P : Measure Ω} {Q : Measure Λ}

theorem combine {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) {Y : S → Ω → ℝ}
    (h : ∀ s, ∃ (i j k : T) (x y z : ℝ), ∀ ω, Y s ω = x * X i ω + y * X j ω + z * X k ω) :
    IsGaussianProcess Y P := by
  classical
  apply hX.of_isGaussianProcess
  intro s
  obtain ⟨i,j,k,x,y,z,he⟩ := h s
  let I : Finset T := {i,j,k}
  let L (l : T) (hl : l ∈ I) : (I → ℝ) →L[ℝ] ℝ := .proj ⟨l,hl⟩
  exact ⟨I,x • L i (by simp [I]) + y • L j (by simp [I]) + z • L k (by simp [I]),he⟩

theorem dual_sum {I : Type} [Fintype I] [DecidableEq I]
    (L : StrongDual ℝ (I → ℝ)) (v : I → ℝ) :
    L v = ∑ i, L (Pi.single i 1) * v i := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm,← smul_eq_mul,← map_smul]
  congr 1
  rw [← Pi.single_smul]
  simp

private theorem dual_law {I : Type} [Fintype I] [DecidableEq I] {X : I → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i => X i ω) P) (h₀ : ∀ i, (∫ ω, X i ω ∂P) = 0)
    (L : StrongDual ℝ (I → ℝ)) :
    (∫ ω, (L ∘ fun ω i => X i ω) ω ∂P) = 0 ∧
      Var[L ∘ (fun ω i => X i ω); P] =
        ∑ i, ∑ j, L (Pi.single i 1) * L (Pi.single j 1) * cov[X i,X j; P] := by
  have hm (i) : MemLp (X i) 2 P := (hX.eval i).memLp_two
  have := hX.isProbabilityMeasure
  have he : (L ∘ fun ω i => X i ω) = fun ω => ∑ i, L (Pi.single i 1) * X i ω := by
    funext ω
    exact dual_sum L _
  have hc (i) : MemLp (fun ω => L (Pi.single i 1) * X i ω) 2 P := (hm i).const_mul _
  rw [he]
  constructor
  · rw [integral_finsetSum _ fun i _ => (hc i).integrable (by norm_num)]
    simp [integral_const_mul,h₀]
  rw [← covariance_self (memLp_finsetSum _ fun i _ => hc i).aemeasurable,
    covariance_fun_sum_fun_sum hc hc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left,covariance_const_mul_right]
  ring

/-- Mean zero and covariance determine the law of a Gaussian process. -/
theorem same_law {X : T → Ω → ℝ} {Y : T → Λ → ℝ}
    (mX : ∀ t, Measurable (X t)) (mY : ∀ t, Measurable (Y t))
    (gX : IsGaussianProcess X P) (gY : IsGaussianProcess Y Q)
    (hX : ∀ t, (∫ ω, X t ω ∂P) = 0) (hY : ∀ t, (∫ ω, Y t ω ∂Q) = 0)
    (hc : ∀ s t, cov[X s,X t; P] = cov[Y s,Y t; Q]) :
    P.map (fun ω t => X t ω) = Q.map (fun ω t => Y t ω) := by
  classical
  have := gX.isProbabilityMeasure
  have := gY.isProbabilityMeasure
  have h₁ := isProjectiveLimit_map (P := P) (X := X) (Measurable.of_eval mX).aemeasurable
  have h₂ := isProjectiveLimit_map (P := Q) (X := Y) (Measurable.of_eval mY).aemeasurable
  have he (I : Finset T) : P.map (fun ω => I.restrict (X · ω)) =
      Q.map (fun ω => I.restrict (Y · ω)) := by
    have g₁ := gX.hasGaussianLaw I
    have g₂ := gY.hasGaussianLaw I
    have := g₁.isGaussian_map
    have := g₂.isGaussian_map
    apply Measure.ext_of_charFunDual
    funext L
    obtain ⟨e₁,v₁⟩ := dual_law (X := fun i : I => X i) g₁ (fun i => hX i) L
    obtain ⟨e₂,v₂⟩ := dual_law (X := fun i : I => Y i) g₂ (fun i => hY i) L
    rw [g₁.charFunDual_map_eq,g₂.charFunDual_map_eq]
    erw [e₁,e₂,v₁,v₂]
    simp only [hc]
  have (I : Finset T) : IsProbabilityMeasure (P.map (fun ω => I.restrict (X · ω))) :=
    (Measure.isProbabilityMeasure_map_iff (gX.hasGaussianLaw I).aemeasurable).mpr inferInstance
  exact h₁.unique (fun I => (h₂ I).trans (he I).symm)

end Ordered.RingLoop.Cut
end
