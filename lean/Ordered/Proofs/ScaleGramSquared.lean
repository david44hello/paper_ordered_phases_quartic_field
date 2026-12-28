-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientUniform
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Lemma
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

/-! The second moment of the difference of two finite orthonormal
expansions. The mixed term contains the squared Gram entries. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Ordered.ScaleEvolution

namespace Overlap

variable {I J E Ω : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace Ω] (μ : Measure Ω)
  {u : I → E} {v : J → E} {W : I → Ω → ℝ} {Z : J → Ω → ℝ}

lemma cross (hW : ∀ i, MemLp (W i) 2 μ) (hZ : ∀ j, MemLp (Z j) 2 μ)
    (hWZ : ∀ i j, (∫ ω, W i ω * Z j ω ∂μ) = ⟪u i,v j⟫)
    (x : I → ℝ) (y : J → ℝ) :
    Integrable (fun ω => ⟪∑ i, (x i * W i ω) • u i,
      ∑ j, (y j * Z j ω) • v j⟫) μ ∧
    (∫ ω, ⟪∑ i, (x i * W i ω) • u i,∑ j, (y j * Z j ω) • v j⟫ ∂μ) =
      ∑ i, ∑ j, ⟪u i,v j⟫ ^ 2 * x i * y j := by
  let F := fun i j ω => (⟪u i,v j⟫ * x i * y j) * (W i ω * Z j ω)
  have hi (i j) (_ : j ∈ Finset.univ) : Integrable (F i j) μ :=
    ((hW i).integrable_mul (hZ j)).const_mul _
  have hr (i) (_ : i ∈ Finset.univ) : Integrable (fun ω => ∑ j, F i j ω) μ :=
    integrable_finsetSum _ (hi i)
  have he (ω) : ⟪∑ i, (x i * W i ω) • u i,∑ j, (y j * Z j ω) • v j⟫ =
      ∑ i, ∑ j, F i j ω := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left,real_inner_smul_right]
    unfold F
    ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hr,?_⟩
  rw [integral_finsetSum _ hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hi i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [F,integral_const_mul,hWZ]
  ring

lemma orthonormal_sum (hu : Orthonormal ℝ u) (hW : ∀ i, MemLp (W i) 2 μ)
    (hWW : ∀ i k, (∫ ω, W i ω * W k ω ∂μ) = ⟪u i,u k⟫)
    (x : I → ℝ) :
    Integrable (fun ω => ‖∑ i, (x i * W i ω) • u i‖ ^ 2) μ ∧
    (∫ ω, ‖∑ i, (x i * W i ω) • u i‖ ^ 2 ∂μ) = ∑ i, x i ^ 2 := by
  have h := cross μ (u := u) (v := u) hW hW hWW x x
  simp only [real_inner_self_eq_norm_sq] at h
  refine ⟨h.1,h.2.trans ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,hu.1 i]
    ring
  · intro k _ hk
    rw [orthonormal_iff_ite.mp hu]
    simp [Ne.symm hk]
  · simp

theorem gram_squared (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hW : ∀ i, MemLp (W i) 2 μ) (hZ : ∀ j, MemLp (Z j) 2 μ)
    (hWW : ∀ i k, (∫ ω, W i ω * W k ω ∂μ) = ⟪u i,u k⟫)
    (hZZ : ∀ j l, (∫ ω, Z j ω * Z l ω ∂μ) = ⟪v j,v l⟫)
    (hWZ : ∀ i j, (∫ ω, W i ω * Z j ω ∂μ) = ⟪u i,v j⟫)
    (x : I → ℝ) (y : J → ℝ) :
    Integrable (fun ω => ‖(∑ i, (x i * W i ω) • u i) -
      ∑ j, (y j * Z j ω) • v j‖ ^ 2) μ ∧
    (∫ ω, ‖(∑ i, (x i * W i ω) • u i) -
      ∑ j, (y j * Z j ω) • v j‖ ^ 2 ∂μ) =
      (∑ i, x i ^ 2) + (∑ j, y j ^ 2) -
        2 * ∑ i, ∑ j, ⟪u i,v j⟫ ^ 2 * x i * y j := by
  have hx := orthonormal_sum μ hu hW hWW x
  have hy := orthonormal_sum μ hv hZ hZZ y
  have hxy := cross μ hW hZ hWZ x y
  have he (a b : E) : ‖a-b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ⟪a,b⟫ :=
    (norm_sub_sq_real a b).trans (by ring)
  simp_rw [he]
  refine ⟨(hx.1.add hy.1).sub (hxy.1.const_mul 2),?_⟩
  erw [integral_sub (hx.1.add hy.1) (hxy.1.const_mul 2),
    integral_add hx.1 hy.1,integral_const_mul,hx.2,hy.2,hxy.2]

end Overlap

end Ordered.ScaleEvolution
end
