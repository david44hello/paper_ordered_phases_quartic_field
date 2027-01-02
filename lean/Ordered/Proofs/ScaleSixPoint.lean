-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSecond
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init

/-! An exact six-point differentiation rule for restrictions of the second gradient to lines. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace SixPoint
variable {f g : ℝ → ℝ}

def odd (f : ℝ → ℝ) (t : ℝ) := f t - f (-t)
def stencil (f : ℝ → ℝ) (t : ℝ) :=
  45 * odd f t - 9 * odd f (2*t) + odd f (3*t)

def Exact (f : ℝ → ℝ) : Prop :=
  ∃ v, HasDerivAt f v 0 ∧ ∀ t, 60*t*v = stencil f t

def Quad (f : ℝ → ℝ) : Prop := ∃ a b c : ℝ, ∀ t, f t = a+b*t+c*t^2
def Cubic (f : ℝ → ℝ) : Prop := ∃ a b c d : ℝ, ∀ t, f t = a+b*t+c*t^2+d*t^3

theorem Exact.scale (hf : Exact f) (a : ℝ) : Exact (fun t => a*f t) := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨_,hu.const_mul a,fun t => ?_⟩
  have h := he t
  unfold stencil odd at h ⊢
  linear_combination a*h

theorem Exact.sub (hf : Exact f) (hg : Exact g) : Exact (fun t => f t-g t) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,hd⟩ := hg
  refine ⟨_,hu.sub hv,fun t => ?_⟩
  have h := he t
  have k := hd t
  unfold stencil odd at h k ⊢
  linear_combination h-k

theorem Exact.sum {F : I → ℝ → ℝ} (h : ∀ i, Exact (F i)) :
    Exact (fun t => ∑ i, F i t) := by
  choose v hv he using h
  refine ⟨_,HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hv i),fun t => ?_⟩
  simp only [stencil,odd,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => he i t

theorem linear {a b : ℝ} : Exact (fun t => a+b*t) := by
  refine ⟨_,((hasDerivAt_id' (0:ℝ)).const_mul b).const_add a,fun t => ?_⟩
  unfold stencil odd
  ring

theorem Quad.mul (hf : Quad f) (hg : Cubic g) : Exact (fun t => f t*g t) := by
  obtain ⟨a,b,c,hf⟩ := hf
  obtain ⟨d,e,k,m,hg⟩ := hg
  have hi := hasDerivAt_id' (0:ℝ)
  have hd := (((hi.const_mul b).const_add a).add ((hi.pow 2).const_mul c)).mul
    ((((hi.const_mul e).const_add d).add ((hi.pow 2).const_mul k)).add ((hi.pow 3).const_mul m))
  simp only [hf,hg]
  refine ⟨_,hd,fun t => ?_⟩
  unfold stencil odd
  norm_num
  ring

theorem affine (a b : ℝ) : Quad (fun t => a+t*b) :=
  ⟨a,b,0,fun t => by ring⟩

theorem Quad.cubic (hf : Quad f) : Cubic f := by
  obtain ⟨a,b,c,h⟩ := hf
  exact ⟨a,b,c,0,fun t => by rw [h]; ring⟩

theorem Cubic.scale (hf : Cubic f) (r : ℝ) : Cubic (fun t => r*f t) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  exact ⟨r*a,r*b,r*c,r*d,fun t => by simp only [h]; ring⟩

theorem Quad.scale (hf : Quad f) (r : ℝ) : Quad (fun t => r*f t) := by
  obtain ⟨a,b,c,h⟩ := hf
  exact ⟨r*a,r*b,r*c,fun t => by simp only [h]; ring⟩

end SixPoint

end Ordered.ScaleEvolution
end
