-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.MassInterpolation
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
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
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.PiTensorProduct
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

/-! Observation argument in Section 8. Variables are centered, so adding
a deterministic mean has no effect on the order or covariance calculation. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ordered.Thermal

variable {I : Type} [Fintype I] {w : I → ℝ} {a : ℝ} {Γ C : I → I → ℝ}

def observe (a : ℝ) (v : (I → ℝ) × (I → ℝ)) : I → ℝ :=
  fun z => Real.sqrt a * v.1 z + v.2 z

omit [Fintype I] in
theorem observe_mono (a : ℝ) : Monotone (observe (I := I) a) := by
  intro v v' h z
  exact add_le_add (mul_le_mul_of_nonneg_left (h.1 z) (Real.sqrt_nonneg _)) (h.2 z)

/-- A joint law and regression. FKG is used only for covariance with
one coordinate. The regression derivative and conditional moment are
specified separately so that both comparisons use the same kernel. -/
structure Observation (w : I → ℝ) (a : ℝ) (Γ C : I → I → ℝ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : ProbabilityMeasure Ω
  X : I → Ω → ℝ
  Z : I → Ω → ℝ
  field : ∀ i, MemLp (X i) 2 μ.toMeasure
  noise : ∀ i, MemLp (Z i) 2 μ.toMeasure
  zero : ∀ i, (∫ u, Z i u ∂μ.toMeasure) = 0
  indep : ∀ i j, IndepFun (Z i) (X j) μ.toMeasure
  cov : ∀ i j, (∫ u, X i u * X j u ∂μ.toMeasure) = C i j
  assoc : ∀ F : ((I → ℝ) × (I → ℝ)) → ℝ, Monotone F →
    ∀ j, Integrable (fun u => F (fun i => X i u, fun i => Z i u) * X j u) μ.toMeasure →
      0 ≤ ∫ u, F (fun i => X i u, fun i => Z i u) * X j u ∂μ.toMeasure
  f : I → (I → ℝ) → ℝ
  K : (I → ℝ) → I → I → ℝ
  upper : ∀ v i j, K v i j ≤ Γ i j
  deriv : ∀ x (u v : I → ℝ) (t : ℝ), HasDerivAt (fun s => f x (fun i => u i + s*v i))
    (∑ i, Real.sqrt a * w i * K (fun j => u j + t*v j) x i * v i) t
  regress : ∀ x, MemLp (fun u => f x (observe a (fun i => X i u,fun i => Z i u))) 2 μ.toMeasure
  cond : ∀ x y, Integrable (fun u =>
    K (observe a (fun i => X i u,fun i => Z i u)) x y) μ.toMeasure
  residual : ∀ x y, (∫ u, (X x u - f x (observe a (fun i => X i u,fun i => Z i u))) *
    X y u ∂μ.toMeasure) =
      ∫ u, K (observe a (fun i => X i u,fun i => Z i u)) x y ∂μ.toMeasure

attribute [instance] Observation.mΩ

namespace Observation

variable (D : Observation w a Γ C)

def Y (u : D.Ω) : I → ℝ := observe a (fun i => D.X i u,fun i => D.Z i u)

def predictor (w : I → ℝ) (a : ℝ) (Γ : I → I → ℝ) (x : I) (z : I → ℝ) :=
  ∑ i, Real.sqrt a * w i * Γ x i * z i

theorem increasing (hw : ∀ i, 0 ≤ w i) (x : I) :
    Monotone (fun z => predictor w a Γ x z - D.f x z) := by
  intro u z huz
  let v := fun i => z i - u i
  let p := fun t : ℝ => fun i => u i + t*v i
  let g := fun t : ℝ => predictor w a Γ x (p t) - D.f x (p t)
  have hp (t : ℝ) : HasDerivAt (fun s => predictor w a Γ x (p s))
      (∑ i, Real.sqrt a * w i * Γ x i * v i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (v i)).const_add
      (u i)).const_mul (Real.sqrt a * w i * Γ x i)
  have hg (t : ℝ) := (hp t).sub (D.deriv x u v t)
  have hmono : Monotone g := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (hg t).differentiableAt
    intro t
    rw [show _root_.deriv g t = _ from (hg t).deriv]
    apply sub_nonneg.mpr
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (D.upper _ _ _) (mul_nonneg (Real.sqrt_nonneg _) (hw i)))
      (sub_nonneg.mpr (huz i))
  have h0 : p 0 = u := by ext; simp [p]
  have h1 : p 1 = z := by ext; simp [p,v]
  simpa only [g,h0,h1] using hmono zero_le_one

theorem cross (i y : I) :
    Integrable (fun u => D.Y u i * D.X y u) D.μ.toMeasure ∧
      (∫ u, D.Y u i * D.X y u ∂D.μ.toMeasure) = Real.sqrt a * C i y := by
  have hx : Integrable (fun u => D.X i u * D.X y u) D.μ.toMeasure :=
    (D.field i).integrable_mul (D.field y)
  have hz : Integrable (fun u => D.Z i u * D.X y u) D.μ.toMeasure :=
    (D.noise i).integrable_mul (D.field y)
  have h (u) : D.Y u i * D.X y u =
      Real.sqrt a * (D.X i u * D.X y u) + D.Z i u * D.X y u := by
    simp only [Y,observe,add_mul,mul_assoc]
  simp_rw [h]
  refine ⟨(hx.const_mul _).add hz,?_⟩
  rw [integral_add (hx.const_mul _) hz,integral_const_mul,D.cov,
    (D.indep i y).integral_fun_mul_eq_mul_integral (D.noise i).aestronglyMeasurable
      (D.field y).aestronglyMeasurable, D.zero, zero_mul,add_zero]

include D in
theorem total (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a) (x y : I) :
    C x y ≤ Γ x y + a * ∑ i, w i * Γ x i * C i y := by
  let T := fun u => predictor w a Γ x (D.Y u) * D.X y u
  let U := fun u => D.f x (D.Y u) * D.X y u
  let f := fun i u => (Real.sqrt a * w i * Γ x i) * (D.Y u i * D.X y u)
  have hf (i) (_ : i ∈ Finset.univ) : Integrable (f i) D.μ.toMeasure :=
    (D.cross i y).1.const_mul _
  have he : T = fun u => ∑ i, f i u := by
    ext u
    simp only [T,predictor,Finset.sum_mul,f,mul_assoc]
  have ht : Integrable T D.μ.toMeasure := he.symm ▸ integrable_finsetSum _ hf
  have hu : Integrable U D.μ.toMeasure := (D.regress x).integrable_mul (D.field y)
  have hT : (∫ u, T u ∂D.μ.toMeasure) = a * ∑ i, w i * Γ x i * C i y := by
    rw [he,integral_finsetSum _ hf,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [integral_const_mul,(D.cross i y).2]
    linear_combination w i * Γ x i * C i y * (Real.sq_sqrt ha)
  have hm : (∫ u, U u ∂D.μ.toMeasure) ≤ ∫ u, T u ∂D.μ.toMeasure := by
    apply sub_nonneg.mp
    rw [← integral_sub ht hu]
    let F := (fun z => predictor w a Γ x z - D.f x z) ∘ observe a
    have hF : Monotone F := (D.increasing hw x).comp (observe_mono a)
    have heq : (fun u => T u - U u) = fun u =>
        F (fun i => D.X i u,fun i => D.Z i u) * D.X y u := by
      ext u
      simp only [T,U,Y,F,Function.comp_apply,sub_mul]
    rw [heq]
    exact D.assoc _ hF y (heq ▸ (show Integrable (fun u => T u - U u) D.μ.toMeasure from ht.sub hu))
  have hK : (∫ u, D.K (D.Y u) x y ∂D.μ.toMeasure) ≤ Γ x y := by
    simpa [Y] using integral_mono (D.cond x y) (integrable_const (Γ x y))
      (fun _ => D.upper _ x y)
  have hres : C x y - (∫ u, U u ∂D.μ.toMeasure) ≤ Γ x y := by
    have hxy : Integrable (fun u => D.X x u * D.X y u) D.μ.toMeasure :=
      (D.field x).integrable_mul (D.field y)
    rw [← D.cov, ← integral_sub hxy hu]
    unfold U Y
    simp_rw [← sub_mul]
    rw [D.residual]
    exact hK
  linarith

end Observation
end Ordered.Thermal
end
