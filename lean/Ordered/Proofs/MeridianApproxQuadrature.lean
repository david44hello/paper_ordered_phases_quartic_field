-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxTensor
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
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
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Std.Internal.Order.Automation

/-! Section 22. Finite point quadrature on compact positive-half supports. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open Matrix
open scoped Matrix.Norms.L2Operator

variable {D : Type} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
  (ν : Measure D) [IsFiniteMeasure ν]

def index (q : SimpleFunc D D) (r : D) : ↥q.range := ⟨q r,q.mem_range_self r⟩

def weight (ν : Measure D) (q : SimpleFunc D D) (i : ↥q.range) :=
  (ν.map (index q)).real {i}

theorem sum_formula (q : SimpleFunc D D) (f : D × D → ℂ) :
    (∫ x, f (q x.1,q x.2) ∂ν.prod ν) =
    ∑ i : ↥q.range, ∑ j : ↥q.range, ((weight ν q i : ℂ) * weight ν q j) * f (i.val,j.val) := by
  have h : Measurable (index q) := q.measurable.subtype_mk
  let g := fun p : ↥q.range × ↥q.range => f (p.1.val,p.2.val)
  have hm : Measurable g := measurable_of_finite _
  change (∫ x, g (Prod.map (index q) (index q) x) ∂ν.prod ν) = _
  rw [← integral_map (h.prodMap h).aemeasurable hm.aestronglyMeasurable,
    ← Measure.map_prod_map ν ν h h, integral_fintype Integrable.of_finite,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show ({(i,j)} : Set (↥q.range × ↥q.range)) = ({i} ×ˢ {j}) by simp,
    measureReal_prod_prod,Complex.real_smul,Complex.ofReal_mul]
  rfl

def grid (d : D) (n : ℕ) : SimpleFunc D D :=
  SimpleFunc.approxOn id measurable_id univ d (mem_univ d) n

theorem grid_limit (d r : D) : Tendsto (fun n => grid d n r) atTop (𝓝 r) :=
  SimpleFunc.tendsto_approxOn measurable_id (mem_univ d) (subset_closure (mem_univ _))

theorem grid_integral (d : D) {f : D × D → ℂ} (hf : Continuous f) :
    Tendsto (fun n => ∫ x, f (grid d n x.1,grid d n x.2) ∂ν.prod ν)
      atTop (𝓝 (∫ x, f x ∂ν.prod ν)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_)
    (integrable_const C) (fun _ => ae_of_all _ fun _ => hC _ (mem_univ _)) ?_
  · exact (hf.measurable.comp ((grid d n).measurable.prodMap
      (grid d n).measurable)).aestronglyMeasurable
  · exact ae_of_all _ fun x => (hf.tendsto _).comp
      ((grid_limit d x.1).prodMk_nhds (grid_limit d x.2))

variable {I J : Type} [Fintype I] [Fintype J]

/-- A column gives one smeared variable as a linear combination of the
labels in its copy of the grid. -/
def mix [DecidableEq I] (e : Fin (Fintype.card (I × J)) ≃ I × J) (u : I → J → ℂ) :
    Matrix (Fin (Fintype.card (I × J))) I ℂ :=
  Matrix.of fun a i => if (e a).1 = i then u i (e a).2 else 0

theorem mix_entry [DecidableEq I] (e : Fin (Fintype.card (I × J)) ≃ I × J)
    (u : I → J → ℂ) (C : Matrix (Fin (Fintype.card (I × J))) (Fin (Fintype.card (I × J))) ℂ)
    (i j : I) : ((mix e u)ᴴ * C * mix e u) i j =
      ∑ a, ∑ b, conj (u i a) * C (e.symm (i,a)) (e.symm (j,b)) * u j b := by
  classical
  have left (k) : ((mix e u)ᴴ * C) i k =
      ∑ a, conj (u i a) * C (e.symm (i,a)) k := by
    rw [Matrix.mul_apply,← e.symm.sum_comp,Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single i]
    · simp [mix]
    · intro j hj
      simp [mix,hj]
  rw [Matrix.mul_apply,← e.symm.sum_comp,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single j]
  · rw [Finset.sum_comm]
    simp_rw [left,Finset.sum_mul]
    simp [mix]
  · intro i hi
    simp [mix,hi]

end Ordered.MeridianApprox
end
