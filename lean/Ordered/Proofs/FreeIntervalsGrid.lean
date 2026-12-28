-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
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
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! §22. Equal-cell midpoint sums of a continuous Banach-valued profile. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals

/-- Cell boundaries and samples use zero-based indexing. -/
def edge (a d : ℝ) (i : ℕ) := a + (i : ℝ) * d
def mid (a d : ℝ) (i : ℕ) := a + ((i : ℝ) + 1/2) * d
def width (a b : ℝ) (m : ℕ) := (b-a) / ((m+1 : ℕ) : ℝ)

variable {a b : ℝ}

theorem width_pos (h : a < b) (m : ℕ) : 0 < width a b m :=
  div_pos (sub_pos.mpr h) (by positivity)

@[simp] theorem edge_zero (a d : ℝ) : edge a d 0 = a := by simp [edge]
@[simp] theorem edge_end (a b : ℝ) (m : ℕ) : edge a (width a b m) (m+1) = b := by
  unfold edge width
  field_simp
  ring

theorem edge_step (a d : ℝ) (i : ℕ) : edge a d (i+1) = edge a d i + d := by
  simp only [edge,Nat.cast_add,Nat.cast_one]
  ring

theorem edge_le_mid (a : ℝ) {d : ℝ} (hd : 0 < d) (i : ℕ) :
    edge a d i < mid a d i := by unfold edge mid; linarith

theorem mid_le_edge (a : ℝ) {d : ℝ} (hd : 0 < d) (i : ℕ) :
    mid a d i < edge a d (i+1) := by rw [edge_step]; unfold edge mid; linarith

theorem cell_subset (h : a < b) {m i : ℕ} (hi : i < m+1) :
    Icc (edge a (width a b m) i) (edge a (width a b m) (i+1)) ⊆ Icc a b := by
  have hw := width_pos h m
  apply Icc_subset_Icc
  · exact le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ edge a (width a b m) (m+1) := by
        unfold edge
        gcongr
        omega
      _ = b := edge_end _ _ _

theorem mid_mem (h : a < b) {m i : ℕ} (hi : i < m+1) :
    mid a (width a b m) i ∈ Icc a b :=
  cell_subset h hi ⟨(edge_le_mid a (width_pos h m) _).le,(mid_le_edge a (width_pos h m) _).le⟩

section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

def sum (f : ℝ → B) (a b : ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.range (m+1), width a b m • f (mid a (width a b m) i)

theorem tendsto_sum {f : ℝ → B} (hf : Continuous f) (h : a < b) :
    Tendsto (sum f a b) atTop (𝓝 (∫ t in a..b, f t)) := by
  have hw : Tendsto (width a b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let C := ε / 2 / (b-a)
  have hc : 0 < C := div_pos (half_pos hε) (sub_pos.mpr h)
  obtain ⟨δ,hδ,hc'⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn (s := Icc a b))) C hc
  filter_upwards [hw.eventually (gt_mem_nhds hδ)] with m hm
  let d := width a b m
  have hd : 0 < d := width_pos h _
  have hi := intervalIntegral.sum_integral_adjacent_intervals
    (a := edge a d) (n := m+1) (μ := volume)
    (fun i _ => hf.intervalIntegrable (edge a d i) (edge a d (i+1)))
  rw [edge_zero, show edge a d (m+1) = b from edge_end a b m] at hi
  rw [dist_eq_norm,← hi,sum,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  apply lt_of_le_of_lt (b := ∑ _i ∈ Finset.range (m+1), C*d)
  · apply Finset.sum_le_sum
    intro i hi
    have hsub := cell_subset h (Finset.mem_range.mp hi)
    have hx := mid_mem h (Finset.mem_range.mp hi)
    have hs : edge a d (i+1) - edge a d i = d := by rw [edge_step]; ring
    have hu := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := edge a d i) (b := edge a d (i+1))
      (f := fun t => f (mid a d i) - f t) (C := C) (by
        intro t ht
        have he := edge_le_mid a hd i
        have he' := mid_le_edge a hd i
        rw [uIoc_of_le (he.trans he').le] at ht
        rw [← dist_eq_norm]
        apply (hc' _ hx _ (hsub ⟨ht.1.le, ht.2⟩) ?_).le
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith [ht.1,ht.2,show d < δ from hm])
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable _ _),intervalIntegral.integral_const,hs,abs_of_pos hd] at hu
    exact hu
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    calc
      _ = ε / 2 := by
        unfold C d width
        field_simp
      _ < ε := half_lt_self hε

end

end Ordered.MeridianApprox.FreeIntervals
end
