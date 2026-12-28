-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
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
public import Mathlib.Probability.Martingale.Basic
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

/-! A quadratic maximal estimate on arbitrary finite sets of times.
Use the increment of the running maximum as a predictable weight at
its observation time and pull the terminal value back to that time. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair


namespace Maximal

variable {Ω T : Type} [m : MeasurableSpace Ω] [LinearOrder T] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration T m} {X : T → Ω → ℝ} {b : T}

def peak (X : T → Ω → ℝ) (F : Finset T) (ω : Ω) := F.fold max 0 (fun t => X t ω)

omit m in
lemma peak_insert (X : T → Ω → ℝ) (F : Finset T) (t : T) :
    peak X (insert t F) = (X t) ⊔ peak X F := by
  funext ω
  simp [peak,Finset.fold_insert_idem]

omit m [LinearOrder T] in
lemma peak_empty (X : T → Ω → ℝ) : peak X ∅ = 0 := by funext ω; simp [peak]

omit m in
lemma peak_nonneg (F : Finset T) (ω : Ω) : 0 ≤ peak X F ω := by
  induction F using Finset.induction_on with
  | empty => rw [peak_empty]; exact le_rfl
  | insert t F _ ih => rw [peak_insert]; exact ih.trans (le_sup_right (a := X t ω))

omit m in
lemma peak_mem {F : Finset T} {i : T} (hi : i ∈ F) (ω : Ω) : X i ω ≤ peak X F ω := by
  rw [← Finset.insert_erase hi,peak_insert]
  exact le_sup_left (b := peak X (F.erase i) ω)

omit m in
lemma peak_le {F : Finset T} {ω : Ω} {c : ℝ} (hc : 0 ≤ c) (h : ∀ t ∈ F, X t ω ≤ c) :
    peak X F ω ≤ c := by
  induction F using Finset.induction_on with
  | empty => rw [peak_empty]; exact hc
  | insert t F _ ih =>
    rw [peak_insert]
    exact sup_le (h t (Finset.mem_insert_self _ _))
      (ih (fun u hu => h u (Finset.mem_insert_of_mem hu)))

omit [IsProbabilityMeasure μ] in
lemma peak_lp (hl : ∀ t, MemLp (X t) 2 μ) (F : Finset T) : MemLp (peak X F) 2 μ := by
  induction F using Finset.induction_on with
  | empty => rw [peak_empty]; exact MemLp.zero
  | insert t F _ ih => rw [peak_insert]; exact (hl t).sup ih

omit [IsProbabilityMeasure μ] in
lemma peak_adapt (hx : Submartingale X ℱ μ) {F : Finset T} (h : ∀ i ∈ F, i ≤ b) :
    StronglyMeasurable[ℱ b] (peak X F) := by
  induction F using Finset.induction_on with
  | empty => rw [peak_empty]; exact stronglyMeasurable_const
  | insert t F _ ih =>
    rw [peak_insert]
    let _ : MeasurableSpace Ω := ℱ b
    exact ((hx.stronglyAdapted t).mono (ℱ.mono (h t (Finset.mem_insert_self _ _)))).sup
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma weighted (hx : Submartingale X ℱ μ) (hl : ∀ t, MemLp (X t) 2 μ)
    {t : T} (ht : t ≤ b) {W : Ω → ℝ} (hw : StronglyMeasurable[ℱ t] W)
    (hi : MemLp W 2 μ) (hp : ∀ ω, 0 ≤ W ω) :
    (∫ ω, W ω * X t ω ∂μ) ≤ ∫ ω, W ω * X b ω ∂μ := by
  have hf : Integrable (W * X b) μ := hi.integrable_mul (hl b)
  have he := condExp_mul_of_stronglyMeasurable_left hw hf (hx.integrable b)
  refine le_trans ?_ (integral_condExp (ℱ.le t) (f := W * X b)).le
  refine integral_mono_ae (hi.integrable_mul (hl t)) integrable_condExp ?_
  filter_upwards [he,hx.condExp_ae_ge ht] with ω hω hv
  rw [hω]
  exact mul_le_mul_of_nonneg_left hv (hp ω)

lemma finite_max (hx : Submartingale X ℱ μ) (hl : ∀ t, MemLp (X t) 2 μ)
    (F : Finset T) (h : ∀ i ∈ F, i ≤ b) :
    (∫ ω, peak X F ω ^ 2 ∂μ) ≤ 4 * ∫ ω, X b ω ^ 2 ∂μ := by
  have aux (S : Finset T) (hs : ∀ i ∈ S, i ≤ b) :
      (∫ ω, peak X S ω ^ 2 ∂μ) ≤ 2 * ∫ ω, peak X S ω * X b ω ∂μ := by
    induction S using Finset.induction_on_max with
    | empty => simp [peak_empty]
    | insert t S hu ih =>
      let W := peak X (insert t S) - peak X S
      have hW : StronglyMeasurable[ℱ t] W :=
        (peak_adapt hx (by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | h'
          · exact le_rfl
          · exact (hu i h').le)).sub (peak_adapt hx (fun i hi => (hu i hi).le))
      have hp (ω) : 0 ≤ W ω := by
        simp only [W,Pi.sub_apply,peak_insert,Pi.sup_apply]
        exact sub_nonneg.mpr le_sup_right
      have h₀ := peak_lp hl S
      have h₁ := peak_lp hl (insert t S)
      have hw : MemLp W 2 μ := h₁.sub h₀
      have hwt := weighted hx hl (hs t (Finset.mem_insert_self _ _)) hW hw hp
      have he : (∫ ω, W ω * X b ω ∂μ) =
          (∫ ω, peak X (insert t S) ω * X b ω ∂μ) - ∫ ω, peak X S ω * X b ω ∂μ := by
        simp only [W,Pi.sub_apply,sub_mul]
        exact integral_sub (h₁.integrable_mul (hl b)) (h₀.integrable_mul (hl b))
      have hle : (∫ ω, peak X (insert t S) ω ^ 2 ∂μ) ≤
          (∫ ω, peak X S ω ^ 2 ∂μ) + 2 * ∫ ω, W ω * X t ω ∂μ := by
        have hit : Integrable (fun ω => W ω * X t ω) μ := hw.integrable_mul (hl t)
        rw [← integral_const_mul,← integral_add h₀.integrable_sq (hit.const_mul _)]
        refine integral_mono h₁.integrable_sq
          (h₀.integrable_sq.add ((hw.integrable_mul (hl t)).const_mul _)) fun ω => ?_
        simp only [W,Pi.sub_apply,peak_insert,Pi.sup_apply]
        rcases le_total (X t ω) (peak X S ω) with h'|h'
        · rw [sup_eq_right.mpr h']; simp
        · rw [sup_eq_left.mpr h']; nlinarith [sq_nonneg (X t ω - peak X S ω)]
      have ih' := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      linarith only [hwt,he,hle,ih']
  have hM := peak_lp hl F
  have he : 4 * (∫ ω, peak X F ω * X b ω ∂μ) ≤
      (∫ ω, peak X F ω ^ 2 ∂μ) + 4 * ∫ ω, X b ω ^ 2 ∂μ := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add hM.integrable_sq
      ((hl b).integrable_sq.const_mul _)]
    refine integral_mono ((hM.integrable_mul (hl b)).const_mul _)
      (hM.integrable_sq.add ((hl b).integrable_sq.const_mul _)) fun ω => ?_
    nlinarith [sq_nonneg (peak X F ω - 2 * X b ω)]
  linarith only [he,aux F h]

end Maximal
end Ordered.TruePair
end
