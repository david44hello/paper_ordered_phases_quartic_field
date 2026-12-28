-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Model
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
public import Std.Internal.Order.Automation


@[expose] public section
noncomputable section
namespace Ordered.Smoothing

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

/-! Smooth integration over a compact set, uniformly in the observed
function. Absorbing the [0,1]-valued observation into the measure allows
ordinary smooth parametric integration at every order. -/

section Integration

variable {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private def partialD (k : V → V → G) (y a : V) :=
  fderiv ℝ (fun x => k x a) y

private theorem smooth_partialD {k : V → V → G} (hk : ContDiff ℝ ∞ k.uncurry) :
    ContDiff ℝ ∞ (partialD k).uncurry := by
  have h : ContDiffOn ℝ (∞ + 1) k.uncurry (univ ×ˢ univ) := by
    simpa using hk.contDiffOn (s := (univ : Set V) ×ˢ (univ : Set V))
  have hd := h.fderiv_left isOpen_univ
  rw [univ_prod_univ, contDiffOn_univ] at hd
  exact hd

variable [MeasurableSpace V] [BorelSpace V]

private theorem diff_integral {k : V → V → G} (hk : ContDiff ℝ ∞ k.uncurry)
    {K : Set V} (hK : IsCompact K) {ν : Measure V} (hν : ν K ≠ ⊤) :
    fderiv ℝ (fun y => ∫ a in K, k y a ∂ν) =
      fun y => ∫ a in K, partialD k y a ∂ν := by
  funext y
  exact (hasFDerivAt_integral_of_contDiffOn (f := k) (univ_mem : univ ∈ 𝓝 y)
    hK hν (Subset.refl K) (hk.of_le (by simp)).contDiffOn).fderiv

/-- Both operator norms are controlled by a common constant independent of
the dominated measure. This also applies when that measure varies by sample. -/
theorem uniform_smooth_integral {k : V → V → ℝ} (hk : ContDiff ℝ ∞ k.uncurry)
    {K L : Set V} (hK : IsCompact K) (hL : IsCompact L)
    (μ : Measure V) [IsLocallyFiniteMeasure μ] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : Measure V, ν ≤ μ →
      let f := fun y => ∫ a in K, k y a ∂ν
      ContDiff ℝ ∞ f ∧ ∀ y ∈ L, ‖fderiv ℝ f y‖ ≤ M ∧
        ∀ u v : V, ‖fderiv ℝ (fderiv ℝ f) y u v‖ ≤ M * ‖u‖ * ‖v‖ := by
  have h₁ := smooth_partialD hk
  have h₂ := smooth_partialD h₁
  obtain ⟨A, hA⟩ := ((hL.prod hK).image h₁.continuous).isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := ((hL.prod hK).image h₂.continuous).isBounded.exists_norm_le
  let C := max 0 (max A B)
  have hc : 0 ≤ C := le_max_left _ _
  refine ⟨C * μ.real K, mul_nonneg hc measureReal_nonneg, fun ν hν => ?_⟩
  have hfin := hK.measure_lt_top (μ := μ)
  have hv := (hν K).trans_lt hfin
  have hmass : ν.real K ≤ μ.real K := ENNReal.toReal_mono hfin.ne (hν K)
  refine ⟨hk.parametric_integral hK (Subset.refl K) hv.ne, ?_⟩
  rw [diff_integral hk hK hv.ne, diff_integral h₁ hK hv.ne]
  intro y hy
  constructor
  · refine (norm_setIntegral_le_of_norm_le_const (C := C) hv ?_).trans
      (mul_le_mul_of_nonneg_left hmass hc)
    exact fun a ha => (hA _ (mem_image_of_mem _ (show (y, a) ∈ L ×ˢ K from ⟨hy, ha⟩))).trans
      ((le_max_left A B).trans (le_max_right _ _))
  · intro u v
    let T := ∫ a in K, partialD (partialD k) y a ∂ν
    have ht : ‖T‖ ≤ C * μ.real K := by
      refine (norm_setIntegral_le_of_norm_le_const (C := C) hv ?_).trans
        (mul_le_mul_of_nonneg_left hmass hc)
      exact fun a ha => (hB _ (mem_image_of_mem _ (show (y, a) ∈ L ×ˢ K from ⟨hy, ha⟩))).trans
        ((le_max_right A B).trans (le_max_right _ _))
    exact ((T u).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((T.le_opNorm u).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _))

end Integration

variable {V : Type} [MeasurableSpace V]

/-- Represent an observation by a dominated measure without taking any
derivative of the observation. -/
theorem weight_measure (μ : Measure V) {w : V → ℝ}
    (hw : Measurable w) (hb : ∀ a, w a ∈ Icc (0 : ℝ) 1) :
    ∃ ν : Measure V, ν ≤ μ ∧ ∀ (K : Set V), MeasurableSet K →
      ∀ k : V → ℝ, (∫ a in K, k a ∂ν) = ∫ a in K, k a * w a ∂μ := by
  refine ⟨μ.withDensity (fun a => ENNReal.ofReal (w a)), ?_, ?_⟩
  · refine (withDensity_mono (g := 1) (.of_forall fun a => ?_)).trans withDensity_one.le
    exact ENNReal.ofReal_le_one.mpr (hb a).2
  · intro K hK k
    rw [restrict_withDensity hK,
        integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun a => by
      dsimp only
      rw [ENNReal.toReal_ofReal (hb a).1, smul_eq_mul, mul_comm])

end Ordered.Smoothing
end
