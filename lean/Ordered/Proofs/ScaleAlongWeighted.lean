-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAlong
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
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Order.Group.Lattice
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
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! A product estimate for a convergent L¹ weight and a factor with bounded weighted second moment. This permits singular kernels. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts
namespace Along
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f g : ℕ → X → ℝ}

omit [IsFiniteMeasure μ] in
lemma root_norm {v : X → ℝ} (hv : Measurable v) :
    eLpNorm (fun x => √|v x|) 2 μ = eLpNorm v 1 μ ^ ((1:ℝ)/2) := by
  have h := eLpNorm_norm_rpow (μ := μ) (p := 2) v hv.aestronglyMeasurable
    (by norm_num : (0:ℝ)<1/2)
  have he : (2:ℝ≥0∞)*ENNReal.ofReal ((1:ℝ)/2) = 1 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
    rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  simpa only [he,Real.norm_eq_abs,Real.sqrt_eq_rpow] using h

omit [IsFiniteMeasure μ] in
lemma mixed {v w : X → ℝ} (hv : Measurable v) (hw : Measurable w) :
    eLpNorm (fun x => v x*w x) 1 μ ≤
      eLpNorm v 1 μ ^ ((1:ℝ)/2) * eLpNorm (fun x => v x*(w x)^2) 1 μ ^ ((1:ℝ)/2) := by
  rw [← root_norm hv,← root_norm (v := fun x => v x*w x^2) (hv.mul (hw.pow_const 2))]
  refine le_trans ?_ (eLpNorm_smul_le_mul_eLpNorm_of_pos
    (φ := fun x => √|v x|) (f := fun x => √|v x*w x^2|) (μ := μ)
    (p := 2) (q := 2) (r := 1) zero_lt_one)
  refine (eLpNorm_congr_norm_ae ?_ ?_ (ae_of_all _ fun x => ?_)).le
  · exact (hv.mul hw).aestronglyMeasurable
  · exact (hv.abs.sqrt.mul (hv.mul (hw.pow_const 2)).abs.sqrt).aestronglyMeasurable
  change ‖v x * w x‖ = ‖√|v x| * √|v x * w x^2|‖
  rw [Real.norm_eq_abs,abs_mul,Real.norm_of_nonneg (by positivity),abs_mul,
    abs_of_nonneg (sq_nonneg (w x)),Real.sqrt_mul (abs_nonneg _),Real.sqrt_sq_eq_abs,
    ← mul_assoc,Real.mul_self_sqrt (abs_nonneg _)]

theorem weighted_ui (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hu : UnifIntegrable f 1 μ) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hb : ∀ n, eLpNorm (fun x => f n x * g n x^2) 1 μ ≤ K) :
    UnifIntegrable (fun n x => f n x * g n x) 1 μ := by
  have he : 0 < (1:ℝ)/2 := by norm_num
  have ht := (ENNReal.continuous_rpow_const (y := (1:ℝ)/2)).continuousAt.tendsto.comp hu
  have h := ENNReal.Tendsto.mul_const (b := K^((1:ℝ)/2)) ht
    (Or.inr (ENNReal.rpow_lt_top_of_nonneg he.le hK).ne)
  rw [ENNReal.zero_rpow_of_pos he,zero_mul] at h
  refine tendsto_nhds_bot_mono h (Eventually.of_forall fun ε =>
    iSup_le fun n => iSup_le fun s => iSup_le fun hs => ?_)
  refine (mixed (μ := μ.restrict s) (hf n) (hg n)).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (le_iSup_of_le n
    (le_iSup_of_le s (le_iSup_of_le hs le_rfl))) he.le)
    (ENNReal.rpow_le_rpow ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb n)) he.le)

end Along

end Ordered.ScaleEvolution
end
