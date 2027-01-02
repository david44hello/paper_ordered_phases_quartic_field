-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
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
public import Std.Internal.Order.Automation

/-! Spherical coordinates in space from two planar polar maps. First use polar
coordinates in the last two variables, then in the half-plane of the first
variable and the distance to the axis. The two Jacobians give ρ² sin φ. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Ordered.Charts.Spherical

theorem turn (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ θ in Ioo (-π) π, g (θ+π) = ∫⁻ θ in Ioo 0 (2*π), g θ := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) π).setLIntegral_comp_preimage
    (measurableSet_Ioo (a := (0:ℝ)) (b := 2*π)) hg
  have hs : (fun θ : ℝ => θ+π) ⁻¹' Ioo 0 (2*π) = Ioo (-π) π := by
    ext θ
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rwa [hs] at h

theorem plane (h : ℝ × ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ q, h q = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r *
      ∫⁻ θ in Ioo 0 (2*π), h (r*cos θ,r*sin θ) := by
  have hm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * h (-(polarCoord.symm q)) :=
    measurable_fst.ennreal_ofReal.mul (hh.comp continuous_polarCoord_symm.neg.measurable)
  have hn : ∫⁻ q : ℝ × ℝ, h q = ∫⁻ q : ℝ × ℝ, h (-q) :=
    (lintegral_neg_eq_self (μ := volume) h).symm
  rw [hn,← lintegral_comp_polarCoord_symm fun q => h (-q)]
  change ∫⁻ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
    ENNReal.ofReal q.1 * h (-(polarCoord.symm q)) ∂(volume.prod volume) = _
  rw [setLIntegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun r => ?_
  have hg : Measurable fun θ : ℝ => h (r*cos θ,r*sin θ) := hh.comp (by fun_prop)
  have hg' : Measurable fun θ : ℝ => h (r*cos (θ+π),r*sin (θ+π)) := hh.comp (by fun_prop)
  rw [← turn _ hg,← lintegral_const_mul _ hg']
  refine lintegral_congr fun θ => ?_
  simp only [polarCoord_symm_apply,cos_add_pi,sin_add_pi,Prod.neg_mk,mul_neg]

theorem half (h : ℝ × ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ x, ∫⁻ r in Ioi (0:ℝ), h (x,r) = ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal ρ *
      ∫⁻ φ in Ioo 0 π, h (ρ*cos φ,ρ*sin φ) := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Ioi 0
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hi : Measurable (S.indicator h) := hh.indicator hS
  have hm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * S.indicator h (polarCoord.symm q) :=
    measurable_fst.ennreal_ofReal.mul (hi.comp continuous_polarCoord_symm.measurable)
  have h1 : ∫⁻ x, ∫⁻ r in Ioi (0:ℝ), h (x,r) = ∫⁻ q, S.indicator h q := by
    rw [lintegral_indicator hS,Measure.volume_eq_prod,setLIntegral_prod _ hh.aemeasurable,
      Measure.restrict_univ]
  rw [h1,← lintegral_comp_polarCoord_symm]
  change ∫⁻ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
    ENNReal.ofReal q.1 * S.indicator h (polarCoord.symm q) ∂(volume.prod volume) = _
  rw [setLIntegral_prod _ hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ : 0 < ρ := hρ
  have he : EqOn (fun φ => ENNReal.ofReal ρ * S.indicator h (polarCoord.symm (ρ,φ)))
      ((Ioo 0 π).indicator fun φ => ENNReal.ofReal ρ * h (ρ*cos φ,ρ*sin φ)) (Ioo (-π) π) := by
    intro φ hφ
    by_cases h0 : 0 < φ
    · have hs : (ρ*cos φ,ρ*sin φ) ∈ S :=
        ⟨mem_univ _,mul_pos hρ (sin_pos_of_pos_of_lt_pi h0 hφ.2)⟩
      simp only [polarCoord_symm_apply]
      rw [indicator_of_mem hs,indicator_of_mem (show φ ∈ Ioo 0 π from ⟨h0,hφ.2⟩)]
    · have hs : (ρ*cos φ,ρ*sin φ) ∉ S := fun hq => not_lt_of_ge
        (mul_nonpos_of_nonneg_of_nonpos hρ.le
          (sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h0) hφ.1.le)) hq.2
      simp only [polarCoord_symm_apply]
      rw [indicator_of_notMem hs,indicator_of_notMem (fun hq : φ ∈ Ioo 0 π => h0 hq.1),mul_zero]
  have hg : Measurable fun φ : ℝ => h (ρ*cos φ,ρ*sin φ) := hh.comp (by fun_prop)
  dsimp only
  rw [setLIntegral_congr_fun measurableSet_Ioo he,setLIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo_left (by linarith [pi_pos])),
    lintegral_const_mul _ hg]

theorem space (h : ℝ × ℝ × ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ q, h q = ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal (ρ^2) *
      ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ) *
        ∫⁻ θ in Ioo 0 (2*π), h (ρ*cos φ,ρ*sin φ*cos θ,ρ*sin φ*sin θ) := by
  let H (q : ℝ × ℝ) := ENNReal.ofReal q.2 * ∫⁻ θ in Ioo 0 (2*π), h (q.1,q.2*cos θ,q.2*sin θ)
  have hJ : Measurable fun q : ℝ × ℝ => ∫⁻ θ in Ioo 0 (2*π), h (q.1,q.2*cos θ,q.2*sin θ) :=
    Measurable.lintegral_prod_right'
      (f := fun z : (ℝ × ℝ) × ℝ => h (z.1.1,z.1.2*cos z.2,z.1.2*sin z.2)) (hh.comp (by fun_prop))
  have hH : Measurable H := measurable_snd.ennreal_ofReal.mul hJ
  rw [Measure.volume_eq_prod,lintegral_prod _ hh.aemeasurable]
  have h1 (x : ℝ) : ∫⁻ y, h (x,y) = ∫⁻ r in Ioi (0:ℝ), H (x,r) :=
    plane (fun y => h (x,y)) (hh.comp measurable_prodMk_left)
  simp_rw [h1]
  rw [half H hH]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ : 0 ≤ ρ := le_of_lt hρ
  rw [sq,ENNReal.ofReal_mul hρ,mul_assoc]
  congr 1
  have hK : Measurable fun φ : ℝ => ENNReal.ofReal (sin φ) *
      ∫⁻ θ in Ioo 0 (2*π), h (ρ*cos φ,ρ*sin φ*cos θ,ρ*sin φ*sin θ) :=
    measurable_sin.ennreal_ofReal.mul
      (hJ.comp (f := fun φ : ℝ => (ρ*cos φ,ρ*sin φ)) (by fun_prop))
  rw [← lintegral_const_mul _ hK]
  refine lintegral_congr fun φ => ?_
  unfold H
  rw [ENNReal.ofReal_mul hρ,mul_assoc]

end Ordered.Charts.Spherical
end
