-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Floor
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
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

/-! Lattice sums as integrals over half open cubes, and one integrable majorant for the fourth row and the triangle row. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat

abbrev X := Fin 3 → ℝ
abbrev Z := Fin 3 → ℤ

def cell (ε : ℝ) (x : X) : Z := fun d => ⌊x d/ε⌋

theorem cell_measurable (ε : ℝ) : Measurable (cell ε) := by
  refine Measurable.of_eval fun d => ?_
  have h : Measurable fun x : X => x d/ε := by fun_prop
  exact Int.measurable_floor.comp h

theorem cell_volume {ε : ℝ} (he : 0 < ε) (z : Z) : (volume : Measure X).real (cell ε ⁻¹' {z}) = ε^3 := by
  have h : cell ε ⁻¹' {z} = Set.pi univ fun d => Ico ((z d:ℝ)*ε) (((z d:ℝ)+1)*ε) := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,funext_iff,cell,Int.floor_eq_iff,Set.mem_pi,mem_univ,
      true_implies,mem_Ico,le_div_iff₀ he,div_lt_iff₀ he]
  rw [h,measureReal_def,Real.volume_pi_Ico]
  have h1 (d : Fin 3) : ((z d:ℝ)+1)*ε - (z d:ℝ)*ε = ε := by ring
  simp [h1,he.le]

theorem cell_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] {μ : Measure α} {c : α → β} (hc : Measurable c) {v : ℝ}
    (hv : ∀ b, μ.real (c ⁻¹' {b}) = v) {F : β → ℝ} (hF : Integrable (fun a => F (c a)) μ) :
    v * ∑' b, F b = ∫ a, F (c a) ∂μ := by
  have hm : AEStronglyMeasurable F (μ.map c) := (Measurable.of_discrete).aestronglyMeasurable
  have h : Integrable F (μ.map c) := (integrable_map_measure hm hc.aemeasurable).mpr hF
  rw [← integral_map hc.aemeasurable hm,integral_countable h,← tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [map_measureReal_apply hc (measurableSet_singleton b),hv,smul_eq_mul]

theorem pair_volume {ε : ℝ} (he : 0 < ε) (z : Z × Z) : ((volume : Measure X).prod volume).real
    ((fun p : X × X => (cell ε p.1,cell ε p.2)) ⁻¹' {z}) = ε^6 := by
  have h : (fun p : X × X => (cell ε p.1,cell ε p.2)) ⁻¹' {z} =
      (cell ε ⁻¹' {z.1}) ×ˢ (cell ε ⁻¹' {z.2}) := by
    ext p
    simp [Prod.ext_iff]
  rw [h,measureReal_prod_prod,cell_volume he,cell_volume he]
  ring

/-! The majorant. -/

def major (r : ℝ) : ℝ := if r ≤ 1 then r^(-(8/3:ℝ)) else r^(-(4:ℝ))

theorem major_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ major r := by
  unfold major; split_ifs <;> exact rpow_nonneg hr _

theorem major_measurable : Measurable major :=
  Measurable.ite measurableSet_Iic (measurable_id.pow_const _) (measurable_id.pow_const _)

theorem major_integrable : Integrable (fun x : X => major ‖x‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure X) (f := major)]
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,smul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1:ℝ) < -(2/3))).1
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioc
    simp only [major,ite_eq_left hy.2]
    rw [show (y:ℝ)^(3-1) = y^(2:ℝ) from (rpow_two y).symm,← rpow_add hy.1]
    norm_num
  · have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (zero_lt_one)
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy' : (1:ℝ) < y := hy
    simp only [major,ite_eq_right (not_le.mpr hy')]
    rw [show (y:ℝ)^(3-1) = y^(2:ℝ) from (rpow_two y).symm,← rpow_add (by linarith)]
    norm_num

def pairMajor (p : X × X) : ℝ := major ‖p.1‖ * major ‖p.2 - p.1‖ + major ‖p.1‖ * major ‖p.2‖ +
  major ‖p.2 - p.1‖ * major ‖p.2‖

theorem pair_integrable : Integrable pairMajor ((volume : Measure X).prod volume) := by
  have h := major_integrable
  have h1 : Integrable (fun p : X × X => major ‖p.1‖ * major ‖p.2‖) (volume.prod volume) :=
    h.mul_prod h
  have h2 : Integrable (fun p : X × X => major ‖p.2‖ * major ‖p.1 - p.2‖) (volume.prod volume) := by
    simpa using h.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h
  have h3 : Integrable (fun p : X × X => major ‖p.1‖ * major ‖p.2 - p.1‖) (volume.prod volume) :=
    h2.swap
  have h4 : Integrable (fun p : X × X => major ‖p.2 - p.1‖ * major ‖p.2‖) (volume.prod volume) :=
    h2.congr (ae_of_all _ fun p => by simp only; rw [norm_sub_rev,mul_comm])
  exact (h3.add h1).add h4

/-- One factor of singularity ρ⁻¹ and two of singularity ρ⁻². -/
theorem triple {x y z c a b d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (h1 : x^4 ≤ c^4*a^2) (h2 : y^4 ≤ c^4*b^3)
    (h3 : z^4 ≤ c^4*d^3) : x*y*z ≤ c^3*(a*b+a*d+b*d) := by
  let S := a*b+a*d+b*d
  have hab := mul_nonneg ha hb
  have had := mul_nonneg ha hd
  have hbd := mul_nonneg hb hd
  have hS : 0 ≤ S := by unfold S; positivity
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
  calc
    (x*y*z)^4 = x^4*y^4*z^4 := by ring
    _ ≤ (c^4*a^2)*(c^4*b^3)*(c^4*d^3) := by gcongr
    _ = c^12*((a*b)*(a*d)*(b*d)*(b*d)) := by ring
    _ ≤ c^12*(S*S*S*S) := by
      have e1 : a*b ≤ S := by unfold S; linarith
      have e2 : a*d ≤ S := by unfold S; linarith
      have e3 : b*d ≤ S := by unfold S; linarith
      gcongr
    _ = _ := by unfold S; ring

/-- The two bounds of a kernel of singularity ρ⁻². -/
theorem heavy {x c r : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (h1 : r ≤ 1 → x ≤ c*(r^2)⁻¹)
    (h2 : 1 < r → x ≤ c*(r^4)⁻¹) : x^4 ≤ c^4*major r^3 := by
  unfold major
  split_ifs with h
  · have e : (r^(-(8/3:ℝ)))^3 = (r^8)⁻¹ := by
      rw [← rpow_natCast,← rpow_mul hr.le,← rpow_natCast,← rpow_neg hr.le]
      norm_num
    rw [e]
    calc
      _ ≤ (c*(r^2)⁻¹)^4 := by gcongr; exact h1 h
      _ = _ := by field_simp
  · have h' : 1 < r := not_le.mp h
    have e : (r^(-(4:ℝ)))^3 = (r^12)⁻¹ := by
      rw [← rpow_natCast,← rpow_mul hr.le,← rpow_natCast,← rpow_neg hr.le]
      norm_num
    rw [e]
    calc
      _ ≤ (c*(r^4)⁻¹)^4 := by gcongr; exact h2 h'
      _ = c^4*(r^16)⁻¹ := by field_simp
      _ ≤ _ := by
        gcongr
        · exact h'.le
        · norm_num

theorem light {x c r : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (h1 : r ≤ 1 → x ≤ c*r⁻¹)
    (h2 : 1 < r → x ≤ c*(r^4)⁻¹) : x^4 ≤ c^4*major r^2 := by
  unfold major
  split_ifs with h
  · have e : (r^(-(8/3:ℝ)))^2 = r^(-(16/3:ℝ)) := by
      rw [← rpow_natCast,← rpow_mul hr.le]
      norm_num
    have e2 : (r^4)⁻¹ = r^(-(4:ℝ)) := by
      rw [← rpow_natCast,← rpow_neg hr.le]
      norm_num
    rw [e]
    calc
      _ ≤ (c*r⁻¹)^4 := by gcongr; exact h1 h
      _ = c^4*r^(-(4:ℝ)) := by rw [← e2]; field_simp
      _ ≤ _ := by
        gcongr ?_ * ?_
        exact rpow_le_rpow_of_exponent_ge hr h (by norm_num)
  · have h' : 1 < r := not_le.mp h
    have e : (r^(-(4:ℝ)))^2 = (r^8)⁻¹ := by
      rw [← rpow_natCast,← rpow_mul hr.le,← rpow_natCast,← rpow_neg hr.le]
      norm_num
    rw [e]
    calc
      _ ≤ (c*(r^4)⁻¹)^4 := by gcongr; exact h2 h'
      _ = c^4*(r^16)⁻¹ := by field_simp
      _ ≤ _ := by
        gcongr
        · exact h'.le
        · norm_num

end Ordered.Profile.Built.Flat
end
