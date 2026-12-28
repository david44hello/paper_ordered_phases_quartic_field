-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingCompose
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
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! Functions of two self-adjoint operators given by orthonormal expansions. In the Hilbert-Schmidt norm a function which is Lipschitz relative to another one gives a smaller difference. The first operator has finite rank, the second is given by its action on a complete family. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Charts.Spectral

variable {Z : Type*} [MeasurableSpace Z] {σ : Measure Z}

/-- A complete family, in the form of the square identity. -/
structure Frame (σ : Measure Z) (κ : Type*) where
  y : κ → Z → ℝ
  meas : ∀ k, Measurable (y k)
  lp : ∀ k, MemLp (y k) 2 σ
  complete : ∀ f : Z → ℝ, Measurable f → MemLp f 2 σ →
    ∑' k, ENNReal.ofReal ((∫ z, f z * y k z ∂σ)^2) = ∫⁻ z, ‖f z‖ₑ^2 ∂σ

structure System (σ : Measure Z) (ι : Type*) [DecidableEq ι] where
  v : ι → Z → ℝ
  meas : ∀ i, Measurable (v i)
  lp : ∀ i, MemLp (v i) 2 σ
  ortho : ∀ i j, ∫ z, v i z * v j z ∂σ = if i = j then 1 else 0

variable {κ ι : Type*} [Countable κ] [Fintype ι] [DecidableEq ι]
  (E : Frame σ κ) (V : System σ ι)

def spec (g : ι → ℝ) (p : Z × Z) := ∑ i, g i * V.v i p.1 * V.v i p.2

/-- F has the coefficients b k · y k in the second variable, for almost every first variable. -/
def Acts (F : Z × Z → ℝ) (b : κ → ℝ) : Prop :=
  ∀ᵐ x ∂σ, MemLp (fun z => F (x,z)) 2 σ ∧ ∀ k, ∫ z, F (x,z) * E.y k z ∂σ = b k * E.y k x

def overlap (i : ι) (k : κ) := ∫ z, V.v i z * E.y k z ∂σ

omit [Fintype ι] in
theorem ortho_int (i j : ι) : Integrable (fun z => V.v i z * V.v j z) σ :=
  (V.lp i).integrable_mul (V.lp j)

omit [Countable κ] [Fintype ι] in
theorem overlap_int (i : ι) (k : κ) : Integrable (fun z => V.v i z * E.y k z) σ :=
  (V.lp i).integrable_mul (E.lp k)

theorem comb_lp (a : ι → ℝ) : MemLp (fun z => ∑ i, a i * V.v i z) 2 σ :=
  memLp_finsetSum _ fun i _ => (V.lp i).const_mul _

theorem comb_meas (a : ι → ℝ) : Measurable (fun z => ∑ i, a i * V.v i z) :=
  Finset.measurable_fun_sum _ fun i _ => (V.meas i).const_mul _

theorem comb_square (a : ι → ℝ) : ∫ z, (∑ i, a i * V.v i z)^2 ∂σ = ∑ i, a i^2 := by
  have h (z) : (∑ i, a i * V.v i z)^2 = ∑ i, ∑ j, a i * a j * (V.v i z * V.v j z) := by
    rw [sq,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (ortho_int V i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (ortho_int V i j).const_mul _]
  simp only [integral_const_mul,V.ortho,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  ring

omit [Countable κ] in
theorem comb_overlap (a : ι → ℝ) (k : κ) :
    ∫ z, (∑ i, a i * V.v i z) * E.y k z ∂σ = ∑ i, a i * overlap E V i k := by
  simp only [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ fun i _ => (overlap_int E V i k).const_mul _]
  simp only [integral_const_mul,overlap]

/-- The square of one column of the difference. -/
def column (g : ι → ℝ) (b : κ → ℝ) (k : κ) :=
  ∫ x, ((∑ i, g i * overlap E V i k * V.v i x) - b k * E.y k x)^2 ∂σ

omit [Countable κ] in
theorem column_eq (g : ι → ℝ) (b : κ → ℝ) (k : κ) :
    column E V g b k = (∑ i, overlap E V i k^2 * (g i - b k)^2) +
      b k^2 * ((∫ x, E.y k x^2 ∂σ) - ∑ i, overlap E V i k^2) := by
  let S := fun x => ∑ i, g i * overlap E V i k * V.v i x
  have h1 : MemLp S 2 σ := comb_lp V _
  have hy := E.lp k
  have i1 : Integrable (fun x => S x^2) σ := h1.integrable_sq
  have i2 : Integrable (fun x => 2*b k*(S x*E.y k x)) σ := (h1.integrable_mul hy).const_mul (2*b k)
  have i3 : Integrable (fun x => b k^2*E.y k x^2) σ := hy.integrable_sq.const_mul (b k^2)
  have he : column E V g b k = ∫ x, (S x^2 - 2*b k*(S x*E.y k x) + b k^2*E.y k x^2) ∂σ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [S]
    ring
  rw [he]
  refine (integral_add (i1.sub i2) i3).trans ?_
  rw [show (∫ x, ((fun x => S x^2) - fun x => 2*b k*(S x*E.y k x)) x ∂σ) = _ from integral_sub i1 i2,integral_const_mul,integral_const_mul]
  have e1 : ∫ x, S x^2 ∂σ = ∑ i, (g i * overlap E V i k)^2 := comb_square V _
  have e2 : ∫ x, S x * E.y k x ∂σ = ∑ i, g i * overlap E V i k * overlap E V i k :=
    comb_overlap E V _ k
  rw [e1,e2,mul_sub,Finset.mul_sum,Finset.mul_sum]
  have : ∀ i, overlap E V i k^2*(g i-b k)^2 = (g i*overlap E V i k)^2 -
      2*b k*(g i*overlap E V i k*overlap E V i k) + b k^2*overlap E V i k^2 := fun i => by ring
  simp only [this,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

omit [Countable κ] in
theorem bessel (k : κ) : ∑ i, overlap E V i k^2 ≤ ∫ x, E.y k x^2 ∂σ := by
  have h := column_eq E V (fun _ => 1) (fun _ => 1) k
  have h0 : 0 ≤ column E V (fun _ => 1) (fun _ => 1) k := integral_nonneg fun _ => sq_nonneg _
  simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    Finset.sum_const_zero,zero_add,one_pow,one_mul] at h
  linarith

omit [Countable κ] in
theorem column_mono {g g' : ι → ℝ} {b b' : κ → ℝ} {L : ℝ} (k : κ)
    (h : ∀ i, |g i - b k| ≤ L*|g' i - b' k|) (h0 : |b k| ≤ L*|b' k|) :
    column E V g b k ≤ L^2 * column E V g' b' k := by
  rw [column_eq,column_eq,mul_add,Finset.mul_sum]
  have hs {a c : ℝ} (hh : |a| ≤ L*|c|) : a^2 ≤ L^2*c^2 := by
    rw [← sq_abs a,← sq_abs c,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
  · nlinarith [mul_le_mul_of_nonneg_left (hs (h i)) (sq_nonneg (overlap E V i k))]
  · nlinarith [mul_le_mul_of_nonneg_right (hs h0) (sub_nonneg.mpr (bessel E V k))]

theorem spec_meas (g : ι → ℝ) : Measurable (spec V g) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (((V.meas i).comp measurable_fst).const_mul _).mul ((V.meas i).comp measurable_snd)

variable [SFinite σ]

/-- The Hilbert-Schmidt norm, column by column. -/
theorem norm_eq {F : Z × Z → ℝ} (hF : Measurable F) {b : κ → ℝ} (h : Acts E F b) (g : ι → ℝ) :
    ∫⁻ p, ‖spec V g p - F p‖ₑ^2 ∂σ.prod σ = ∑' k, ENNReal.ofReal (column E V g b k) := by
  have hm : Measurable (fun p => ‖spec V g p - F p‖ₑ^2) :=
    ((spec_meas V g).sub hF).eNorm.pow_const 2
  rw [lintegral_prod _ hm.aemeasurable]
  have h1 : ∀ᵐ x ∂σ, ∫⁻ z, ‖spec V g (x,z) - F (x,z)‖ₑ^2 ∂σ =
      ∑' k, ENNReal.ofReal (((∑ i, g i * overlap E V i k * V.v i x) - b k * E.y k x)^2) := by
    filter_upwards [h] with x hx
    have hl : MemLp (fun z => spec V g (x,z)) 2 σ := comb_lp V fun i => g i * V.v i x
    rw [← E.complete (fun z => spec V g (x,z) - F (x,z))
      (((spec_meas V g).comp measurable_prodMk_left).sub (hF.comp measurable_prodMk_left))
      (hl.sub hx.1)]
    refine tsum_congr fun k => ?_
    congr 2
    simp only [sub_mul]
    refine (integral_sub (hl.integrable_mul (E.lp k)) (hx.1.integrable_mul (E.lp k))).trans ?_
    change (∫ z, spec V g (x,z) * E.y k z ∂σ) - (∫ z, F (x,z) * E.y k z ∂σ) = _
    rw [hx.2 k]
    congr 1
    refine (comb_overlap E V (fun i => g i * V.v i x) k).trans ?_
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [lintegral_congr_ae h1,lintegral_tsum fun k => ?_]
  · refine tsum_congr fun k => ?_
    refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => sq_nonneg _)).symm
    exact ((comb_lp V fun i => g i * overlap E V i k).sub ((E.lp k).const_mul (b k))).integrable_sq
  · exact (((comb_meas V fun i => g i * overlap E V i k).sub
      ((E.meas k).const_mul (b k))).pow_const 2).ennreal_ofReal.aemeasurable

/-- The Lipschitz comparison. -/
theorem compare {F G : Z × Z → ℝ} (hF : Measurable F) (hG : Measurable G) {b b' : κ → ℝ}
    (h : Acts E F b) (h' : Acts E G b') {g g' : ι → ℝ} {L : ℝ}
    (hl : ∀ i k, |g i - b k| ≤ L*|g' i - b' k|) (h0 : ∀ k, |b k| ≤ L*|b' k|) :
    ∫⁻ p, ‖spec V g p - F p‖ₑ^2 ∂σ.prod σ ≤
      ENNReal.ofReal (L^2) * ∫⁻ p, ‖spec V g' p - G p‖ₑ^2 ∂σ.prod σ := by
  rw [norm_eq E V hF h,norm_eq E V hG h',← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg L)]
  exact ENNReal.ofReal_le_ofReal (column_mono E V k (fun i => hl i k) (h0 k))

omit [SFinite σ] in
theorem spec_sub (g h : ι → ℝ) : spec V g - spec V h = spec V (g-h) := by
  funext p
  simp only [spec,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem spec_norm (g : ι → ℝ) :
    ∫⁻ p, ‖spec V g p‖ₑ^2 ∂σ.prod σ = ENNReal.ofReal (∑ i, g i^2) := by
  rw [lintegral_prod _ ((spec_meas V g).eNorm.pow_const 2).aemeasurable]
  have he (r : ℝ) : ‖r‖ₑ^2 = ENNReal.ofReal (r^2) := by
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  have h1 (x : Z) : ∫⁻ z, ‖spec V g (x,z)‖ₑ^2 ∂σ = ENNReal.ofReal (∑ i, (g i * V.v i x)^2) := by
    simp only [he]
    rw [← comb_square V fun i => g i * V.v i x]
    exact (ofReal_integral_eq_lintegral_ofReal (comb_lp V fun i => g i * V.v i x).integrable_sq
      (ae_of_all _ fun x => sq_nonneg _)).symm
  simp only [h1]
  have hi (i) : Integrable (fun x => (g i * V.v i x)^2) σ := ((V.lp i).const_mul _).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => hi i)
    (ae_of_all _ fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)]
  congr 1
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_pow]
  rw [integral_const_mul]
  have := V.ortho i i
  simp only [ite_true] at this
  simp only [sq (V.v i _),this,mul_one]

/-- The diagonal of a square. -/
theorem spec_square (g : ι → ℝ) (x : Z) :
    ∫ z, spec V g (x,z) * spec V g (x,z) ∂σ = spec V (fun i => g i^2) (x,x) := by
  simp only [← sq]
  refine (comb_square V fun i => g i * V.v i x).trans ?_
  exact Finset.sum_congr rfl fun i _ => by ring

end Ordered.Charts.Spectral
end
