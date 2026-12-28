-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinLebowitz
public import Ordered.Proofs.PhysicalSpinGas
public import Ordered.Proofs.TruePairMean

/-! The uniform mass line for the physical gas. A derivative with
respect to the decrement inserts +wᵢ Xᵢ²/2, with no field derivative. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.TruePair

variable {I : Type} [Fintype I] (w k r : I → ℝ) (L : I → I → ℝ)

def dmean (h a : ℝ) (i : I) :=
  Tilt.rate (bond w L) (quad w r L) (quart w k) (Field.field w h) w i a

def dsecond (h a : ℝ) (i : I) :=
  let J := bond w L
  let R := Interpolate.coeff (quad w r L) w a
  let l := quart w k
  let H := Field.field w h
  ∑ j, (w j / 2) * (Lebowitz.raw J R l H j i -
    second w k r L h a j * second w k r L h a i)

variable {w k r L} {a h : ℝ}

omit [Fintype I] in
lemma field_pos (hw : ∀ i, 0 < w i) (hh : 0 ≤ h) (i : I) :
    0 ≤ Field.field w h i := mul_nonneg (hw i).le hh

lemma coeff_zero (w r : I → ℝ) (L : I → I → ℝ) :
    Interpolate.coeff (quad w r L) w 0 = quad w r L := by
  funext k
  simp [Interpolate.coeff]

theorem eom (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (r : I → ℝ) (h : ℝ) (i : I) :
    matAct L (mean w k r L h 0) i + r i * mean w k r L h 0 i +
      4*k i * third w k r L h i = h := by
  unfold mean
  rw [coeff_zero]
  let X := Field.m (bond w L) (quad w r L) (quart w k) (Field.field w h)
  have he := TruePair.Motion.motion (bond w L) (quad w r L) (quart w k) (Field.field w h)
    (bond_symm hL) (quart_pos hw hk) i
  change w i * h = ((∑ j, bond w L i j) + w i * r i) * X i +
    4 * (w i * k i) * third w k r L h i - ∑ j, bond w L i j * X j at he
  change matAct L X i + r i * X i + 4*k i * third w k r L h i = h
  apply mul_left_cancel₀ (hw i).ne'
  linarith only [laplacian_row hw hL X i,he]

theorem derivative_mean (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) (i : I) (a : ℝ) :
    HasDerivAt (fun t => mean w k r L h t i) (dmean w k r L h a i) a :=
  Tilt.mean_deriv _ _ _ _ _ (quart_pos hw hk) i a

theorem mean_ghs (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (hh : 0 ≤ h) (i : I) :
    dmean w k r L h a i ≤ ∑ j, w j * connected w k r L h a i j * mean w k r L h a j := by
  refine Finset.sum_le_sum fun j _ => ?_
  let R := Interpolate.coeff (quad w r L) w a
  have he := Tilt.skew (bond w L) R (quart w k) (Field.field w h)
    (bond_nonneg hw hL) (quart_pos hw hk) (field_pos hw hh) i j
  refine (mul_le_mul_of_nonneg_left he (div_nonneg (hw j).le (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  change w j / 2 * (2 * connected w k r L h a i j * mean w k r L h a j) = _
  ring

theorem symm (i j : I) : connected w k r L h a i j = connected w k r L h a j i := by
  unfold connected Field.c
  rw [mul_comm (Field.m _ _ _ _ i)]
  exact congrArg (· - _) (integral_congr_ae (ae_of_all _ fun x => mul_comm (x i) (x j)))

theorem derivative_second (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) (i : I) (a : ℝ) :
    HasDerivAt (fun t => second w k r L h t i) (dsecond w k r L h a i) a := by
  let J := bond w L
  let q := quad w r L
  let l := quart w k
  let H := Field.field w h
  let b := Interpolate.coeff q w a
  let ν := gibbsMeasure J H b l
  let t := Tilt.mass J q l H w (quart_pos hw hk)
  have he : t.mean (fun x => t.L x * (x i * x i)) a =
      ∑ j, w j/2 * Lebowitz.raw J b l H j i := by
    have hx (x : I → ℝ) : t.L x * (x i * x i) =
        ∑ j, w j/2 * (x j*x j*(x i*x i)) := by
      change Interpolate.moment w x * _ = _
      rw [Interpolate.moment,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change (∫ x, t.L x * (x i*x i) ∂ν) = _
    simp_rw [hx]
    have hi (j) := Lebowitz.raw_integrable J b l (quart_pos hw hk) H j i
    rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (w j/2))]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have hu : t.mean t.L a = ∑ j, w j/2 * second w k r L h a j := by
    change (∫ x, Interpolate.moment w x ∂ν) = _
    unfold Interpolate.moment
    rw [integral_finsetSum _ (fun j _ => (integrable_pair J H b l (quart_pos hw hk) j j).const_mul (w j/2))]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have hd := t.deriv ((Tilt.Poly.x i).mul (Tilt.Poly.x i)) a
  rw [he,hu,Finset.sum_mul,← Finset.sum_sub_distrib] at hd
  convert! hd using 1
  change (∑ j, w j/2 * (Lebowitz.raw J b l H j i -
      second w k r L h a j * second w k r L h a i)) =
    ∑ j, (w j/2 * Lebowitz.raw J b l H j i -
      w j/2 * second w k r L h a j * second w k r L h a i)
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lebowitz (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (hh : 0 ≤ h) (i : I) :
    dsecond w k r L h a i ≤ ∑ j, w j * ((connected w k r L h a i j)^2 +
      2*mean w k r L h a i*mean w k r L h a j*connected w k r L h a i j) := by
  refine Finset.sum_le_sum fun j _ => ?_
  have he := Lebowitz.bound (bond w L) (Interpolate.coeff (quad w r L) w a) (quart w k)
    (bond_nonneg hw hL) (quart_pos hw hk) (field_pos hw hh) j i
  refine (mul_le_mul_of_nonneg_left he (div_nonneg (hw j).le (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  change w j/2 * (2 * (connected w k r L h a j i ^ 2 +
    2*mean w k r L h a j*mean w k r L h a i*connected w k r L h a j i)) = _
  rw [symm j i]
  ring

theorem ghs_zero (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (hh : 0 ≤ h) (i : I) :
    second w k r L h 0 i ≤ pair w k r L i i + (mean w k r L h 0 i)^2 := by
  let J := bond w L
  let q := quad w r L
  let l := quart w k
  have he := Field.decreasing J q l (bond_nonneg hw hL) (quart_pos hw hk)
    (h := 0) (H := Field.field w h) (fun _ => le_rfl) (field_pos hw hh) i i
  have hz := Field.m_neg J q l (quart_pos hw hk) 0 i
  rw [neg_zero] at hz
  have hm : Field.m J q l 0 i = 0 := by linarith
  rw [Field.c,Field.c,hm,zero_mul,sub_zero,sub_le_iff_le_add] at he
  unfold second pair mean
  rw [coeff_zero,sq]
  exact he

end Ordered.PhysicalSpin
end
