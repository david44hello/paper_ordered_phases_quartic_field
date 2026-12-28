-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinCross

/-! An alternative route to the numerical diagonal estimate (fr:low).
Differentiate the connected pair in the uniform decrement and contract
with a row. This uses only nonnegative external fields. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.TruePair

namespace Flow
variable {I : Type} [Fintype I] (w k r : I → ℝ) (L : I → I → ℝ)

def raw (h a : ℝ) := Field.e (bond w L) (Interpolate.coeff (quad w r L) w a)
  (quart w k) (Field.field w h)

def rate (h a : ℝ) (i j : I) :=
  ∑ u, (w u/2) * (Lebowitz.four (bond w L) (Interpolate.coeff (quad w r L) w a)
    (quart w k) (Field.field w h) i j u - raw w k r L h a i j * second w k r L h a u)

def dc (h a : ℝ) (i j : I) := rate w k r L h a i j -
  (dmean w k r L h a i * mean w k r L h a j + mean w k r L h a i * dmean w k r L h a j)

def energy (h : ℝ) (i : I) (a : ℝ) := wL2Sq w (connected w k r L h a i)
def speed (h : ℝ) (i : I) (a : ℝ) :=
  ∑ j, w j * (2 * connected w k r L h a i j * dc w k r L h a i j)

variable {w k r L} {h a : ℝ}
theorem raw_deriv (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) (i j : I) (a : ℝ) :
    HasDerivAt (fun t => raw w k r L h t i j) (rate w k r L h a i j) a := by
  let J := bond w L
  let q := quad w r L
  let l := quart w k
  let H := Field.field w h
  let b := Interpolate.coeff q w a
  let ν := gibbsMeasure J H b l
  let t := Tilt.mass J q l H w (quart_pos hw hk)
  have he : t.mean (fun x => t.L x * (x i * x j)) a =
      ∑ u, w u/2 * Lebowitz.four J b l H i j u := by
    have hx (x : I → ℝ) : t.L x * (x i * x j) =
        ∑ u, w u/2 * (x i*x j*(x u*x u)) := by
      change Interpolate.moment w x * _ = _
      rw [Interpolate.moment,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change (∫ x, t.L x * (x i*x j) ∂ν) = _
    simp_rw [hx]
    have hi (u) := Lebowitz.four_int J b l (quart_pos hw hk) H i j u
    rw [integral_finsetSum _ (fun u _ => (hi u).const_mul (w u/2))]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have hu : t.mean t.L a = ∑ u, w u/2 * second w k r L h a u := by
    change (∫ x, Interpolate.moment w x ∂ν) = _
    unfold Interpolate.moment
    rw [integral_finsetSum _ (fun u _ => (integrable_pair J H b l (quart_pos hw hk) u u).const_mul (w u/2))]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have hd := t.deriv ((Tilt.Poly.x i).mul (Tilt.Poly.x j)) a
  rw [he,hu,Finset.sum_mul,← Finset.sum_sub_distrib] at hd
  convert! hd using 1
  change (∑ u, w u/2 * (Lebowitz.four J b l H i j u -
      raw w k r L h a i j * second w k r L h a u)) =
    ∑ u, (w u/2 * Lebowitz.four J b l H i j u -
      w u/2 * second w k r L h a u * raw w k r L h a i j)
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cov_deriv (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) (i j : I) (a : ℝ) :
    HasDerivAt (fun t => connected w k r L h t i j) (dc w k r L h a i j) a :=
  (raw_deriv hw hk i j a).sub ((derivative_mean hw hk i a).mul (derivative_mean hw hk j a))

theorem energy_deriv (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) (i : I) (a : ℝ) :
    HasDerivAt (energy w k r L h i) (speed w k r L h i a) a := by
  unfold energy speed wL2Sq
  refine HasDerivAt.fun_sum fun j _ => ?_
  simpa using! ((cov_deriv (r := r) (L := L) (h := h) hw hk i j a).pow 2).const_mul (w j)

theorem mean_nonneg (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hh : 0 < h) (r : I → ℝ) (a : ℝ) (i : I) : 0 ≤ mean w k r L h a i :=
  Tilt.mean_nonneg _ _ _ _ (bond_nonneg hw hL) (quart_pos hw hk) (field_pos hw hh.le) _

theorem dmean_nonneg (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hh : 0 < h) (r : I → ℝ) (a : ℝ) (i : I) : 0 ≤ dmean w k r L h a i := by
  apply (derivative_mean hw hk i a).nonneg_of_monotone
  intro s t hst
  exact Mass.mean_mono (bond_nonneg hw hL) (quart_pos hw hk)
    (fun j => sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hst (hw j).le))
    (field_pos hw hh.le) i

section Algebra
variable {C : I → I → ℝ} {m : I → ℝ} {M R : ℝ}

theorem cross_sum (hw : ∀ i, 0 < w i) (hc : ∀ i j, 0 ≤ C i j)
    (hp : ∀ i, 0 ≤ m i) (hm : ∀ i, m i ≤ M) (hr : ∀ i, row w (C i) ≤ R)
    (i j : I) :
    (∑ u, w u * (C i u * C j u + m i * m u * C j u + m j * m u * C i u)) ≤
      (∑ u, w u * C i u * C j u) + 2*M^2*R := by
  have h (k l : I) : (∑ u, w u * (m k * m u * C l u)) ≤ M^2*R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr l) (sq_nonneg M))
    rw [row,Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [mul_left_comm (M^2)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (mul_le_mul (hm k) (hm u) (hp u) ((hp k).trans (hm k))) (hc l u)).trans_eq
        (by rw [sq])) (hw u).le
  simp only [mul_add,Finset.sum_add_distrib]
  simp_rw [← mul_assoc (w _) (C i _)]
  linarith only [h i j,h j i]

theorem schur (hw : ∀ i, 0 < w i) (hc : ∀ i j, 0 ≤ C i j)
    (hs : ∀ i j, C i j = C j i) (hr : ∀ i, row w (C i) ≤ R) (f : I → ℝ) :
    (∑ j, w j * (2 * f j * ∑ u, w u * f u * C j u)) ≤ 2*R * wL2Sq w f := by
  let A := fun i j => w i * f i ^ 2 * (w j * C i j)
  have ht : (∑ i, ∑ j, A i j) ≤ R * wL2Sq w f := by
    rw [wL2Sq,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold A
    rw [← Finset.mul_sum,mul_comm R]
    exact mul_le_mul_of_nonneg_left (hr i) (mul_nonneg (hw i).le (sq_nonneg _))
  have he : (∑ j, w j * (2 * f j * ∑ u, w u * f u * C j u)) ≤
      ∑ i, ∑ j, (A i j + A j i) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    unfold A
    rw [hs j i]
    have := hw i
    have := hw j
    have := hc i j
    linear_combination w i * w j * C i j * sq_nonneg (f i - f j)
  simp only [Finset.sum_add_distrib] at he
  rw [Finset.sum_comm (f := fun i j => A j i)] at he
  linarith only [he,ht]

end Algebra

theorem rate_upper (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hh : 0 < h) {M R : ℝ} (hm : ∀ i, mean w k r L h a i ≤ M)
    (hr : ∀ i, row w (connected w k r L h a i) ≤ R) (i j : I) :
    rate w k r L h a i j ≤
      (∑ u, w u * connected w k r L h a i u * connected w k r L h a j u) + 2*M^2*R := by
  have hp := mean_nonneg hw hL hk hh r a
  have hc : ∀ i j, 0 ≤ connected w k r L h a i j :=
    fkg (bond_nonneg hw hL) (quart_pos hw hk) (field_pos hw hh.le) _
  refine le_trans ?_ (cross_sum hw hc hp hm hr i j)
  refine Finset.sum_le_sum fun u _ => ?_
  have he := Lebowitz.cross_bound (bond w L) (Interpolate.coeff (quad w r L) w a)
    (quart w k) (bond_nonneg hw hL) (quart_pos hw hk) (field_pos hw hh.le) i j u
  refine (mul_le_mul_of_nonneg_left he (div_nonneg (hw u).le zero_le_two)).trans_eq ?_
  unfold connected mean
  ring

theorem dc_upper (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hh : 0 < h) {M R : ℝ} (hm : ∀ i, mean w k r L h a i ≤ M)
    (hr : ∀ i, row w (connected w k r L h a i) ≤ R) (i j : I) :
    dc w k r L h a i j ≤
      (∑ u, w u * connected w k r L h a i u * connected w k r L h a j u) + 2*M^2*R := by
  have hp := mean_nonneg hw hL hk hh r a
  have hd := dmean_nonneg hw hL hk hh r a
  exact (sub_le_self _ (add_nonneg (mul_nonneg (hd i) (hp j)) (mul_nonneg (hp i) (hd j)))).trans
    (rate_upper hw hL hk hh hm hr i j)

theorem speed_upper (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hh : 0 < h) {M R : ℝ} (hR : 0 ≤ R) (hm : ∀ i, mean w k r L h a i ≤ M)
    (hr : ∀ i, row w (connected w k r L h a i) ≤ R) (i : I) :
    speed w k r L h i a ≤ 2*R * energy w k r L h i a + 4*M^2*R^2 := by
  let C := connected w k r L h a
  have hc : ∀ i j, 0 ≤ C i j :=
    fkg (bond_nonneg hw hL) (quart_pos hw hk) (field_pos hw hh.le) _
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (dc_upper hw hL hk hh hm hr i j)
      (mul_nonneg zero_le_two (hc i j))) (hw j).le).trans ?_
  simp only [mul_add,Finset.sum_add_distrib]
  refine add_le_add (schur hw hc (fun i j => PhysicalSpin.symm i j) hr (C i)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr i) (by positivity : 0 ≤ 4*M^2*R) |>.trans_eq
    (show 4*M^2*R*R = 4*M^2*R^2 by ring))
  rw [row,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => le_of_eq (by ring)

end Flow
end Ordered.PhysicalSpin
end
