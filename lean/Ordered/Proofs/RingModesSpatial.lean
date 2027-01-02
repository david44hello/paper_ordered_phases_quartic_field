-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesMeridian
public import Ordered.Proofs.RingModesHartley
public import Ordered.Proofs.LatitudeHeatProduct

/-!
# Separation of variables for the latitude Laplacian
Compute the two
parts directly from the conductances of the finite sphere.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Module
open scoped RealInnerProductSpace

variable {R : ℝ} {n m : ℕ} [NeZero m]

abbrev Index (n m : ℕ) := ZMod m × Level n

omit [NeZero m] in
theorem edge_split (R : ℝ) (i j : Fin n) (a b : ZMod m) :
    (sphere R n m).c (i,a) (j,b) =
      (if a = b then longitude m * (merMesh R n).c i j else 0) +
      (if i = j then
        (if a+1 = b then lonC R (i,a) else 0) +
        (if b+1 = a then lonC R (i,a) else 0) else 0) := by
  simp only [sphere, forward, lonC, merMesh]
  by_cases he : i = j
  · subst j
    simp only [true_and, ite_true, mul_add]
    grind
  · simp only [he, Ne.symm he, false_and, ite_false, mul_add]
    grind

theorem lap_split (hR : 0 < R) (hn : 2 ≤ n)
    (x : Sites n m → ℝ) (i : Fin n) (a : ZMod m) :
    (sphere R n m).lap x (i,a) =
      (merMesh R n).lap (fun j => x (j,a)) i +
      ((2*x (i,a) - x (i,a+1) - x (i,a-1)) / (longitude m)^2) / Charts.Latitude.radius R i^2 := by
  let u (j : Fin n) := (merMesh R n).c i j * (x (i,a) - x (j,a))
  let v (b : ZMod m) :=
    (if a+1 = b then lonC R (i,a) * (x (i,a)-x (i,b)) else 0) +
    (if a-1 = b then lonC R (i,a) * (x (i,a)-x (i,b)) else 0)
  have h (j : Fin n) (b : ZMod m) :
      (sphere R n m).c (i,a) (j,b) * (x (i,a) - x (j,b)) =
      (if a = b then longitude m * u j else 0) + (if i = j then v b else 0) := by
    rw [edge_split, add_mul]
    congr 1
    · by_cases e : a = b
      · subst b; simp [u, mul_assoc]
      · simp [e]
    · by_cases e : i = j
      · subst j
        have he : b+1 = a ↔ a-1 = b := by rw [sub_eq_iff_eq_add,eq_comm]
        simp only [v, he, ite_true, add_mul, ite_mul, zero_mul]
      · simp [e]
  have hsum : (∑ y, (sphere R n m).c (i,a) y * (x (i,a)-x y)) =
      longitude m * (∑ j, u j) + lonC R (i,a) * (x (i,a)-x (i,a+1)) +
        lonC R (i,a) * (x (i,a)-x (i,a-1)) := by
    rw [Fintype.sum_prod_type]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp [v, Finset.mul_sum, Finset.sum_add_distrib, add_assoc]
  rw [Mesh.lap, hsum]
  change _ / (longitude m * weight R i) = (∑ j, u j) / weight R i + _
  have hw := weight_pos hR i
  have hd := longitude_pos m
  have hr := radius_pos hR hn i
  unfold lonC
  dsimp only
  field_simp
  ring

def angular (R : ℝ) (k : ZMod m) (x : Radial n) (s : Sites n m) :=
  ⟪probe R s.1,x⟫ * cas k s.2

theorem angular_action (hR : 0 < R) (hn : 2 ≤ n) (k : ZMod m) (x : Radial n) :
    (sphere R n m).op (angular R k x) =
    angular R k ((meridianData hR hn).pencil (q k) x) := by
  funext s
  rcases s with ⟨i,a⟩
  change angular R k x (i,a) + (sphere R n m).lap (angular R k x) (i,a) = _
  rw [lap_split hR hn]
  have he : (fun j : Fin n => angular R k x (j,a)) =
      fun j => ((sqrt (2*π))⁻¹ * cas k a) * decode R n x j := by
    funext j
    rw [angular, probe_apply]
    dsimp only
    ring
  rw [he, Mesh.lap_scale]
  simp only [angular,probe_apply,pencil_decode hR hn]
  have hc := cas_difference k a
  change _ = (sqrt (2*π))⁻¹ * (decode R n x i + (merMesh R n).lap (decode R n x) i + _) * _
  unfold longitude
  linear_combination ((sqrt (2*π))⁻¹ * decode R n x i / Charts.Latitude.radius R i^2) * hc

def vector (hR : 0 < R) (hn : 2 ≤ n) (α : Index n m) :=
  angular R α.1 ((meridianData hR hn).vec (q α.1) α.2)

def frequency (hR : 0 < R) (hn : 2 ≤ n) (α : Index n m) :=
  (bands hR hn α.2).freq (q α.1)

theorem frequency_pos (hR : 0 < R) (hn : 2 ≤ n) (α : Index n m) :
    0 < frequency hR hn α := by
  have h := (bands hR hn α.2).lower _ (q_nonneg α.1)
  exact lt_of_lt_of_le (mul_pos (bands hR hn α.2).ha
    (add_pos_of_pos_of_nonneg one_pos (q_nonneg _))) h

omit [NeZero m] in
theorem frequency_sq (hR : 0 < R) (hn : 2 ≤ n) (α : Index n m) :
    frequency hR hn α ^ 2 = (meridianData hR hn).eig α.2 (q α.1) :=
  (meridianData hR hn).band_sq _ _

theorem eigen (hR : 0 < R) (hn : 2 ≤ n) (α : Index n m) :
    (sphere R n m).op (vector hR hn α) = frequency hR hn α ^ 2 • vector hR hn α := by
  rw [vector, angular_action hR hn, Meridian.apply_vec, frequency_sq]
  funext x
  simp only [Pi.smul_apply, angular, real_inner_smul_right, smul_eq_mul]
  ring

theorem eigen_lap (hR : 0 < R) (hn : 2 ≤ n) (α : Index n m) (i : Sites n m) :
    (sphere R n m).lap (vector hR hn α) i =
      (frequency hR hn α ^ 2 - 1) * vector hR hn α i := by
  have h := congrFun (eigen hR hn α) i
  change vector hR hn α i + (sphere R n m).lap (vector hR hn α) i =
    frequency hR hn α ^ 2 * vector hR hn α i at h
  linarith

end Ordered.RingModes
