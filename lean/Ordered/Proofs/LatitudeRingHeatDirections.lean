-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatBlocks

/-! Averages in the three separate directions of the ring graph and their errors. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ordered.Charts.RingHeat
open Latitude

variable {n m N : ℕ} [NeZero m] [NeZero N]

abbrev Ring (n m N : ℕ) := ZMod N × Latitude.Sites n m

variable (P : Physical) (η : ℝ)

def tickBlock (N : ℕ) (t : ZMod N) := ⌊(t.val * P.dt N + 0)/η⌋₊
def rowBlock (n : ℕ) (i : Fin n) := ⌊(i.val * width P.R n + width P.R n / 2)/η⌋₊
def lonBlock (η : ℝ) (m : ℕ) (j : ZMod m) := ⌊(j.val * longitude m + 0)/η⌋₊

def cell (x : Ring n m N) : ℕ × ℕ × ℕ :=
  (tickBlock P η N x.1, rowBlock P η n x.2.1, lonBlock η m x.2.2)

def avgT (u : Ring n m N → ℝ) (x : Ring n m N) :=
  avg (fun _ => 1) (tickBlock P η N) (fun a => u (a,x.2)) x.1
def avgR (u : Ring n m N → ℝ) (x : Ring n m N) :=
  avg (weight P.R) (rowBlock P η n) (fun a => u (x.1,a,x.2.2)) x.2.1
def avgL (η : ℝ) (u : Ring n m N → ℝ) (x : Ring n m N) :=
  avg (fun _ => 1) (lonBlock η m) (fun a => u (x.1,x.2.1,a)) x.2.2

def size (u : Ring n m N → ℝ) := ∑ t, ∑ i, ∑ j, weight P.R i * u (t,i,j)^2

theorem sizeT (u : Ring n m N → ℝ) :
    size P u = ∑ i, ∑ j, weight P.R i * ∑ t, 1 * u (t,i,j)^2 := by
  unfold size
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_sum, one_mul]

theorem sizeR (u : Ring n m N → ℝ) :
    size P u = ∑ t, ∑ j, ∑ i, weight P.R i * u (t,i,j)^2 :=
  sum_congr rfl fun _ _ => sum_comm

theorem sizeL (u : Ring n m N → ℝ) :
    size P u = ∑ t, ∑ i, weight P.R i * ∑ j, 1 * u (t,i,j)^2 := by
  simp only [size, mul_sum, one_mul]

theorem avgT_le (u : Ring n m N → ℝ) : size P (avgT P η u) ≤ size P u := by
  rw [sizeT, sizeT]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (avg_sq (w := fun _ : ZMod N => (1:ℝ)) (tickBlock P η N) (fun t => u (t,i,j))
      (fun _ => one_pos)) (weight_pos P.radius_pos i).le

theorem avgR_le (u : Ring n m N → ℝ) : size P (avgR P η u) ≤ size P u := by
  rw [sizeR, sizeR]
  exact sum_le_sum fun t _ => sum_le_sum fun j _ =>
    avg_sq (w := weight P.R) (rowBlock P η n) (fun i => u (t,i,j)) (fun i => weight_pos P.radius_pos i)

theorem avgT_sub (u v : Ring n m N → ℝ) : avgT P η (u - v) = avgT P η u - avgT P η v := by
  funext x
  simp only [avgT, avg, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_div]

theorem avgR_sub (u v : Ring n m N → ℝ) : avgR P η (u - v) = avgR P η u - avgR P η v := by
  funext x
  simp only [avgR, avg, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_div]

theorem ring_split (hn : 2 ≤ n) (u : Ring n m N → ℝ) :
    (P.ring n m N).energy u =
      P.dt N * (∑ t, ∑ i, ∑ j, longitude m * (rim P.R n (i.val+1) / width P.R n) *
        (u (t,i,j) - u (t,finRotate n i,j))^2) +
      P.dt N * (∑ t, ∑ i, ∑ j, weight P.R i / (longitude m * Charts.Latitude.radius P.R i^2) *
        (u (t,i,j) - u (t,i,j+1))^2) +
      ∑ i, ∑ j, longitude m * weight P.R i / P.dt N * ∑ t, (u (t,i,j) - u (t+1,i,j))^2 := by
  unfold Physical.ring
  rw [product_split (sphere_valid P.radius_pos n m).symm]
  have hw : ∀ x, (sphere P.R n m).w x = longitude m * weight P.R x.1 := fun _ => rfl
  simp only [energy_eq P.R hn, hw, edgeEnergy, Fintype.sum_prod_type, merC, lonC, down, right,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_addRight,
    ← mul_sum, sum_add_distrib, mul_add]
  rfl

theorem radius_le {R : ℝ} (hR : 0 < R) (i : Fin n) : Charts.Latitude.radius R i ≤ R :=
  mul_le_of_le_one_right hR.le (sin_le_one _)

variable {η}

theorem errorT (hη : 0 < η) (hn : 2 ≤ n) (u : Ring n m N → ℝ) :
    P.dt N * longitude m * size P (u - avgT P η u) ≤
      (η + P.dt N)^2 * (P.ring n m N).energy u := by
  have hd := P.dt_pos N
  have hl := longitude_pos m
  have hR := P.radius_pos
  rw [ring_split P hn, sizeT]
  have h (i : Fin n) (j : ZMod m) : P.dt N * longitude m * (weight P.R i *
      ∑ t, 1 * ((u - avgT P η u) (t,i,j))^2) ≤ (η + P.dt N)^2 *
      (longitude m * weight P.R i / P.dt N * ∑ t, (u (t,i,j) - u (t+1,i,j))^2) := by
    have hw := weight_pos hR i
    have h1 := cyclic_chain (N := N) hd hη (fun t => u (t,i,j))
    simp only [one_mul]
    calc _ ≤ P.dt N * longitude m * (weight P.R i * ((η/P.dt N + 1)^2 *
          ∑ t, (u (t,i,j) - u (t+1,i,j))^2)) := by
          gcongr
          exact h1
      _ = _ := by field_simp
  have h0 : ∀ i : Fin n, 0 ≤ rim P.R n (i.val+1) := fun i => (rim_nonneg hR i).2
  have hw := width_pos hR hn
  have hw' := fun i : Fin n => (weight_pos hR i).le
  rw [mul_add]
  refine le_trans ?_ (le_add_of_nonneg_left ?_)
  · simp only [mul_sum] at h ⊢
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
  · refine mul_nonneg (sq_nonneg _) (add_nonneg ?_ ?_)
    · refine mul_nonneg hd.le (sum_nonneg fun t _ => sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
      have := h0 i
      positivity
    · refine mul_nonneg hd.le (sum_nonneg fun t _ => sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
      have := hw' i
      positivity

theorem errorR (hη : 0 < η) (hn : 2 ≤ n) (u : Ring n m N → ℝ) :
    P.dt N * longitude m * size P (u - avgR P η u) ≤
      (η + width P.R n)^2 * (P.ring n m N).energy u := by
  have hd := P.dt_pos N
  have hl := longitude_pos m
  have hR := P.radius_pos
  rw [ring_split P hn, sizeR]
  have h0 : ∀ i : Fin n, 0 ≤ rim P.R n (i.val+1) := fun i => (rim_nonneg hR i).2
  have hw := width_pos hR hn
  have hw' := fun i : Fin n => (weight_pos hR i).le
  have h (t : ZMod N) (j : ZMod m) : P.dt N * longitude m *
      (∑ i, weight P.R i * ((u - avgR P η u) (t,i,j))^2) ≤ (η + width P.R n)^2 *
      (P.dt N * ∑ i : Fin n, longitude m * (rim P.R n (i.val+1) / width P.R n) *
        (u (t,i,j) - u (t,finRotate n i,j))^2) := by
    have h1 := meridian_chain hR hn hη (fun i => u (t,i,j))
    calc _ ≤ P.dt N * longitude m * ((η + width P.R n)^2 * ∑ i : Fin n,
          rim P.R n (i.val+1) / width P.R n * (u (t,i,j) - u (t,finRotate n i,j))^2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by simp only [mul_assoc, ← mul_sum]; ring
  rw [add_assoc, mul_add]
  refine le_trans ?_ (le_add_of_nonneg_right ?_)
  · rw [show (∑ t, ∑ i, ∑ j, longitude m * (rim P.R n (i.val+1) / width P.R n) *
        (u (t,i,j) - u (t,finRotate n i,j))^2) = ∑ t, ∑ j, ∑ i, longitude m *
        (rim P.R n (i.val+1) / width P.R n) * (u (t,i,j) - u (t,finRotate n i,j))^2 from
        sum_congr rfl fun _ _ => sum_comm]
    simp only [mul_sum] at h ⊢
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
  · refine mul_nonneg (sq_nonneg _) (add_nonneg ?_ ?_)
    · refine mul_nonneg hd.le (sum_nonneg fun t _ => sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
      have := hw' i
      positivity
    · refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
      have := hw' i
      positivity

theorem errorL (hη : 0 < η) (hn : 2 ≤ n) (u : Ring n m N → ℝ) :
    P.dt N * longitude m * size P (u - avgL η u) ≤
      (P.R * (η + longitude m))^2 * (P.ring n m N).energy u := by
  have hd := P.dt_pos N
  have hl := longitude_pos m
  have hR := P.radius_pos
  rw [ring_split P hn, sizeL]
  have h0 : ∀ i : Fin n, 0 ≤ rim P.R n (i.val+1) := fun i => (rim_nonneg hR i).2
  have hw := width_pos hR hn
  have hw' := fun i : Fin n => (weight_pos hR i).le
  have h (t : ZMod N) (i : Fin n) : P.dt N * longitude m *
      (weight P.R i * ∑ j, 1 * ((u - avgL η u) (t,i,j))^2) ≤ (P.R * (η + longitude m))^2 *
      (P.dt N * ∑ j, weight P.R i / (longitude m * Charts.Latitude.radius P.R i^2) *
        (u (t,i,j) - u (t,i,j+1))^2) := by
    have h1 := cyclic_chain (N := m) hl hη (fun j => u (t,i,j))
    have hwi := weight_pos hR i
    have hr := radius_pos hR hn i
    have hr' := radius_le hR i
    have hs : 0 ≤ ∑ j, (u (t,i,j) - u (t,i,j+1))^2 := sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 1 ≤ P.R^2 / Charts.Latitude.radius P.R i^2 := by
      rw [one_le_div₀ (by positivity)]
      gcongr
    simp only [one_mul]
    calc _ ≤ P.dt N * longitude m * (weight P.R i * ((η/longitude m + 1)^2 *
          ∑ j, (u (t,i,j) - u (t,i,j+1))^2)) := by gcongr; exact h1
      _ = (P.dt N * longitude m * (weight P.R i * ((η/longitude m + 1)^2 *
          ∑ j, (u (t,i,j) - u (t,i,j+1))^2))) * 1 := by ring
      _ ≤ (P.dt N * longitude m * (weight P.R i * ((η/longitude m + 1)^2 *
          ∑ j, (u (t,i,j) - u (t,i,j+1))^2))) * (P.R^2 / Charts.Latitude.radius P.R i^2) := by gcongr
      _ = _ := by rw [← mul_sum]; field_simp
  have k1 : P.dt N * longitude m * (∑ t, ∑ i, weight P.R i * ∑ j, 1 * ((u - avgL η u) (t,i,j))^2) ≤
      (P.R * (η + longitude m))^2 * (P.dt N * ∑ t, ∑ i, ∑ j,
        weight P.R i / (longitude m * Charts.Latitude.radius P.R i^2) * (u (t,i,j) - u (t,i,j+1))^2) := by
    simp only [mul_sum] at h ⊢
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
  have k2 : 0 ≤ ∑ i, ∑ j, longitude m * weight P.R i / P.dt N *
      ∑ t, (u (t,i,j) - u (t+1,i,j))^2 := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    have := hw' i
    positivity
  have k3 : 0 ≤ P.dt N * ∑ t, ∑ i : Fin n, ∑ j, longitude m * (rim P.R n (i.val+1) / width P.R n) *
        (u (t,i,j) - u (t,finRotate n i,j))^2 := by
    refine mul_nonneg hd.le (sum_nonneg fun t _ => sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
    have := h0 i
    positivity
  exact k1.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

end Ordered.Charts.RingHeat
end
