-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesTensor

/-!
# Scalar covariance of the real time modes
Use the established
Longitude impulse and image sum to identify the finite spectral inverse
with the loop multiplier. No time heat representation is needed.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal
open Filter Topology

namespace Time

variable {N : ℕ} [NeZero N] {e ω : ℝ}

def images (N : ℕ) (e ω : ℝ) (j : ℤ) :=
  ∑' k : ℤ, line e ω (((j+k*N : ℤ):ℝ) * e)

omit [NeZero N] in
theorem images_congr (e ω : ℝ) {i j : ℤ} (h : (i : ZMod N) = j) :
    images N e ω i = images N e ω j := by
  have hd : (N:ℤ) ∣ i-j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,h,sub_self]
  obtain ⟨k,hk⟩ := hd
  rw [images, images, ← (Equiv.addRight k).tsum_eq
    (fun l : ℤ => line e ω (((j+l*N : ℤ):ℝ) * e))]
  apply tsum_congr
  intro l
  simp only [Equiv.coe_addRight]
  rw [show i+l*N = j+(l+k)*N by linarith]

theorem images_even (N : ℕ) (e ω : ℝ) (j : ℤ) :
    images N e ω (-j) = images N e ω j := by
  rw [images,images,← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro l
  simp only [Equiv.neg_apply,neg_mul,← neg_add,Int.cast_neg,line_even]

theorem images_loop (he : 0 < e) (hw : 0 < ω) (N : ℕ) [NeZero N] (i j : ZMod N) :
    images N e ω ((j.val:ℤ)-i.val) =
      loop (eta e ω) (amplitude e ω) (N*e) |j.val * e - i.val * e| := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hi : (i.val:ℝ) < N := by exact_mod_cast ZMod.val_lt i
  have hj : (j.val:ℝ) < N := by exact_mod_cast ZMod.val_lt j
  have h1 := mul_lt_mul_of_pos_right hi he
  have h2 := mul_lt_mul_of_pos_right hj he
  have h3 : 0 ≤ (i.val:ℝ)*e := by positivity
  have h4 : 0 ≤ (j.val:ℝ)*e := by positivity
  have ht : |j.val * e - i.val * e| ∈ Set.Icc (0:ℝ) (N*e) :=
    ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rw [← (hasSum_images _ (eta_pos he hw) (mul_pos hN he) ht).tsum_eq]
  rcases le_total (i.val*e) (j.val*e) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), images]
    refine tsum_congr fun k => ?_
    unfold line
    push_cast
    congr 1
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h), ← images_even, images]
    refine tsum_congr fun k => ?_
    unfold line
    push_cast
    congr 1
    ring

theorem images_impulse (he : 0 < e) (hw : 0 < ω) (j : ℤ) :
    (2 + (e*ω)^2) * images N e ω j - images N e ω (j+1) - images N e ω (j-1) =
      if (j : ZMod N) = 0 then e else 0 := by
  let f (a k : ℤ) := line e ω (((a+k*N:ℤ):ℝ) * e)
  have hn : (N:ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hf (a : ℤ) : Summable (f a) :=
    (summable_line he hw).comp_injective
      (show Function.Injective (fun k : ℤ => a+k*N) from fun _ _ h =>
        mul_right_cancel₀ hn (add_left_cancel h))
  have hh (k : ℤ) : (2+(e*ω)^2)*f j k - f (j+1) k - f (j-1) k =
      if j+k*N = 0 then e else 0 := by
    have h := line_impulse he hw (j+k*N)
    unfold f
    rw [show j+1+k*N=j+k*N+1 by ring, show j-1+k*N=j+k*N-1 by ring,
      Int.cast_add (j+k*N) 1, Int.cast_sub (j+k*N) 1, Int.cast_one, add_mul _ 1 e, sub_mul, one_mul]
    exact h
  change (2+(e*ω)^2) * (∑' k, f j k) - (∑' k, f (j+1) k) - (∑' k, f (j-1) k) = _
  rw [← tsum_mul_left, ← ((hf j).mul_left _).tsum_sub (hf (j+1)),
    ← (((hf j).mul_left _).sub (hf (j+1))).tsum_sub (hf (j-1))]
  simp_rw [hh]
  split
  next h =>
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd j N).mp h
    have eq (k : ℤ) : j+k*N = 0 ↔ k = -a := by
      rw [ha, mul_comm (N:ℤ), ← add_mul, mul_eq_zero, or_iff_left hn]
      omega
    simp [eq]
  next h =>
    have hne (k : ℤ) : j+k*N ≠ 0 := by
      intro he'
      have := congrArg (fun x : ℤ => (x : ZMod N)) he'
      simp at this
      contradiction
    simp [hne]

def imageKernel (e ω : ℝ) (i j : ZMod N) := images N e ω ((j.val:ℤ)-i.val)

theorem image_equation (he : 0 < e) (hw : 0 < ω) (i j : ZMod N) :
    matAct (timeLapMat N e) (imageKernel e ω i) j + ω^2 * imageKernel e ω i j =
      if i = j then e⁻¹ else 0 := by
  let p : ℤ := (j.val:ℤ)-i.val
  have hp : (p : ZMod N) = j-i := by simp [p]
  have hu : imageKernel e ω i (j+1) = images N e ω (p+1) :=
    images_congr _ _ (by simp [hp]; abel)
  have hl : imageKernel e ω i (j-1) = images N e ω (p-1) :=
    images_congr _ _ (by simp [hp]; abel)
  have h := images_impulse (N := N) he hw p
  simp only [hp,sub_eq_zero] at h
  rw [← CircleHeat.matrix N e, Mesh.matrix_action, CircleHeat.lap, hu, hl]
  change (2 * images N e ω p - _ - _) / e^2 + ω^2 * images N e ω p = _
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    rw [ite_eq_left hij.symm] at h
    field_simp; linarith
  · rw [ite_eq_right hij]
    rw [ite_eq_right (Ne.symm hij)] at h
    field_simp; linarith

theorem time_projection (he : 0 < e) (hw : 0 < ω) (hN : 2 ≤ N)
    (i r : ZMod N) : ∑ j, e * v e r j * imageKernel e ω i j =
      v e r i / (ω^2 + rate e r) := by
  let F := imageKernel e ω i
  have heq : ∑ j, e * v e r j * (matAct (timeLapMat N e) F j + ω^2 * F j) = v e r i := by
    simp only [F, image_equation he hw, mul_ite, mul_zero, sum_ite_eq,
      mem_univ, ite_true]
    field_simp
  have h := (timeLapMat_is_GraphLaplacian (ε := e) hN).self_adjoint (v e r) F
  unfold wInner at h
  simp only [eigen] at h
  simp only [mul_add, sum_add_distrib] at heq
  have hd : 0 < ω^2 + rate e r := by unfold rate; positivity
  apply (eq_div_iff hd.ne').mpr
  rw [← heq, h, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold F; ring

theorem loop_sum (he : 0 < e) (hw : 0 < ω) (hN : 2 ≤ N) (i j : ZMod N) :
    (∑ r, v e r i * v e r j / (ω^2 + rate e r)) =
      loop (eta e ω) (amplitude e ω) (N*e) |j.val * e - i.val * e| := by
  rw [← images_loop he hw]
  calc
    _ = ∑ r, (∑ t, e * v e r t * imageKernel e ω i t) * v e r j := by
      exact sum_congr rfl fun r _ => by rw [time_projection he hw hN]; ring
    _ = imageKernel e ω i j := by
      simp only [sum_mul]
      rw [sum_comm]
      calc
        _ = ∑ t, e * imageKernel e ω i t * (∑ r, v e r t * v e r j) := by
          simp only [mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = _ := by simp [full he,mul_ite]; field_simp
    _ = _ := rfl

end Time

end Ordered.RingModes
