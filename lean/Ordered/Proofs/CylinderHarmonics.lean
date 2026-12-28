-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderRow
public import Ordered.Proofs.FinitePartsCylinder

/-! Sections 10 and 19. The angular contribution to the row difference.
Apply the three-term recurrence of the spherical addition formula
directly to two evaluation vectors. This gives a chord estimate
without differentiating the spherical harmonics. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Finset
namespace Ordered.FiniteParts.Flux

variable {R : ℝ}

def intensity (R : ℝ) (j : ℕ) := (2*(j:ℝ)+1)/(4*π*R^2)
def cosine (x y : Sphere3 R) := 1 - ‖(x:E3) - (y:E3)‖^2 / (2*R^2)

structure Harmonics (R : ℝ) where
  Y : ∀ j : ℕ, Sphere3 R → Fin (2*j+1) → ℝ
  P : ℕ → ℝ → ℝ
  base : ∀ t, P 0 t = 1
  step : ∀ t (j : ℕ), ((j:ℝ)+1) * P (j+1) t = (2*j+1)*t*P j t - j*P (j-1) t
  addition : ∀ j x y, (∑ i, Y j x i * Y j y i) = intensity R j * P j (cosine x y)

namespace Harmonics
variable (H : Harmonics R)

theorem at_one (j : ℕ) : H.P j 1 = 1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => exact H.base _
    | succ k =>
      have hk := H.step 1 k
      rw [ih k (by omega),ih (k-1) (by omega)] at hk
      apply mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
      linarith

theorem norm (j : ℕ) (x : Sphere3 R) :
    ∑ i, H.Y j x i ^ 2 = intensity R j := by
  simpa only [cosine,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
    sub_zero,H.at_one,mul_one,sq] using H.addition j x x

theorem p_bound (hR : 0 < R) (x y : Sphere3 R) (j : ℕ) :
    |H.P j (cosine x y)| ≤ 1 := by
  have h1 : 0 ≤ ∑ i, (H.Y j x i - H.Y j y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i, (H.Y j x i + H.Y j y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,add_sq,sum_sub_distrib,sum_add_distrib,H.norm,mul_assoc,
    ← mul_sum,H.addition] at h1 h2
  have hp : 0 < intensity R j := by unfold intensity; positivity
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith

theorem step_bound (hR : 0 < R) (x y : Sphere3 R) (j : ℕ) :
    |H.P (j+1) (cosine x y) - H.P j (cosine x y)| ≤
      ((j:ℝ)+1) * (1-cosine x y) := by
  let t := cosine x y
  have ht : 0 ≤ 1-t := by unfold t cosine; rw [sub_sub_cancel]; positivity
  induction j with
  | zero =>
    have e := H.step t 0
    simp only [Nat.cast_zero,zero_add,mul_zero,one_mul,zero_mul,sub_zero,H.base,mul_one] at e
    change |H.P 1 t - H.P 0 t| ≤ (((0:ℕ):ℝ)+1) * (1-t)
    rw [e,H.base,abs_sub_comm,abs_of_nonneg ht]
    simp
  | succ j ih =>
    let k := j+1
    have he : ((k:ℝ)+1)*(H.P (k+1) t - H.P k t) =
        (k:ℝ)*(H.P k t - H.P j t) + (2*k+1)*(t-1)*H.P k t := by
      rw [mul_sub,H.step,show k-1=j by unfold k; omega]
      ring
    have hp : 0 < (k:ℝ)+1 := by positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ)+1),abs_sub_comm t,abs_of_nonneg ht]
    have h1 := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) k)
    have h2 := mul_le_mul_of_nonneg_left (H.p_bound hR x y k)
      (mul_nonneg (by positivity : 0 ≤ 2*(k:ℝ)+1) ht)
    have hk : (k:ℝ) = (j:ℝ)+1 := by simp [k]
    change (k:ℝ) * |H.P k t - H.P j t| + _ ≤ ((k:ℝ)+1) * (((k:ℝ)+1) * (1-t))
    exact (add_le_add h1 h2).trans_eq (by rw [← hk]; ring)

theorem p_increment (hR : 0 < R) (x y : Sphere3 R) (j : ℕ) :
    |H.P j (cosine x y) - 1| ≤
      (j:ℝ)*(j+1)/2 * (1-cosine x y) := by
  induction j with
  | zero => simp [H.base]
  | succ j ih =>
    refine (abs_sub_le _ (H.P j (cosine x y)) _).trans
      ((add_le_add (H.step_bound hR x y j) ih).trans_eq ?_)
    push_cast
    ring

theorem angular (hR : 0 < R) (x y : Sphere3 R) (j : ℕ) :
    (∑ i, (H.Y j x i - H.Y j y i)^2) ≤ intensity R j *
      (4 * min 1 ((j:ℝ)*(j+1)*‖(x:E3)-(y:E3)‖^2/R^2)) := by
  have hu := (abs_le.mp (H.p_bound hR x y j)).1
  have hv := (abs_le.mp (H.p_increment hR x y j)).1
  have he : (j:ℝ)*(j+1)/2 * (1-cosine x y) =
      (j:ℝ)*(j+1)*‖(x:E3)-(y:E3)‖^2/R^2/4 := by unfold cosine; ring
  rw [he] at hv
  have hn : 0 ≤ (j:ℝ)*(j+1)*‖(x:E3)-(y:E3)‖^2/R^2 := by positivity
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,H.norm,mul_assoc,
    ← mul_sum,H.addition]
  have hi : 0 < intensity R j := by unfold intensity; positivity
  have haux (p q : ℝ) (h1 : -1 ≤ p) (h2 : -(q/4) ≤ p-1) (h3 : 0 ≤ q) :
      2-2*p ≤ 4*min 1 q := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    exact le_min (by linarith) (by linarith)
  calc
    _ = intensity R j * (2-2*H.P j (cosine x y)) := by ring
    _ ≤ _ := by
      rw [← mul_assoc (j:ℝ) ((j:ℝ)+1)]
      exact mul_le_mul_of_nonneg_left (haux _ _ hu hv hn) hi.le

end Harmonics
end Ordered.FiniteParts.Flux
end
