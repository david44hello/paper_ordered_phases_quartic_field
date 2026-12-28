-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesBasis

/-!
# The mass-one product Green function from spatial modes
Lift the existing
scalar time impulse to the sphere. No separate walk formula is needed.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Module Finset
open scoped RealInnerProductSpace

variable {R e : ℝ} {n m : ℕ} [NeZero m] (hR : 0 < R) (hn : 2 ≤ n)

def spectral (a : ℝ → ℝ) (x y : Sites n m) :=
  ∑ α, a (frequency hR hn α) * vector hR hn α x * vector hR hn α y

def green (e : ℝ) (p : ℤ) := spectral hR hn (m := m) (fun ω => line e ω (p * e))

theorem spectral_flip (a : ℝ → ℝ) (x y : Sites n m) :
    spectral hR hn a x y = spectral hR hn a y x :=
  sum_congr rfl fun _ _ => by ring

theorem green_even (e : ℝ) (p : ℤ) (x y : Sites n m) :
    green hR hn e (-p) x y = green hR hn e p x y := by
  simp only [green,Int.cast_neg,neg_mul,line_even]

theorem spectral_op (a : ℝ → ℝ) (x y : Sites n m) :
    (sphere R n m).op (spectral hR hn a x) y =
    ∑ α, (a (frequency hR hn α) * vector hR hn α x) *
      (frequency hR hn α ^ 2 * vector hR hn α y) := by
  have he : spectral hR hn a x =
      ∑ α, (a (frequency hR hn α) * vector hR hn α x) • vector hR hn α := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,spectral]
  rw [he,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun α _ => ?_
  rw [map_smul, eigen, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Relative to ε times the spatial volume. The right side has already
been multiplied by ε², in the convention of Longitude.line_impulse. -/
theorem impulse (he : 0 < e) (p : ℤ) (x y : Sites n m) :
    2 * green hR hn e p x y + e^2 * (sphere R n m).op (green hR hn e p x) y -
      green hR hn e (p+1) x y - green hR hn e (p-1) x y =
      if p = 0 then e * (sphere R n m).delta x y else 0 := by
  have ht : (if p = 0 then e * (sphere R n m).delta x y else 0) =
      (if p = 0 then e else 0) * ∑ α, vector hR hn α x * vector hR hn α y := by
    rw [complete]
    split <;> ring
  rw [ht]
  unfold green
  rw [spectral_op]
  simp only [spectral, mul_sum, ← sum_add_distrib, ← sum_sub_distrib,
    Int.cast_add, Int.cast_sub, Int.cast_one, add_mul, sub_mul, one_mul]
  apply sum_congr rfl
  intro α _
  linear_combination vector hR hn α x * vector hR hn α y *
    line_impulse he (frequency_pos hR hn α) p

theorem green_equation (he : 0 < e) (p : ℤ) (x y : Sites n m) :
    (sphere R n m).op (green hR hn e p x) y +
      (2 * green hR hn e p x y - green hR hn e (p+1) x y -
        green hR hn e (p-1) x y) / e^2 =
      if p = 0 then (sphere R n m).delta x y / e else 0 := by
  have h := impulse hR hn he p x y
  by_cases hp : p = 0 <;> simp only [hp, ite_true, ite_false] at h ⊢ <;>
    field_simp <;> linarith

theorem summable_line {ω : ℝ} (he : 0 < e) (hw : 0 < ω) :
    Summable (fun p : ℤ => line e ω (p * e)) := by
  simpa only [zero_add, line] using
    (hasSum_images (amplitude e ω) (eta_pos he hw) he (Set.left_mem_Icc.mpr he.le)).summable

theorem summable_green (he : 0 < e) (x y : Sites n m) :
    Summable (fun p : ℤ => green hR hn e p x y) := by
  unfold green spectral
  exact summable_sum fun α _ =>
    ((summable_line he (frequency_pos hR hn α)).mul_right _).mul_right _

theorem summable_cube (he : 0 < e) (x y : Sites n m) :
    Summable (fun p : ℤ => green hR hn e p x y ^ 3) := by
  let f := fun p => ‖green hR hn e p x y‖
  have hs : Summable f := (summable_green hR hn he x y).norm
  refine (hs.mul_right ((∑' j, f j)^2)).of_norm_bounded (fun p => ?_)
  rw [norm_pow]
  change f p ^ 3 ≤ f p * _
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hs.le_tsum p (fun _ _ => norm_nonneg _)) 2)
    (norm_nonneg _)

/-- The angular multipliers are exactly the matrix entries in Longitude. -/
theorem spectral_modes (a : ℝ → ℝ) (i j : Fin n) (s t : ZMod m) :
    spectral hR hn a (i,s) (j,t) =
      ∑ k : ZMod m, (meridianData hR hn).entry (q k)
        (fun r => a ((bands hR hn r).freq (q k))) (probe R i) (probe R j) *
        (cas k s * cas k t) := by
  rw [spectral,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  rw [Meridian.entry,Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  simp only [frequency,vector,angular]
  rw [real_inner_comm (probe R j)]
  ring

theorem line_zero (e : ℝ) (i : Fin n) (s : ZMod m) :
    green hR hn e 0 (i,s) (i,s) =
      ∑ k ∈ basic m, (meridianData hR hn).entry (wave m k)
        (fun r => line e ((bands hR hn r).freq (wave m k)) 0) (probe R i) (probe R i) := by
  rw [green,spectral_modes, ← basic_sum]
  rw [cas_filter _ (by intro k; rw [q_neg])]
  simp only [sub_self, phase_zero, Complex.one_re, mul_one, Int.cast_zero, zero_mul,q]

end Ordered.RingModes
