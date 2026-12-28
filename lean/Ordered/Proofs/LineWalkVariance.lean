-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineWalkSummation
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section
noncomputable section

namespace Ordered.LineWalk

open Filter Topology Finset Real

/-! ## Exact physical displacement moment

The upper bound from tightness, the initial rates to ±1, and variance
additivity under the convolution semigroup determine the second moment
without an assumption on decay of fourth moments.
-/

variable {ε s t : ℝ}

def prob (ε s : ℝ) (m : ℤ) := ε * heat ε s m

def square (ε : ℝ) (m : ℤ) := ((m:ℝ) * ε)^2

def moment (ε s : ℝ) := ∑' m, square ε m * prob ε s m

theorem prob_nonneg (he : 0 < ε) (hs : 0 ≤ s) : 0 ≤ prob ε s :=
  fun m => mul_nonneg he.le (nonneg he hs m)

theorem prob_sum (he : 0 < ε) (hs : 0 ≤ s) : HasSum (prob ε s) 1 := by
  simpa only [prob, mul_inv_cancel₀ he.ne'] using! (mass he hs).mul_left ε

theorem moment_series (he : 0 < ε) (hs : 0 ≤ s) :
    HasSum (fun m => square ε m * prob ε s m) (moment ε s) := by
  have h : Summable (fun m => square ε m * prob ε s m) :=
    ((second_moment he hs).1.mul_left ε).congr (fun m => by
      unfold square prob
      ring)
  exact h.hasSum

theorem moment_formula (ε s : ℝ) :
    moment ε s = ε * ∑' m : ℤ, ((m:ℝ)*ε)^2 * heat ε s m := by
  rw [moment, ← tsum_mul_left]
  exact tsum_congr fun _ => by unfold square prob; ring

theorem prob_convolution (he : 0 < ε) (hs : 0 ≤ s) (ht : 0 ≤ t) (m : ℤ) :
    HasSum (fun j => prob ε s j * prob ε t (m-j)) (prob ε (s+t) m) :=
  ((semigroup he hs ht m).mul_left ε).congr_fun (fun j => by unfold prob; ring)

private def split : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1+p.2,p.1)
  invFun p := (p.2,p.1-p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private theorem mixed (he : 0 < ε) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasSum (fun p : ℤ × ℤ => square ε (p.1+p.2) * (prob ε s p.1 * prob ε t p.2))
      (moment ε (s+t)) := by
  let f (p : ℤ × ℤ) := square ε p.1 * (prob ε s p.2 * prob ε t (p.1 - p.2))
  have hh (i : ℤ) : HasSum (fun j => f (i,j)) (square ε i * prob ε (s+t) i) :=
    (prob_convolution he hs ht i).mul_left _
  have h₀ : 0 ≤ f := fun p =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (prob_nonneg he hs _) (prob_nonneg he ht _))
  have hsum : Summable f := (summable_prod_of_nonneg h₀).mpr
    ⟨fun i => (hh i).summable,by
      simp_rw [(hh _).tsum_eq]
      exact (moment_series he (add_nonneg hs ht)).summable⟩
  have hval : HasSum f (moment ε (s+t)) := by
    have heq := hsum.tsum_prod
    simp_rw [(hh _).tsum_eq] at heq
    rw [moment, ← heq]
    exact hsum.hasSum
  refine (split.hasSum_iff.mpr hval).congr_fun fun p => ?_
  simp [split,f]

private theorem prod_sum {a b : ℤ → ℝ} {A B : ℝ}
    (ha : HasSum a A) (hb : HasSum b B) (h₁ : 0 ≤ a) (h₂ : 0 ≤ b) :
    HasSum (fun p : ℤ × ℤ => a p.1 * b p.2) (A*B) := by
  have hs := ha.summable.mul_of_nonneg hb.summable h₁ h₂
  have he := hs.tsum_prod
  simp_rw [tsum_mul_left,hb.tsum_eq,tsum_mul_right,ha.tsum_eq] at he
  exact he ▸ hs.hasSum

theorem moment_add (he : 0 < ε) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    moment ε (s+t) = moment ε s + moment ε t := by
  have hm := mixed he hs ht
  have hm' := ((Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)).hasSum_iff.mpr hm
  have h₁ := prod_sum (moment_series he hs) (prob_sum he ht)
    (fun _ => mul_nonneg (sq_nonneg _) (prob_nonneg he hs _)) (prob_nonneg he ht)
  have h₂ := prod_sum (prob_sum he hs) (moment_series he ht)
    (prob_nonneg he hs) (fun _ => mul_nonneg (sq_nonneg _) (prob_nonneg he ht _))
  have heq := (hm.add hm').unique (((h₁.add h₂).mul_left 2).congr_fun (g := _) (by
    rintro ⟨i,j⟩
    simp [square,prob,even he ht]
    ring))
  linarith

theorem moment_nat (he : 0 < ε) (hs : 0 ≤ s) (n : ℕ) :
    moment ε (n * s) = n * moment ε s := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    have h := moment_add he (show (0:ℝ) ≤ 0 from le_rfl) (show (0:ℝ) ≤ 0 from le_rfl)
    rw [zero_add] at h
    linarith
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, moment_add he (by positivity) hs, ih]
    ring

theorem moment_lower (he : 0 < ε) (hs : 0 ≤ s) :
    2 * ε^3 * heat ε s 1 ≤ moment ε s := by
  have hl := sum_le_hasSum (s := ({1,-1}:Finset ℤ))
    (fun j _ => mul_nonneg (sq_nonneg _) (prob_nonneg he hs j)) (moment_series he hs)
  rw [sum_pair (by decide : (1:ℤ) ≠ -1)] at hl
  simp only [prob,even he hs,Int.cast_neg,Int.cast_one] at hl
  linarith

private theorem initial_rate (he : 0 < ε) :
    Tendsto (fun u => heat ε u 1 / u) (𝓝[>] (0:ℝ)) (𝓝 (ε⁻¹ / ε^2)) := by
  have h := (initial_deriv he 1).mono (Set.Ioi_subset_Ici_self (a := (0:ℝ)))
  have hu := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Set.Ioi (0:ℝ))).mp h
  have h₁ := hu.congr (f₂ := fun u => heat ε u 1 / u)
    (fun u => by simp [slope_def_field, heat_zero he])
  simpa [diffusion,heat_zero he] using! h₁

/-- The variance of the normalized line walk is exactly twice heat time. -/
theorem moment_exact (he : 0 < ε) (hs : 0 < s) : moment ε s = 2*s := by
  refine le_antisymm ((moment_formula ε s).trans_le (second_moment he hs.le).2) ?_
  have ht : Tendsto (fun n : ℕ => s / (n:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hs (Nat.cast_pos.mpr hn)
  have hlim := ((initial_rate he).comp ht).const_mul (2*ε^3*s)
  rw [show 2*ε^3*s * (ε⁻¹ / ε^2) = 2*s by field_simp] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hu := div_pos hs hn'
  have hb := mul_le_mul_of_nonneg_left (moment_lower he hu.le) hn'.le
  rw [← moment_nat he hu.le, mul_div_cancel₀ _ hn'.ne'] at hb
  apply le_trans _ hb
  change 2 * ε ^ 3 * s * (heat ε (s/n) 1 / (s/n)) ≤ _
  exact le_of_eq (by field_simp)

theorem second_moment_exact (he : 0 < ε) (hs : 0 < s) :
    ε * (∑' n : ℤ, ((n:ℝ)*ε)^2 * heat ε s n) = 2*s :=
  (moment_formula ε s).symm.trans (moment_exact he hs)

end Ordered.LineWalk
