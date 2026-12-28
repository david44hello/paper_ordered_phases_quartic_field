-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSlicesMask

/-! The masked profile at the ring times. Its steps, its total variation around the cycle and the mass of its strips do not depend on the radius. -/
@[expose] public section
noncomputable section
open Filter Set
namespace Ordered.Profile.Built.SlicesRamp
open Collars Pressure SlicesTime

variable {R b x : ℝ}

section Grid
variable {N : ℕ} [NeZero N] {ε : ℝ} (he : 0 < ε) (hp : N*ε = period R)
include he hp

theorem time_mem (u : ZMod N) : (u.val:ℝ)*ε ∈ Icc 0 (period R) := by
  refine ⟨by positivity,?_⟩
  rw [← hp]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ZMod.val_lt u).le) he.le

theorem time_next (u : ZMod N) {f : ℝ → ℝ} (hf : f 0 = f (period R)) :
    f ((u+1).val*ε) = f (u.val*ε+ε) ∧ (u.val:ℝ)*ε+ε ∈ Icc 0 (period R) := by
  have hv := ZMod.val_lt u
  have hm : (u.val:ℝ)*ε+ε ∈ Icc 0 (period R) := by
    refine ⟨by positivity,?_⟩
    rw [← hp,← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) he.le
  refine ⟨?_,hm⟩
  rw [ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod]
  by_cases h : u.val+1 < N
  · rw [Nat.mod_eq_of_lt h]; push_cast; ring_nf
  · have h1 : u.val+1 = N := by omega
    have h2 : (u.val:ℝ)*ε+ε = period R := by
      rw [← hp,← add_one_mul]
      congr 1
      exact_mod_cast h1
    rw [h1,Nat.mod_self,Nat.cast_zero,zero_mul,h2,hf]

omit hp in
/-- Grid points in one interval. -/
theorem count_one (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ u : ZMod N, ε*(if |(u.val:ℝ)*ε-a| ≤ c then (1:ℝ) else 0) ≤ 2*c+ε := by
  classical
  rw [← Finset.mul_sum,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,
    nsmul_eq_mul,mul_one]
  set S := Finset.univ.filter fun u : ZMod N => |(u.val:ℝ)*ε-a| ≤ c
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS]; simp; positivity
  let F := S.image ZMod.val
  have hF : F.Nonempty := hS.image _
  have hcard : F.card = S.card := Finset.card_image_of_injective _ (ZMod.val_injective N)
  obtain ⟨u,hu,eu⟩ := Finset.mem_image.mp (F.min'_mem hF)
  obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp (F.max'_mem hF)
  have h1 := abs_le.mp (Finset.mem_filter.mp hu).2
  have h2 := abs_le.mp (Finset.mem_filter.mp hv).2
  have hsub : F ⊆ Finset.Icc (F.min' hF) (F.max' hF) := fun k hk =>
    Finset.mem_Icc.mpr ⟨F.min'_le k hk,F.le_max' k hk⟩
  have h3 := Finset.card_le_card hsub
  rw [Nat.card_Icc,hcard,← eu,← ev] at h3
  have h4 := F.min'_le_max' hF
  rw [← eu,← ev] at h4
  have h5 : (S.card:ℝ) ≤ v.val+1-u.val := by
    have : S.card+u.val ≤ v.val+1 := by omega
    have : ((S.card+u.val:ℕ):ℝ) ≤ ((v.val+1:ℕ):ℝ) := Nat.cast_le.mpr this
    push_cast at this
    linarith
  calc _ ≤ ε*(v.val+1-u.val) := mul_le_mul_of_nonneg_left h5 he.le
    _ ≤ _ := by nlinarith [h1.1,h2.2]

omit hp in
theorem count_gap {c : ℝ} (hc : 0 ≤ c) :
    ∑ u : ZMod N, ε*(if gap R (u.val*ε) ≤ c then (1:ℝ) else 0) ≤ 3*(2*c+ε) := by
  classical
  have h (a : ℝ) := count_one (N := N) he a hc
  have h1 := h 0
  have h2 := h (halfTime R)
  have h3 := h (period R)
  refine le_trans ?_ (show (∑ u : ZMod N, ε*(if |(u.val:ℝ)*ε-0| ≤ c then (1:ℝ) else 0)) +
    (∑ u : ZMod N, ε*(if |(u.val:ℝ)*ε-halfTime R| ≤ c then (1:ℝ) else 0)) +
    (∑ u : ZMod N, ε*(if |(u.val:ℝ)*ε-period R| ≤ c then (1:ℝ) else 0)) ≤ 3*(2*c+ε) by linarith)
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  have hn (q : Prop) [Decidable q] : 0 ≤ ε*(if q then (1:ℝ) else 0) := by positivity
  by_cases hg : gap R (u.val*ε) ≤ c
  · rw [ite_eq_left hg]
    rcases min_le_iff.mp hg with k | k
    · rw [ite_eq_left (show |(u.val:ℝ)*ε-0| ≤ c by rwa [sub_zero])]
      linarith [hn (|(u.val:ℝ)*ε-halfTime R| ≤ c),hn (|(u.val:ℝ)*ε-period R| ≤ c)]
    · rcases min_le_iff.mp k with k | k
      · rw [ite_eq_left k]
        linarith [hn (|(u.val:ℝ)*ε-0| ≤ c),hn (|(u.val:ℝ)*ε-period R| ≤ c)]
      · rw [ite_eq_left k]
        linarith [hn (|(u.val:ℝ)*ε-0| ≤ c),hn (|(u.val:ℝ)*ε-halfTime R| ≤ c)]
  · rw [ite_eq_right hg]
    have := hn (|(u.val:ℝ)*ε-0| ≤ c)
    have := hn (|(u.val:ℝ)*ε-halfTime R| ≤ c)
    have := hn (|(u.val:ℝ)*ε-period R| ≤ c)
    linarith

/-- The masked profile as a function on the cycle. -/
def masked (R : ℝ) (hb : 0 < b) (x ε : ℝ) (u : ZMod N) := (ramp R hb).patch x (u.val*ε)

/-- One step, with the mask only where its derivative can be nonzero. -/
theorem masked_step (hR : 0 < R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5) (u : ZMod N) :
    |masked R hb x ε (u+1) - masked R hb x ε u| ≤
      5/R*ε + 4/b*(ε*(if gap R (u.val*ε) ≤ 2*b+ε then 1 else 0)) := by
  classical
  let U := ramp R hb
  have hends : U.patch x 0 = U.patch x (period R) := by
    unfold Mask.patch
    rw [(mask_ends hb).1,(mask_ends hb).2,profile_ends]
  obtain ⟨hn,hm⟩ := time_next he hp u hends
  have h0 := time_mem he hp u
  unfold masked
  rw [hn]
  set t := (u.val:ℝ)*ε
  have hd : U.patch x (t+ε) - U.patch x t = (profile R (t+ε)-profile R t)*(1-U.χ (t+ε)) +
      (U.χ (t+ε)-U.χ t)*(x-profile R t) := by unfold Mask.patch; ring
  have h1 := profile_step hR hm h0
  rw [add_sub_cancel_left,abs_of_pos he] at h1
  have h2 : |1-U.χ (t+ε)| ≤ 1 := by
    have := U.range (t+ε)
    rw [abs_of_nonneg (by linarith [this.2])]
    linarith [this.1]
  have h3 : |x-profile R t| ≤ 4 := by
    have := profile_mem hR h0
    rw [abs_le]
    constructor <;> linarith [this.1,this.2,hx.1,hx.2]
  have h4 : |U.χ (t+ε)-U.χ t| ≤ 1/b*(ε*(if gap R t ≤ 2*b+ε then 1 else 0)) := by
    by_cases hg : gap R t ≤ 2*b+ε
    · rw [ite_eq_left hg]
      have := mask_step (R := R) hb (t+ε) t
      rw [add_sub_cancel_left,abs_of_pos he] at this
      exact this.trans_eq (by ring)
    · rw [ite_eq_right hg]
      have hs := (abs_le.mp (gap_step R (t+ε) t)).1
      rw [add_sub_cancel_left,abs_of_pos he] at hs
      push Not at hg
      rw [show U.χ (t+ε) = 1 from mask_one hb (by linarith),
        show U.χ t = 1 from mask_one hb (by linarith)]
      simp
  rw [hd]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h5 : |profile R (t+ε)-profile R t| * |1-U.χ (t+ε)| ≤ 5/R*ε*1 :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h6 := mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
  calc _ ≤ 5/R*ε*1 + 1/b*(ε*(if gap R t ≤ 2*b+ε then 1 else 0))*4 := add_le_add h5 h6
    _ = _ := by ring

theorem masked_uniform (hR : 5 ≤ R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5) (u : ZMod N) :
    |masked R hb x ε (u+1) - masked R hb x ε u| ≤ (1+4/b)*ε := by
  classical
  refine (masked_step he hp (by linarith) hb hx u).trans ?_
  have h1 : 5/R ≤ 1 := (div_le_one (by linarith)).mpr hR
  have h2 : ε*(if gap R (u.val*ε) ≤ 2*b+ε then (1:ℝ) else 0) ≤ ε :=
    mul_le_of_le_one_right he.le (by split_ifs <;> norm_num)
  have h3 : 0 ≤ 4/b := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3,mul_le_mul_of_nonneg_right h1 he.le]

theorem masked_variation (hR : 0 < R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5) (h1 : ε ≤ 1) :
    variation (masked (N := N) R hb x ε) ≤ 68+36/b := by
  classical
  refine (Finset.sum_le_sum fun u _ => masked_step he hp hR hb hx u).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    ← Finset.mul_sum]
  have h2 := count_gap (N := N) (R := R) he (show 0 ≤ 2*b+ε by positivity)
  have h3 : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num),show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have h4 : (N:ℝ)*(5/R*ε) = 10*Real.log 5 := by
    calc _ = 5/R*(N*ε) := by ring
      _ = _ := by rw [hp]; unfold period halfTime; field_simp; ring
  rw [h4]
  have h5 : 4/b*(∑ u : ZMod N, ε*(if gap R (u.val*ε) ≤ 2*b+ε then (1:ℝ) else 0)) ≤
      4/b*(3*(2*(2*b+ε)+ε)) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h6 : 4/b*(3*(2*(2*b+ε)+ε)) ≤ 48+36/b := by
    have : 4/b*(3*(2*(2*b+ε)+ε)) = 48+36/b*ε := by field_simp; ring
    rw [this]
    have : 36/b*ε ≤ 36/b*1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  linarith

end Grid

end Ordered.Profile.Built.SlicesRamp
end
