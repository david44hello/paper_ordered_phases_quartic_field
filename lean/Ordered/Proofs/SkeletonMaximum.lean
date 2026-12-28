-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonMassOp

/-!
# Comparison on the orthant of increasing site masses

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

namespace Gas

variable {ι : Type} [Fintype ι]

/-- Boundedness is on every forward orthant separately. -/
structure Tame (f : (ι → ℝ) → ℝ) : Prop where
  cont : ∀ r, ContinuousOn f (Ici r)
  bound : ∀ r, ∃ b : ℝ, 0 ≤ b ∧ ∀ m ≥ r, |f m| ≤ b

namespace Tame

variable {f g : (ι → ℝ) → ℝ}

omit [Fintype ι]

theorem const (a : ℝ) : Tame (fun _ : ι → ℝ => a) :=
  ⟨fun _ => continuousOn_const,fun _ => ⟨|a|,abs_nonneg _,fun _ _ => le_rfl⟩⟩

theorem add (hf : Tame f) (hg : Tame g) : Tame (fun m => f m + g m) := by
  refine ⟨fun r => (hf.cont r).add (hg.cont r),fun r => ?_⟩
  obtain ⟨a,ha,h₁⟩ := hf.bound r
  obtain ⟨b,hb,h₂⟩ := hg.bound r
  exact ⟨a+b,add_nonneg ha hb,fun m hm =>
    (abs_add_le _ _).trans (add_le_add (h₁ m hm) (h₂ m hm))⟩

theorem sub (hf : Tame f) (hg : Tame g) : Tame (fun m => f m - g m) := by
  refine ⟨fun r => (hf.cont r).sub (hg.cont r),fun r => ?_⟩
  obtain ⟨a,ha,h₁⟩ := hf.bound r
  obtain ⟨b,hb,h₂⟩ := hg.bound r
  exact ⟨a+b,add_nonneg ha hb,fun m hm =>
    (abs_sub _ _).trans (add_le_add (h₁ m hm) (h₂ m hm))⟩

theorem mul (hf : Tame f) (hg : Tame g) : Tame (fun m => f m * g m) := by
  refine ⟨fun r => (hf.cont r).mul (hg.cont r),fun r => ?_⟩
  obtain ⟨a,ha,h₁⟩ := hf.bound r
  obtain ⟨b,hb,h₂⟩ := hg.bound r
  refine ⟨a*b,mul_nonneg ha hb,fun m hm => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h₁ m hm) (h₂ m hm) (abs_nonneg _) ha

theorem pow (hf : Tame f) (n : ℕ) : Tame (fun m => f m ^ n) := by
  refine ⟨fun r => (hf.cont r).pow n,fun r => ?_⟩
  obtain ⟨a,ha,h₁⟩ := hf.bound r
  exact ⟨a^n,pow_nonneg ha n,fun m hm => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h₁ m hm) n⟩

theorem sum {κ : Type*} [Fintype κ] {f : κ → (ι → ℝ) → ℝ} (h : ∀ j, Tame (f j)) :
    Tame (fun m => ∑ j, f j m) := by
  refine ⟨fun r => continuousOn_finsetSum _ (fun j _ => (h j).cont r),fun r => ?_⟩
  choose b hb ht using fun j => (h j).bound r
  exact ⟨∑ j, b j, Finset.sum_nonneg fun j _ => hb j,fun m hm =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ht j m hm)⟩

variable [Fintype ι]

theorem uniform {F : (ι → ℝ) → ι → ℝ} (h : ∀ i, Tame (fun m => F m i)) (r : ι → ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ m ≥ r, ∀ i, |F m i| ≤ b := by
  choose a ha h' using fun i => (h i).bound r
  exact ⟨∑ i, a i,Finset.sum_nonneg fun i _ => ha i,fun m hm i =>
    (h' i m hm).trans (Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ _))⟩

end Tame

theorem tame_G (A : Gas ι) (i j : ι) : Tame (fun m => A.G m i j) := by
  refine ⟨fun r => A.E_cont r ((Obs.coord _).mul (Obs.coord _)),fun r => ?_⟩
  obtain ⟨B,hB,h⟩ := A.bounds r
  exact ⟨B,zero_le_one.trans hB,fun m hm => by
    rw [abs_of_nonneg (A.positive _ _ _)]; exact (h _ hm).1 i j⟩

theorem tame_H (A : Gas ι) (i j k l : ι) : Tame (fun m => A.H m i j k l) := by
  refine ⟨fun r => A.E_cont r (Obs.quad ..),fun r => ?_⟩
  obtain ⟨B,hB,h⟩ := A.bounds r
  exact ⟨B,zero_le_one.trans hB,fun m hm => (h m hm).2 i j k l⟩

def penalty (r m : ι → ℝ) := ∑ j, (m j-r j)

theorem penalty_nonneg {r m : ι → ℝ} (h : r ≤ m) : 0 ≤ penalty r m :=
  Finset.sum_nonneg fun j _ => sub_nonneg.mpr (h j)

/-- Linear penalization forces a minimum on a compact order interval,
since the quotient is bounded. -/
theorem minimum (r : ι → ℝ) (x : ι) {F : (ι → ℝ) → ι → ℝ}
    (hc : ∀ i, ContinuousOn (fun m => F m i) (Ici r))
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ m ≥ r, ∀ i, |F m i| ≤ b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m ≥ r, ∃ i, ∀ n ≥ r, ∀ j,
      F m i + δ*penalty r m ≤ F n j + δ*penalty r n := by
  classical
  let R := fun j => r j + 2*b/δ
  let g := fun i m => F m i + δ*penalty r m
  have hr : r ≤ R := fun i => le_add_of_nonneg_right (by positivity)
  have hg (i) : ContinuousOn (g i) (Icc r R) :=
    ((hc i).mono Icc_subset_Ici_self).add (by unfold penalty; fun_prop)
  choose z hz ht using fun i => (isCompact_Icc (a := r) (b := R)).exists_isMinOn
    ⟨r,left_mem_Icc.mpr hr⟩ (hg i)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => g j (z j))
    ⟨x,Finset.mem_univ _⟩
  have hh (n) (hn : n ∈ Icc r R) (j) : g i (z i) ≤ g j n :=
    (hi j (Finset.mem_univ _)).trans (ht j hn)
  refine ⟨z i,(hz i).1,i,fun n hn j => ?_⟩
  by_cases he : n ≤ R
  · exact hh n ⟨hn,he⟩ j
  apply (hh r (left_mem_Icc.mpr hr) x).trans
  have hne : ∃ j, R j < n j := by
    by_contra! hbad
    exact he hbad
  obtain ⟨k,hk⟩ := hne
  have hk' : 2*b/δ ≤ penalty r n := by
    refine le_trans (b := n k-r k) ?_ (Finset.single_le_sum
      (f := fun j => n j-r j) (fun j _ => sub_nonneg.mpr (hn j)) (Finset.mem_univ k))
    unfold R at hk
    linarith
  have h0 : penalty r r = 0 := by simp [penalty]
  unfold g
  rw [h0]
  linarith [(div_le_iff₀ hδ).mp hk',(abs_le.mp (h n hn j)).1,(abs_le.mp (h r le_rfl x)).2]

variable [DecidableEq ι]

theorem penalty_shift (r m : ι → ℝ) (i : ι) (t : ℝ) :
    penalty r (m+t • dir i) = penalty r m + t := by
  unfold penalty
  have he (j : ι) : (m+t • dir i) j-r j = (m j-r j) + if i = j then t else 0 := by
    by_cases h : i = j <;> simp [dir,h]
    ring
  simp_rw [he,Finset.sum_add_distrib]
  simp

theorem right_deriv {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (h : ∀ t, 0 < t → f 0 ≤ f t) : 0 ≤ d := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr (h t ht))

end Gas

namespace Gas

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Gas ι)

/-- Compare a bounded field to a strictly positive supersolution.
A is not assumed to have a positive bare mass matrix. -/
theorem maximum {F B : (ι → ℝ) → ι → ℝ}
    (hf : ∀ i, Tame (fun m => F m i)) (hb : ∀ i, Tame (fun m => B m i))
    (hp : ∀ m i, 1 ≤ B m i) (r : ι → ℝ)
    (he : ∀ m ≥ r, ∀ i, ∃ a, 0 ≤ a ∧ A.Eval m i F a)
    (ht : ∀ m ≥ r, ∀ i, ∃ b, 1 ≤ b ∧ A.Eval m i B b)
    (x : ι) : 0 ≤ F r x := by
  by_contra! hx
  let f := fun m i => F m i / B m i
  have hpos m i := zero_lt_one.trans_le (hp m i)
  have hneg : f r x < 0 := div_neg_of_neg_of_pos hx (hpos _ _)
  have hcont (i) : ContinuousOn (fun m => f m i) (Ici r) :=
    ((hf i).cont r).div ((hb i).cont r) (fun _ _ => (hpos _ _).ne')
  obtain ⟨c,hc,hc'⟩ := Tame.uniform (F := F) hf r
  have hf' (m) (hm : r ≤ m) (i) : |f m i| ≤ c := by
    unfold f
    rw [abs_div,abs_of_pos (hpos _ _)]
    exact (div_le_self (abs_nonneg _) (hp m i)).trans (hc' m hm i)
  obtain ⟨d,hd,hd'⟩ := Tame.uniform (F := fun m i => 8*A.l i*B m i)
    (fun i => (Tame.const _).mul (hb i)) r
  let δ := -f r x/(d+1)
  have hδ : 0 < δ := div_pos (neg_pos.mpr hneg) (by positivity)
  obtain ⟨m,hm,i,hmin⟩ := minimum r x hcont hc hf' hδ
  let q := f m i
  have hq : q ≤ f r x := by
    have h := hmin r le_rfl x
    rw [show penalty r r = 0 by simp [penalty]] at h
    unfold q
    linarith [mul_nonneg hδ.le (penalty_nonneg hm)]
  have hi : F m i = q*B m i := (div_mul_cancel₀ _ (hpos _ _).ne').symm
  have hrow : q * ∑ j, A.J i j * B m j ≤ ∑ j, A.J i j * F m j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (hpos m j)).mp ?_) (A.fer i j)
    exact le_of_add_le_add_right (hmin m hm j)
  obtain ⟨a,ha,D,hD,h₁⟩ := he m hm i
  obtain ⟨b,hb₁,E,hE,h₂⟩ := ht m hm i
  have hder : 0 ≤ D - (q*E - δ*B m i) := by
    let u := fun t : ℝ => F (m+t • dir i) i - (q-δ*t)*B (m+t • dir i) i
    have hu : HasDerivAt u (D - (q*E - δ*B m i)) 0 := by
      have hq' : HasDerivAt (fun t : ℝ => q-δ*t) (-δ) 0 := by
        simpa using! (((hasDerivAt_id' (0:ℝ)).const_mul δ).const_sub q)
      have hh := hD.sub (hq'.mul hE)
      simp only [mul_zero,sub_zero,zero_smul,add_zero] at hh
      rw [show D - (q*E - δ*B m i) = D - (-δ * B m i + q * E) by ring]
      exact hh
    apply right_deriv hu
    intro t ht'
    have hmt : r ≤ m+t • dir i := hm.trans (le_add_of_nonneg_right (by
      intro j
      simp only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul,dir]
      split <;> simp [ht'.le]))
    have hn := hmin _ hmt i
    rw [penalty_shift] at hn
    have hs : q-δ*t ≤ f (m+t • dir i) i := by unfold q; linarith
    unfold u
    rw [mul_zero,sub_zero,zero_smul,add_zero,hi,sub_self,sub_nonneg]
    exact (le_div_iff₀ (hpos _ _)).mp hs
  have hforce := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (A.pos i).le) hder
  have hcoef : 8*A.l i*B m i ≤ d := (le_abs_self _).trans (hd' m hm i)
  have hsmall : δ*d + q < 0 := by
    have heq := (div_mul_cancel₀ (-f r x) (show d+1 ≠ 0 by positivity))
    change δ*(d+1) = -f r x at heq
    linarith
  rw [hi] at h₁
  have hqb : q*b ≤ q := by
    simpa using mul_le_mul_of_nonpos_left hb₁ (hq.trans hneg.le)
  linarith only [h₁,ha,congrArg (q * ·) h₂,hrow,hforce,hqb,hsmall,
    mul_le_mul_of_nonneg_left hcoef hδ.le]

def barrier (c : ℝ) (m : ι → ℝ) (i : ι) := 1 + c * ∑ j, A.G m i j

theorem barrier_eval (c : ℝ) (m : ι → ℝ) (i : ι) :
    A.Eval m i (A.barrier c) (m i + 4*A.l i*A.G m i i - (∑ j, A.J i j) + c) := by
  have hc : A.Eval m i (fun _ _ => 1) (m i + 4*A.l i*A.G m i i - (∑ j, A.J i j)) := by
    exact ⟨0,hasDerivAt_const _ _,by simp⟩
  have h := hc.add (Eval.scale c (Eval.sum
    (U := fun y u j => A.G u j y) (fun y => A.eval_G m i y)))
  simpa only [dir, Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_one] using! h

/-- The Green column sum plus a constant is a uniform positive
supersolution even for negative onsite masses. -/
theorem compare {F : (ι → ℝ) → ι → ℝ}
    (hf : ∀ i, Tame (fun m => F m i))
    (he : ∀ m i, ∃ a, 0 ≤ a ∧ A.Eval m i F a) (r : ι → ℝ) (x : ι) :
    0 ≤ F r x := by
  let g := fun i => |r i| + ∑ j, A.J i j
  let c := 1 + ∑ i, g i
  have hg (i) : 0 ≤ g i := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => A.fer _ _)
  have hc : 0 ≤ c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => hg _)
  refine A.maximum (B := A.barrier c) hf ?_ ?_ r (fun m _ => he m) ?_ x
  · exact fun i => (Tame.const _).add ((Tame.const _).mul
      (Tame.sum (f := fun j m => A.G m i j) (fun j => A.tame_G i j)))
  · exact fun m i => le_add_of_nonneg_right
      (mul_nonneg hc (Finset.sum_nonneg fun j _ => A.positive m i j))
  · intro m hm i
    refine ⟨_,?_,A.barrier_eval c m i⟩
    have h := Finset.single_le_sum (fun i _ => hg i) (Finset.mem_univ i)
    unfold c g at *
    linarith [neg_le_abs (r i),hm i,mul_nonneg (A.pos i).le (A.positive m i i)]

end Gas

end Ordered.Skeleton
