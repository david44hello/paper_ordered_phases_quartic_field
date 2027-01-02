-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatDrift

/-!
# Heat cutoffs for the weighted cube rows
Differentiate the
tail resolvent cubed. Compare the resulting row with a scalar primitive
to bound the loss from a positive heat cutoff without a diagonal integral.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology Ordered.Thermal

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} [Fintype ι] {G : Mesh ι} {A : ℝ}

def cut (G : Mesh ι) (s : ℝ) := tailResolvent G.kernel 1 s

theorem cut_zero (G : Mesh ι) : G.cut 0 = freeResolvent G.kernel 1 := rfl

section

variable [DecidableEq ι] (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A)

include hp

/-- This identifies the scale covariance of Charts with the mass-one
integral of the same heat kernel used in Thermal. -/
theorem Valid.free_eq (h : G.Valid) : freeResolvent G.kernel 1 = h.C := by
  funext i j
  have he : G.op (fun k => freeResolvent G.kernel 1 k j) = G.delta j := by
    funext k
    have h1 := freeResolvent_eq hp zero_lt_one k j
    rw [G.matrix_action, one_mul, add_comm] at h1
    change freeResolvent G.kernel 1 k j + G.lap (fun x => freeResolvent G.kernel 1 x j) k = _
    rw [h1, delta]
    by_cases he : k = j <;> simp [he]
  exact congrFun (h.injective (he.trans (h.solve _).symm)) i

theorem cut_nonneg {s : ℝ} (hs : 0 ≤ s) (i j : ι) :
    0 ≤ G.cut s i j := tailResolvent_nonneg hp hs i j

theorem cut_le {s : ℝ} (hs : 0 ≤ s) (i j : ι) :
    G.cut s i j ≤ freeResolvent G.kernel 1 i j := by
  rw [cut, tailResolvent_eq_sub hp zero_lt_one hs, sub_le_self_iff]
  exact intervalIntegral.integral_nonneg hs fun t ht =>
    mul_nonneg (exp_pos _).le (hp.nonneg t ht.1 i j)

theorem cut_bound {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (i j : ι) :
    G.cut s i j ≤ 3*A / sqrt s := by
  have hh := tailResolvent_le_heat hp (v := 1) le_rfl hs i j
  have hl : 1 ≤ (sqrt s)⁻¹ := (one_le_inv₀ (sqrt_pos.mpr hs)).mpr (by simpa using sqrt_le_sqrt hs1)
  refine hh.trans ?_
  rw [div_eq_mul_inv (3 * A)]
  linarith [mul_le_mul_of_nonneg_left hl hp.hA₀.le]

theorem cut_continuous (i j : ι) :
    ContinuousOn (fun t => G.cut t i j) (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with he | hs
  · subst t
    exact continuousWithinAt_tailResolvent_zero hp zero_lt_one i j
  · exact (hasDerivAt_tailResolvent hp zero_lt_one hs i j).continuousAt.continuousWithinAt

end

def cubeLoss (G : Mesh ι) (b : ι → ℝ) (i : ι) (s : ℝ) :=
  ∑ j, G.w j * |b j| * (G.cut 0 i j ^ 3 - G.cut s i j ^ 3)

def cubeRate (G : Mesh ι) (b : ι → ℝ) (i : ι) (s : ℝ) :=
  ∑ j, G.w j * |b j| * (3 * (exp (-1*s) * G.kernel s i j) * G.cut s i j ^ 2)

section

variable [DecidableEq ι] (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A)

include hp

theorem Valid.loss_eq (h : G.Valid) (b : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    (∑ j, |G.w j * b j * (h.C i j ^ 3 - G.cut s i j ^ 3)|) = G.cubeLoss b i s := by
  rw [cubeLoss, cut_zero, ← h.free_eq hp]
  apply Finset.sum_congr rfl
  intro j _
  have hn := sub_nonneg.mpr (pow_le_pow_left₀ (cut_nonneg hp hs i j) (cut_le hp hs i j) 3)
  rw [abs_mul, abs_mul, abs_of_pos (h.pos _), abs_of_nonneg hn]

theorem loss_continuous (b : ι → ℝ) (i : ι) : ContinuousOn (G.cubeLoss b i) (Ici 0) := by
  unfold cubeLoss
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
    (continuousOn_const.sub ((cut_continuous hp i j).pow 3))

theorem loss_deriv (b : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (G.cubeLoss b i) (G.cubeRate b i s) s := by
  unfold cubeLoss cubeRate
  apply HasDerivAt.fun_sum
  intro j _
  have hd : HasDerivAt (fun t => G.cut t i j) (-(exp (-1*s) * G.kernel s i j)) s :=
    hasDerivAt_tailResolvent hp zero_lt_one hs i j
  convert ((((hd.pow 3).const_sub (G.cut 0 i j ^ 3))).const_mul (G.w j * |b j|)) using 1
  ring

theorem rate_bound (b : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    G.cubeRate b i s ≤ (27*A^2/s) * kAct G.w (G.kernel s) (fun j => |b j|) i := by
  rw [cubeRate, kAct, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hk := hp.nonneg s hs.le i j
  have hw := hp.hω j
  have ht : exp (-1*s) * G.cut s i j ^ 2 ≤ 9 * A^2 / s := by
    have he : exp (-1*s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    refine (mul_le_of_le_one_left (sq_nonneg _) he).trans ?_
    refine (pow_le_pow_left₀ (cut_nonneg hp hs.le i j) (cut_bound hp hs hs1 i j) 2).trans_eq ?_
    rw [div_pow, sq_sqrt hs.le]; ring
  calc
    _ = 3 * (G.w j * |b j| * G.kernel s i j) * (exp (-1*s) * G.cut s i j ^ 2) := by ring
    _ ≤ 3 * (G.w j * |b j| * G.kernel s i j) * (9 * A^2 / s) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

/-- Compare to any scalar majorant vanishing at zero. No derivative at
the singular endpoint is used. -/
theorem loss_bound (b : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (F d : ℝ → ℝ) (hz : F 0 = 0) (hc : ContinuousOn F (Icc 0 s))
    (hd : ∀ t ∈ Ioo 0 s, HasDerivAt F (d t) t)
    (hu : ∀ t ∈ Ioo 0 s,
      27*A^2/t * kAct G.w (G.kernel t) (fun j => |b j|) i ≤ d t) :
    G.cubeLoss b i s ≤ F s := by
  have hm := hc.sub ((loss_continuous hp b i).mono Icc_subset_Ici_self)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (F - G.cubeLoss b i)
    (fun t => d t - G.cubeRate b i t) hs hm
    (fun t ht => (hd t ht).sub (loss_deriv hp b i ht.1))
  have hn := (rate_bound hp b i ht.1 (ht.2.le.trans hs1)).trans (hu t ht)
  have h0 : G.cubeLoss b i 0 = 0 := by simp [cubeLoss]
  rw [Pi.sub_apply, Pi.sub_apply, hz, h0, sub_zero, sub_zero, sub_zero,
    eq_div_iff hs.ne'] at he
  linarith [mul_nonneg (sub_nonneg.mpr hn) hs.le]

theorem Valid.sqrt_tail (h : G.Valid) (b : ι → ℝ) (i : ι)
    {M : ℝ} (hm : ∀ t > 0, kAct G.w (G.kernel t) (fun j => |b j|) i ≤ M * sqrt t)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∑ j, |G.w j * b j * (h.C i j ^ 3 - G.cut s i j ^ 3)| ≤ 54*A^2*M * sqrt s := by
  rw [h.loss_eq hp b i hs.le]
  refine loss_bound hp b i hs hs1 (fun t => 54*A^2*M * sqrt t)
    (fun t => 54*A^2*M * (1/(2*sqrt t))) (by simp) (by fun_prop) ?_ ?_
  · intro t ht
    exact (hasDerivAt_sqrt ht.1.ne').const_mul _
  · intro t ht
    have ht0 := ht.1
    have hsq := sqrt_pos.mpr ht0
    refine (mul_le_mul_of_nonneg_left (hm t ht0) (by positivity : 0 ≤ 27*A^2/t)).trans_eq ?_
    field_simp
    rw [sq_sqrt ht0.le]
    ring

theorem Valid.linear_tail (h : G.Valid) (b : ι → ℝ) (i : ι)
    {M : ℝ} (hm : ∀ t > 0, kAct G.w (G.kernel t) (fun j => |b j|) i ≤ M * t)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∑ j, |G.w j * b j * (h.C i j ^ 3 - G.cut s i j ^ 3)| ≤ 27*A^2*M * s := by
  rw [h.loss_eq hp b i hs.le]
  refine loss_bound hp b i hs hs1 (fun t => 27*A^2*M * t)
    (fun _ => 27*A^2*M) (by simp) (by fun_prop) ?_ ?_
  · intro t _
    simpa using (hasDerivAt_id' t).const_mul (27*A^2*M)
  · intro t ht
    have ht0 := ht.1
    refine (mul_le_mul_of_nonneg_left (hm t ht0) (by positivity : 0 ≤ 27*A^2/t)).trans_eq ?_
    field_simp

end

end Mesh

end Ordered.Charts
