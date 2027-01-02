-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingRows
public import Ordered.Proofs.LatitudeGeoZoneCube

/-! Triangle row on the ring grids. The difference of the two triangles is bounded by products of the three edges with one power missing, uniformly in all counts. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Profile.Built.TriGrid
open Charts Charts.Physical

/-- Products of three squared edges with one power missing. -/
def missing (p q r : ℝ) : ℝ := p*q^2*r^2 + p^2*q*r^2 + p^2*q^2*r

theorem missing_nonneg {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 ≤ missing p q r := by
  unfold missing; positivity

theorem missing_mono {p q r p' q' r' : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h₁ : p ≤ p') (h₂ : q ≤ q') (h₃ : r ≤ r') : missing p q r ≤ missing p' q' r' := by
  have hp' := hp.trans h₁
  have hq' := hq.trans h₂
  have hr' := hr.trans h₃
  unfold missing
  gcongr

theorem missing_scale (t p q r : ℝ) : missing (t*p) (t*q) (t*r) = t^5*missing p q r := by
  unfold missing; ring

theorem edge_square {u c m : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (h : |u-c| ≤ m) :
    |u^2-c^2| ≤ (1+m)^2*(c+1) ∧ u^2 ≤ (1+m)^2*(c+1)^2 ∧ c^2 ≤ (1+m)^2*(c+1)^2 := by
  have hm : 0 ≤ m := (abs_nonneg _).trans h
  have h1 : u ≤ c+m := by linarith [(abs_le.mp h).2]
  have h2 : u ≤ (1+m)*(c+1) := by nlinarith
  refine ⟨?_,?_,?_⟩
  · rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (by linarith : 0 ≤ u+c)]
    refine (mul_le_mul h (by linarith : u+c ≤ 2*c+m) (by linarith) hm).trans ?_
    nlinarith [mul_nonneg hm hc,mul_nonneg hm hm]
  · rw [← mul_pow]
    exact pow_le_pow_left₀ hu h2 2
  · rw [← mul_pow]
    exact pow_le_pow_left₀ hc (by nlinarith) 2

/-- Three edges with bounded errors. -/
theorem edges_three {a b c A B C m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (h₁ : |a-A| ≤ m) (h₂ : |b-B| ≤ m) (h₃ : |c-C| ≤ m) :
    |a^2*b^2*c^2 - A^2*B^2*C^2| ≤ ((1+m)^2)^3*missing (A+1) (B+1) (C+1) := by
  obtain ⟨a₁,a₂,a₃⟩ := edge_square hA ha h₁
  obtain ⟨b₁,b₂,b₃⟩ := edge_square hB hb h₂
  obtain ⟨c₁,c₂,c₃⟩ := edge_square hC hc h₃
  let D := (1+m)^2
  have hD : 0 ≤ D := sq_nonneg _
  have e : a^2*b^2*c^2 - A^2*B^2*C^2 =
      (a^2-A^2)*(b^2*c^2) + A^2*((b^2-B^2)*c^2) + A^2*(B^2*(c^2-C^2)) := by ring
  have t₁ : |(a^2-A^2)*(b^2*c^2)| ≤ D*(A+1)*((D*(B+1)^2)*(D*(C+1)^2)) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ b^2*c^2)]
    exact mul_le_mul a₁ (mul_le_mul b₂ c₂ (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
  have t₂ : |A^2*((b^2-B^2)*c^2)| ≤ D*(A+1)^2*((D*(B+1))*(D*(C+1)^2)) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg A),abs_of_nonneg (sq_nonneg c)]
    exact mul_le_mul a₃ (mul_le_mul b₁ c₂ (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
  have t₃ : |A^2*(B^2*(c^2-C^2))| ≤ D*(A+1)^2*((D*(B+1)^2)*(D*(C+1))) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg A),abs_of_nonneg (sq_nonneg B)]
    exact mul_le_mul a₃ (mul_le_mul b₃ c₁ (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t₁ t₂) t₃).trans (le_of_eq ?_))
  unfold missing
  change _ = D^3*_
  ring

theorem square_series {a : ℤ → ℝ} {A : ℝ} (h0 : ∀ i, 0 ≤ a i) (hs : HasSum a A) :
    Summable (fun i => a i^2) ∧ ∑' i, a i^2 ≤ A^2 := by
  have hA (i) : a i ≤ A := le_hasSum hs i fun j _ => h0 j
  have hb (i) : a i^2 ≤ A*a i := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hA i) (h0 i)
  have h1 : Summable (fun i => a i^2) :=
    .of_nonneg_of_le (fun i => sq_nonneg _) hb (hs.summable.mul_left _)
  refine ⟨h1,(h1.tsum_le_tsum hb (hs.summable.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left,hs.tsum_eq,sq]

def triTerm (a b c : ℤ → ℝ) (l : ℤ × ℤ) : ℝ := a l.1^2*b (l.2-l.1)^2*c (-l.2)^2

/-- The triangle series against the product of the sums. -/
theorem tri_series {a b c : ℤ → ℝ} {A B C : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, 0 ≤ c i) (hA : HasSum a A) (hB : HasSum b B) (hC : HasSum c C) :
    Summable (triTerm a b c) ∧ 0 ≤ ∑' l, triTerm a b c l ∧ ∑' l, triTerm a b c l ≤ A^2*B^2*C^2 := by
  obtain ⟨sa,ta⟩ := square_series ha hA
  obtain ⟨sc,tc⟩ := square_series hc hC
  have sc' : Summable (fun i => c (-i)^2) := (Equiv.neg ℤ).summable_iff.mpr sc
  have tc' : ∑' i, c (-i)^2 = ∑' i, c i^2 := (Equiv.neg ℤ).tsum_eq (fun i => c i^2)
  have hp : Summable (fun l : ℤ × ℤ => a l.1^2*c (-l.2)^2) :=
    sa.mul_of_nonneg sc' (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have h0 (l) : 0 ≤ triTerm a b c l := by unfold triTerm; positivity
  have hle (l : ℤ × ℤ) : triTerm a b c l ≤ B^2*(a l.1^2*c (-l.2)^2) := by
    have := pow_le_pow_left₀ (hb (l.2-l.1)) (le_hasSum hB (l.2-l.1) fun j _ => hb j) 2
    unfold triTerm
    calc _ = b (l.2-l.1)^2*(a l.1^2*c (-l.2)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  have hs : Summable (triTerm a b c) := .of_nonneg_of_le h0 hle (hp.mul_left _)
  refine ⟨hs,tsum_nonneg h0,(hs.tsum_le_tsum hle (hp.mul_left _)).trans ?_⟩
  rw [tsum_mul_left,← sa.tsum_mul_tsum sc' hp,tc']
  have := mul_le_mul ta tc (tsum_nonneg fun _ => sq_nonneg _) (sq_nonneg A)
  calc _ ≤ B^2*(A^2*C^2) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
    _ = _ := by ring

/-- If the nearest images close up, only one power is lost. Otherwise one edge is bounded. -/
theorem tri_defect {a b c : ℤ → ℝ} {A B C J : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, 0 ≤ c i) (hA : HasSum a A) (hB : HasSum b B) (hC : HasSum c C) (hJ : 0 ≤ J)
    {i j k : ℤ} (ea : A - a i ≤ J) (eb : B - b j ≤ J) (ec : C - c k ≤ J)
    (h : i+j+k = 0 ∨ A ≤ 2*J ∨ B ≤ 2*J ∨ C ≤ 2*J) :
    |(∑' l, triTerm a b c l) - A^2*B^2*C^2| ≤ 2*J*missing A B C := by
  obtain ⟨hs,h0,h1⟩ := tri_series ha hb hc hA hB hC
  have hA0 := (ha i).trans (le_hasSum hA i fun l _ => ha l)
  have hB0 := (hb j).trans (le_hasSum hB j fun l _ => hb l)
  have hC0 := (hc k).trans (le_hasSum hC k fun l _ => hc l)
  have la := le_hasSum hA i fun l _ => ha l
  have lb := le_hasSum hB j fun l _ => hb l
  have lc := le_hasSum hC k fun l _ => hc l
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1)]
  have n₁ : 0 ≤ A*B^2*C^2 := by positivity
  have n₂ : 0 ≤ A^2*B*C^2 := by positivity
  have n₃ : 0 ≤ A^2*B^2*C := by positivity
  unfold missing
  rcases h with h | h | h | h
  · have ht := hs.le_tsum (i,i+j) fun l _ => by unfold triTerm; positivity
    have he : triTerm a b c (i,i+j) = a i^2*b j^2*c k^2 := by
      unfold triTerm
      rw [show i+j-i = j by ring,show -(i+j) = k by linarith]
    rw [he] at ht
    have sq (X x : ℝ) (hx : 0 ≤ x) (hl : x ≤ X) (hX : X-x ≤ J) : X^2-x^2 ≤ 2*J*X := by
      have : (X-x)*(X+x) ≤ J*(2*X) := mul_le_mul hX (by linarith) (by linarith) hJ
      linarith
    have s₁ := sq A _ (ha i) la ea
    have s₂ := sq B _ (hb j) lb eb
    have s₃ := sq C _ (hc k) lc ec
    have p₁ : a i^2 ≤ A^2 := pow_le_pow_left₀ (ha i) la 2
    have p₂ : b j^2 ≤ B^2 := pow_le_pow_left₀ (hb j) lb 2
    have q₁ : (A^2-a i^2)*(B^2*C^2) ≤ 2*J*A*(B^2*C^2) := mul_le_mul_of_nonneg_right s₁ (by positivity)
    have q₂ : a i^2*((B^2-b j^2)*C^2) ≤ A^2*(2*J*B*C^2) :=
      mul_le_mul p₁ (mul_le_mul_of_nonneg_right s₂ (sq_nonneg _))
        (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
    have q₃ : (a i^2*b j^2)*(C^2-c k^2) ≤ (A^2*B^2)*(2*J*C) :=
      mul_le_mul (mul_le_mul p₁ p₂ (sq_nonneg _) (sq_nonneg _)) s₃
        (by have := pow_le_pow_left₀ (hc k) lc 2; linarith) (by positivity)
    linarith
  · have : A*(A*B^2*C^2) ≤ 2*J*(A*B^2*C^2) := mul_le_mul_of_nonneg_right h n₁
    nlinarith [mul_nonneg hJ n₂,mul_nonneg hJ n₃]
  · have : B*(A^2*B*C^2) ≤ 2*J*(A^2*B*C^2) := mul_le_mul_of_nonneg_right h n₂
    nlinarith [mul_nonneg hJ n₁,mul_nonneg hJ n₃]
  · have : C*(A^2*B^2*C) ≤ 2*J*(A^2*B^2*C) := mul_le_mul_of_nonneg_right h n₃
    nlinarith [mul_nonneg hJ n₁,mul_nonneg hJ n₂]

variable (P : Charts.Physical)

theorem period_wide : 3/2 ≤ P.period := by
  have hl : 4/5 ≤ log 5 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ)⁻¹)
    rw [log_inv] at he
    linarith
  have hR := P.hR
  unfold Physical.period
  nlinarith

/-- One image at a time distance of a third of the period is bounded. -/
theorem image_away {n : ℕ} (hn : 2 ≤ n) (m N : ℕ) [NeZero m] [NeZero N] (x y : RingSites n m N)
    (l : ℤ) (h : (N:ℤ) ≤ 3*|raw x y l|) : P.ringImage n m N l x y ≤ RingModes.Model.imageCost := by
  have hε : 0 < P.period/N := P.dt_pos N
  have hP : 1 ≤ (N:ℝ)*(P.period/N) := P.period_lower.trans_eq (P.full_period N).symm
  have hd : 1/2 ≤ |((raw x y l + 0*N : ℤ):ℝ)*(P.period/N)| := by
    rw [zero_mul,add_zero,abs_mul,abs_of_pos hε]
    have h1 : (N:ℝ) ≤ 3*|(raw x y l:ℝ)| := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_right h1 hε.le
    have h3 : (N:ℝ)*(P.period/N) = P.period := P.full_period N
    rw [h3] at h2
    linarith [period_wide P]
  have hi := (LineWalk.fold hε (Latitude.spatial P.hR hn m) hP).images x.2 y.2 (raw x y l) {0}
    (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hd)
  rw [Finset.sum_singleton,zero_mul,add_zero] at hi
  exact hi

theorem raw_cycle {n m N : ℕ} (x y z : RingSites n m N) (i j k : ℤ) :
    raw x y i + raw y z j + raw z x k = (i+j+k)*N := by
  unfold raw; ring

/-- The triangle of the images against the periodic kernels. -/
theorem image_triangle : ∃ J : ℝ, 0 ≤ J ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    ∀ x y z : RingSites n m N, |(∑' l, triTerm (fun i => P.ringImage n m N i x y)
      (fun i => P.ringImage n m N i y z) (fun i => P.ringImage n m N i z x) l) -
      (P.ring_valid n m N).C x y^2*(P.ring_valid n m N).C y z^2*(P.ring_valid n m N).C z x^2| ≤
      2*J*missing ((P.ring_valid n m N).C x y) ((P.ring_valid n m N).C y z)
        ((P.ring_valid n m N).C z x) := by
  obtain ⟨B,hB⟩ := P.image_bound
  let J := |B| + RingModes.Model.imageCost
  have hc := RingModes.Model.imageCost_nonneg
  refine ⟨J,by positivity,fun n m N _ _ hn hN x y z => ?_⟩
  have hp (x y : RingSites n m N) (i) := P.image_nonneg hn m N i x y
  have hs (x y : RingSites n m N) := P.image_periodic hn hN m x y
  have split (x y : RingSites n m N) (l : ℤ) : (P.ring_valid n m N).C x y - P.ringImage n m N l x y =
      ∑' i, if i = l then 0 else P.ringImage n m N i x y := by
    rw [← (hs x y).tsum_eq,(hs x y).summable.tsum_eq_add_tsum_ite l]
    ring
  obtain ⟨i,-,-,-,hi⟩ := hB n m N hn hN x y
  obtain ⟨j,-,-,-,hj⟩ := hB n m N hn hN y z
  obtain ⟨k,-,-,-,hk⟩ := hB n m N hn hN z x
  rw [← split] at hi hj hk
  have hB' : B ≤ J := (le_abs_self B).trans (le_add_of_nonneg_right hc)
  refine tri_defect (hp x y) (hp y z) (hp z x) (hs x y) (hs y z) (hs z x) (by positivity)
    (hi.trans hB') (hj.trans hB') (hk.trans hB') ?_
  by_cases h : i+j+k = 0
  · exact .inl h
  right
  have hsum : (N:ℤ) ≤ |raw x y i| + |raw y z j| + |raw z x k| := by
    have h1 := raw_cycle x y z i j k
    have h2 : (N:ℤ) ≤ |(i+j+k)*N| := by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg N)]
      exact le_mul_of_one_le_left (Int.natCast_nonneg N) (Int.one_le_abs h)
    rw [← h1] at h2
    exact h2.trans (abs_add_three _ _ _)
  have far (x y : RingSites n m N) (l) (hl : (P.ring_valid n m N).C x y - P.ringImage n m N l x y ≤ B)
      (h : (N:ℤ) ≤ 3*|raw x y l|) : (P.ring_valid n m N).C x y ≤ 2*J := by
    have h1 := image_away P hn m N x y l h
    have h2 := le_abs_self B
    have h3 := abs_nonneg B
    change _ ≤ 2*(|B| + RingModes.Model.imageCost)
    linarith
  by_cases h1 : (N:ℤ) ≤ 3*|raw x y i|
  · exact .inl (far x y i hi h1)
  by_cases h2 : (N:ℤ) ≤ 3*|raw y z j|
  · exact .inr (.inl (far y z j hj h2))
  · exact .inr (.inr (far z x k hk (by omega)))

end Ordered.Profile.Built.TriGrid
end
