-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatCircle

/-!
# The physical shortest distance on the periodic time mesh
Bound the generator
of the squared distance by comparison with a nearest time lift.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology Ordered.Thermal

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} [Fintype ι] (G : Mesh ι)

theorem flow_deriv_right (f : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun r => G.flow r f i) (G.flow t (G.generator f) i) t := by
  have hd := (hasDerivAt_exp_smul_const G.generator t).clm_apply (hasDerivAt_const t f)
  rw [map_zero, add_zero] at hd
  exact hasDerivAt_pi.mp hd i

variable {G}

theorem Valid.flow_bound (h : G.Valid) {f : ι → ℝ} {M : ℝ} (hf : ∀ j, f j ≤ M)
    (i : ι) {t : ℝ} (ht : 0 ≤ t) : G.flow t f i ≤ M := by
  rw [← h.kernel_action]
  calc
    _ ≤ ∑ j, G.w j * G.kernel t i j * M := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hf j) (mul_nonneg (h.pos _).le (h.kernel_nn ht ..))
    _ = M := by rw [← Finset.sum_mul, h.kernel_mass, one_mul]

/-- This also applies to exterior cutoffs supported in the exact lattice
region, once their discrete Laplacian has been bounded. -/
theorem Valid.flow_drift (h : G.Valid) (f : ι → ℝ) {M : ℝ}
    (hf : ∀ j, G.generator f j ≤ M) (i : ι) {t : ℝ} (ht : 0 < t) :
    kAct G.w (G.kernel t) f i ≤ f i + M*t := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun s => G.flow s f i)
    (fun s => G.flow s (G.generator f) i) ht
    (continuous_iff_continuousAt.mpr (fun s => (G.flow_deriv_right f i s).continuousAt)).continuousOn
    (fun s _ => G.flow_deriv_right f i s)
  rw [sub_zero, flow_zero, eq_div_iff ht.ne'] at he
  rw [h.kernel_action]
  linarith [mul_le_mul_of_nonneg_right (h.flow_bound hf i hs.1.le) ht.le]

end Mesh

namespace CircleHeat

variable {N : ℕ} [NeZero N] {ε : ℝ}

def distance (ε : ℝ) (i j : ZMod N) : ℝ := ε * (j-i).valMinAbs.natAbs

omit [NeZero N] in
theorem distance_nn (hε : 0 < ε) (i j : ZMod N) : 0 ≤ distance ε i j :=
  mul_nonneg hε.le (Nat.cast_nonneg _)

omit [NeZero N] in
theorem distance_zero (ε : ℝ) (i : ZMod N) : distance ε i i = 0 := by
  simp [distance, ZMod.valMinAbs_zero]

omit [NeZero N] in
theorem distance_symm (ε : ℝ) (i j : ZMod N) : distance ε i j = distance ε j i := by
  unfold distance
  rw [← neg_sub j i, ZMod.natAbs_valMinAbs_neg]

theorem distance_le (hε : 0 < ε) (hp : N * ε ≤ 4) (i j : ZMod N) :
    distance ε i j ≤ 2 := by
  have hn : 2 * ((j-i).valMinAbs.natAbs : ℝ) ≤ N := by
    exact_mod_cast show 2 * (j-i).valMinAbs.natAbs ≤ N by
      have := ZMod.natAbs_valMinAbs_le (j-i); omega
  unfold distance
  linarith [mul_le_mul_of_nonneg_left hn hε.le]

omit [NeZero N] in
theorem triangle (hε : 0 < ε) (i j k : ZMod N) :
    distance ε i k ≤ distance ε i j + distance ε j k := by
  have hu : (k-i).valMinAbs.natAbs ≤ (j-i).valMinAbs.natAbs + (k-j).valMinAbs.natAbs := by
    have he := ZMod.natAbs_valMinAbs_add_le (j-i) (k-j)
    rw [show j-i+(k-j) = k-i by abel] at he
    exact he.trans (Int.natAbs_add_le ..)
  unfold distance
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hε.le
  exact_mod_cast hu

omit [NeZero N] in
theorem distance_sq (ε : ℝ) (i j : ZMod N) :
    distance ε i j ^ 2 = ε ^ 2 * ((j-i).valMinAbs : ℝ)^2 := by
  rw [distance, mul_pow]
  simp [sq_abs]

theorem lift_sq (ε : ℝ) (i j : ZMod N) (a : ℤ) (ha : j-i = (a : ZMod N)) :
    distance ε i j ^ 2 ≤ ε^2 * (a:ℝ)^2 := by
  have hu := ZMod.natAbs_min_of_le_div_two N (j-i).valMinAbs a
    ((ZMod.coe_valMinAbs _).trans ha) (ZMod.natAbs_valMinAbs_le _)
  have ht : (((j-i).valMinAbs.natAbs : ℝ)) ≤ a.natAbs := by exact_mod_cast hu
  rw [distance, mul_pow]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2).trans_eq ?_)
    (sq_nonneg _)
  simp [sq_abs]

theorem generator_sq (hε : 0 < ε) (i j : ZMod N) :
    (mesh N ε).generator (fun k => distance ε i k ^ 2) j ≤ 2 := by
  have hp := lift_sq ε i (j+1) ((j-i).valMinAbs + 1) (by
    rw [Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs]; abel)
  have hm := lift_sq ε i (j-1) ((j-i).valMinAbs - 1) (by
    rw [Int.cast_sub, Int.cast_one, ZMod.coe_valMinAbs]; abel)
  push_cast at hp hm
  rw [Mesh.generator_apply, lap, ← neg_div, div_le_iff₀ (by positivity), distance_sq ε i j]
  linarith

theorem second_moment (hε : 0 < ε) (i : ZMod N) {t : ℝ} (ht : 0 < t) :
    ∑ j, ε * (mesh N ε).kernel t i j * distance ε i j ^ 2 ≤ 2*t := by
  have he := (valid N hε).flow_drift (fun k => distance ε i k ^ 2) (generator_sq hε i) i ht
  rw [distance_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at he
  exact he

theorem half_moment (hε : 0 < ε) (i : ZMod N) {t : ℝ} (ht : 0 < t) :
    ∑ j, ε * (mesh N ε).kernel t i j * sqrt (distance ε i j) ≤ 2 * sqrt (sqrt t) := by
  let w (j : ZMod N) := ε * (mesh N ε).kernel t i j
  have hw (j : ZMod N) : 0 ≤ w j :=
    mul_nonneg hε.le ((valid N hε).kernel_nn ht.le i j)
  have h1 : ∑ j, w j = 1 := (valid N hε).kernel_mass t i
  have hs (f : ZMod N → ℝ) : (∑ j, w j * f j)^2 ≤ ∑ j, w j * f j^2 := by
    conv_rhs => rw [← one_mul (∑ j, w j * f j^2), ← h1]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hw j)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
  have h2 : (∑ j, w j * distance ε i j)^2 ≤ 2*t :=
    (hs (distance ε i)).trans (second_moment hε i ht)
  have h3 := hs (fun j => sqrt (distance ε i j))
  simp only [sq_sqrt (distance_nn hε i _)] at h3
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (sqrt_nonneg t)]
  refine h3.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, sq_sqrt ht.le]
  linarith

end CircleHeat

namespace CircleHeat

variable {N : ℕ} [NeZero N] {ε : ℝ}

private lemma half_sup (hε : 0 < ε) (hp : 1 ≤ N * ε) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (i j : ZMod N) : (mesh N ε).kernel (s/2) i j ≤ 15 * (sqrt s)⁻¹ := by
  have ht := half_pos hs
  have h1 : 1 ≤ (sqrt s)⁻¹ := one_le_inv₀ (sqrt_pos.mpr hs) |>.mpr
    (by simpa using sqrt_le_sqrt hs1)
  have h2 : (sqrt (s/2))⁻¹ ≤ 2 * (sqrt s)⁻¹ := by
    have hu : sqrt s ≤ 2 * sqrt (s/2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt hs.le, mul_pow, sq_sqrt ht.le]
      linarith
    have h3 := sqrt_pos.mpr hs
    have h4 := sqrt_pos.mpr ht
    field_simp
    linarith
  linarith [kernel_sup hε hp ht i j]

private lemma split_cost {a b x y d e M : ℝ} (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ M) (h2 : y ≤ M)
    (hd : 0 ≤ d) (ht : d ≤ a + b) :
    d ^ 2 * (e * x * y) ≤ 2*M * (e*x*a^2 + e*y*b^2) := by
  have hu : d^2 ≤ 2 * (a^2 + b^2) := by
    linarith [pow_le_pow_left₀ hd ht 2, sq_nonneg (a-b)]
  linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ e*x*y by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ e*y*b^2 by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ e*x*a^2 by positivity)]

/-- Split at half time. The off-diagonal cost is controlled by the two
second moments and the half-time supremum. -/
theorem displacement (hε : 0 < ε) (hp : 1 ≤ N * ε)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (i j : ZMod N) (hd : 0 < distance ε i j) :
    (mesh N ε).kernel s i j ≤ 60 * (sqrt s)⁻¹ * (s / distance ε i j ^ 2) := by
  let G := mesh N ε
  let M := 15 * (sqrt s)⁻¹
  let t := s/2
  have ht : 0 < t := half_pos hs
  have hM : 0 < M := by unfold M; positivity
  have h := valid N hε
  have hsplit : G.kernel s i j =
      ∑ k, ε * G.kernel t i k * G.kernel t j k := by
    have he := h.kernel_semi t t i j
    rw [show t+t=s by unfold t; ring] at he
    refine he.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    change ε * G.kernel t i k * G.kernel t k j = _
    rw [show G.kernel t k j = G.kernel t j k from h.kernel_symm ..]
  change G.kernel s i j ≤ _
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hd), mul_comm (G.kernel s i j), hsplit]
  calc
    _ ≤ 2*M * ((∑ k, ε * G.kernel t i k * distance ε i k ^ 2) +
        (∑ k, ε * G.kernel t j k * distance ε j k ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hu := triangle hε i k j
      rw [distance_symm ε k j] at hu
      exact split_cost hε.le (h.kernel_nn ht.le ..) (h.kernel_nn ht.le ..)
        (half_sup hε hp hs hs1 _ _) (half_sup hε hp hs hs1 _ _) hd.le hu
    _ ≤ 2*M * (2*t + 2*t) := mul_le_mul_of_nonneg_left
      (add_le_add (second_moment hε i ht) (second_moment hε j ht)) (by positivity)
    _ = _ := by unfold M t; ring

/-- The upper restriction on the period occurs only in the diameter
field of Thermal's interface. -/
theorem periodic (hε : 0 < ε) (hN : 2 ≤ N) (hp : 1 ≤ N * ε) (hu : N * ε ≤ 4) :
    PeriodicTimeHeat ε (mesh N ε).kernel (distance ε) 60 := by
  have h := valid N hε
  refine ⟨hε,hN,by norm_num,distance_nn hε,distance_zero ε,distance_symm ε,
    distance_le hε hu, (mesh N ε).kernel_zero, fun _ ht => h.kernel_nn ht,
    fun t _ => h.kernel_symm t, fun t _ => h.kernel_mass t,
    fun s _ t _ => h.kernel_semi s t, ?_, ?_, ?_, ?_⟩
  · rw [← matrix N ε]
    exact h.kernel_deriv
  · intro s hs i j
    exact (kernel_sup hε hp hs i j).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · intro s hs hs1 i j hd
    exact displacement hε hp hs hs1 i j hd
  · intro s hs i
    exact (half_moment hε i hs).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end CircleHeat

end Ordered.Charts
