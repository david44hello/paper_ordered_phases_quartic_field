-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatWeighted

/-!
# Profile bounds for the weighted row estimates
This includes the
physical triangular profile on both arcs of the time circle.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology Ordered.Thermal

namespace Ordered.Charts

namespace Physical

variable (P : Physical) {N : ℕ} [NeZero N]

theorem profile_distance (t : ZMod N) :
    P.profile (P.instant t) = exp (CircleHeat.distance (P.dt N) 0 t / P.R) := by
  have he : CircleHeat.distance (P.dt N) 0 t =
      min (P.instant t) (P.period - P.instant t) := by
    rw [CircleHeat.distance, sub_zero, ZMod.valMinAbs_natAbs_eq_min, Nat.cast_min,
      Nat.cast_sub (ZMod.val_lt t).le, mul_min_of_nonneg _ _ (P.dt_pos _).le, mul_sub,
      mul_comm (P.dt N) (N : ℝ), P.full_period, mul_comm (P.dt N) (t.val:ℝ)]
    rfl
  rw [he]; rfl

theorem profile_bound (t : ZMod N) : |P.profile (P.instant t)| ≤ 5 := by
  rw [profile_distance, abs_of_pos (exp_pos _)]
  have hr := P.radius_pos
  have he : P.period / 2 / P.R = log 5 := by unfold period; field_simp
  exact (exp_le_exp.mpr (div_le_div_of_nonneg_right (P.distance_bound _ _) hr.le)).trans_eq
    (by rw [he, exp_log (by norm_num)])

theorem profile_lipschitz (i j : ZMod N) :
    |P.profile (P.instant i) - P.profile (P.instant j)| ≤
      5 * CircleHeat.distance (P.dt N) i j := by
  have hr := P.radius_pos
  have hp := P.dt_pos N
  let d := CircleHeat.distance (P.dt N) (N := N)
  let z := fun i => d 0 i / P.R
  have hz (i : ZMod N) : z i ≤ log 5 := by
    have he : P.period / 2 / P.R = log 5 := by unfold period; field_simp
    exact (div_le_div_of_nonneg_right (P.distance_bound _ _) hr.le).trans_eq he
  have he {x y : ℝ} (hx : x ≤ log 5) (hy : y ≤ x) :
      exp x - exp y ≤ 5 * (x-y) := by
    rcases hy.eq_or_lt with h | h
    · subst y; simp
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope exp exp h continuous_exp.continuousOn
      (fun r _ => Real.hasDerivAt_exp r)
    have h5 : exp u ≤ 5 :=
      (exp_le_exp.mpr (hu.2.le.trans hx)).trans_eq (exp_log (by norm_num))
    rw [eq_div_iff (sub_pos.mpr h).ne'] at he
    rw [← he]
    exact mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr h.le)
  have ht (u v : ZMod N) : z u - z v ≤ d u v := by
    have hh : d 0 u ≤ d 0 v + d u v := by
      unfold d
      rw [CircleHeat.distance_symm _ u v]
      exact CircleHeat.triangle hp 0 v u
    unfold z
    rw [← sub_div, div_le_iff₀ hr]
    exact (sub_le_iff_le_add'.mpr hh).trans
      (le_mul_of_one_le_right (CircleHeat.distance_nn hp _ _) P.hR)
  rw [P.profile_distance, P.profile_distance]
  change |exp (z i) - exp (z j)| ≤ 5 * d i j
  rcases le_total (z j) (z i) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h))]
    exact (he (hz i) h).trans (mul_le_mul_of_nonneg_left (ht i j) (by norm_num))
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),
      show d i j = d j i from CircleHeat.distance_symm ..]
    exact (he (hz j) h).trans (mul_le_mul_of_nonneg_left (ht j i) (by norm_num))

/-- Uniform control of the transformed quartic k = λ a / f, for f = u². -/
lemma k_diff {u v a b d B L K : ℝ} (hu : 1 ≤ u ∧ u ≤ 5) (hv : 1 ≤ v ∧ v ≤ 5)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hb : |b| ≤ B) (ha : |a-b| ≤ L*d) (h : |u-v| ≤ K*d) :
    |P.k a (u^2) - P.k b (v^2)| ≤ P.lam * (25*L + 10*B*K) * d := by
  have hu' := zero_lt_one.trans_le hu.1
  have hv' := zero_lt_one.trans_le hv.1
  have hp := P.hlam
  have ht : 1 ≤ u^2 * v^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu.1) (one_le_pow₀ hv.1)
  have he : P.k a (u^2) - P.k b (v^2) =
      P.lam * ((a-b)*v^2 - b*(u-v)*(u+v)) / (u^2 * v^2) := by unfold k; field_simp; ring
  rw [he, abs_div, abs_of_pos (by positivity : 0 < u^2 * v^2)]
  refine (div_le_self (abs_nonneg _) ht).trans ?_
  rw [abs_mul, abs_of_pos hp, mul_assoc P.lam]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg v), abs_mul, abs_mul, abs_of_pos (add_pos hu' hv')]
  have h₁ := mul_le_mul ha (pow_le_pow_left₀ hv'.le hv.2 2) (sq_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul hb h (abs_nonneg _) hB)
    (show u+v ≤ 10 by linarith [hu.2,hv.2]) (add_pos hu' hv').le (by positivity)
  linarith

lemma ratio_diff {u v d K : ℝ} (hu : 1 ≤ u ∧ u ≤ 5) (hv : 1 ≤ v ∧ v ≤ 5)
    (h : |u-v| ≤ K*d) : |(u/v)^3 - 1| ≤ 75 * K * d := by
  have hu' := zero_lt_one.trans_le hu.1
  have hv' := zero_lt_one.trans_le hv.1
  have he : (u/v)^3 - 1 = (u-v) * (u^2 + u*v + v^2) / v^3 := by field_simp; ring
  rw [he, abs_div, abs_of_pos (pow_pos hv' 3)]
  refine (div_le_self (abs_nonneg _) (one_le_pow₀ hv.1)).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < u^2 + u*v + v^2)]
  have h1 : u^2 + u*v + v^2 ≤ 75 := by
    nlinarith [hu.1, hu.2, hv.1, hv.2, mul_le_mul hu.2 hv.2 hv'.le (by norm_num)]
  exact (mul_le_mul h h1 (by positivity) ((abs_nonneg _).trans h)).trans_eq (by ring)

/-- Pointwise conditions for the coefficient sampled from either profile. -/
def ProfileBounds (P : Physical) (B L : ℝ) (a : ZMod N → ℝ) :=
  (∀ i, |a i| ≤ B) ∧ (∀ i j, |a i - a j| ≤ L * CircleHeat.distance (P.dt N) i j)

theorem physical_bounds : P.ProfileBounds (N := N) 5 5 (fun i => P.profile (P.instant i)) :=
  ⟨P.profile_bound, P.profile_lipschitz⟩

theorem test_bounds {B L : ℝ} {a : ℝ → ℝ} (hp : Function.Periodic a P.period)
    (hb : ∀ t ∈ Icc (0:ℝ) P.period, |a t| ≤ B)
    (hl : ∀ t u, |a t - a u| ≤ L * |t-u|) :
    P.ProfileBounds (N := N) B L (fun i => a (P.instant i)) := by
  refine ⟨fun i => hb _ (P.instant_mem _), fun i j => ?_⟩
  rw [abs_sub_comm]
  exact P.lipschitz_sample hp (fun x _ y _ => hl y x) i j

end Physical

namespace Physical

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- One constant for all sampled profiles with the same two bounds. -/
theorem uniform_quartic {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ D > (0:ℝ), ∀ (N : ℕ) [NeZero N] (a : ZMod N → ℝ), P.ProfileBounds B L a →
      let F := P.smoothFactor ℓ hℓ hT
      ∀ i j, |P.k (a i) (F.f (P.instant i)) - P.k (a j) (F.f (P.instant j))| ≤
        D * CircleHeat.distance (P.dt N) i j := by
  obtain ⟨K,hK,h⟩ := (P.smoothFactor ℓ hℓ hT).uniform_lipschitz
  have hp := P.hlam
  refine ⟨P.lam * (25*L + 10*B*K) + 1, by positivity, ?_⟩
  intro N _ a ha F i j
  have hd := CircleHeat.distance_nn (P.dt_pos N) i j
  have hu := h N i j
  rw [abs_sub_comm] at hu
  exact (P.k_diff (P.root_bounds hℓ hT _) (P.root_bounds hℓ hT _) hd hB hL hK
    (ha.1 j) (ha.2 i j) hu).trans (mul_le_mul_of_nonneg_right (by linarith) hd)

theorem uniform_ratio :
    ∃ D > (0:ℝ), ∀ (n m N : ℕ) [NeZero m] [NeZero N],
    let R := P.ringModel (P.smoothFactor ℓ hℓ hT) n m N
    ∀ i j, |R.ratio i j - 1| ≤ D * CircleHeat.distance (P.dt N) i.1 j.1 := by
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨K,hK,h⟩ := F.uniform_lipschitz
  refine ⟨75 * K + 1, by positivity, ?_⟩
  intro n m N _ _ R i j
  have hd := CircleHeat.distance_nn (P.dt_pos N) i.1 j.1
  have hu := h N i.1 j.1
  rw [abs_sub_comm] at hu
  change |(sqrt (F.f (P.instant i.1)) / sqrt (F.f (P.instant j.1)))^3 - 1| ≤ _
  rw [F.root, F.root]
  exact (ratio_diff (P.root_bounds hℓ hT _) (P.root_bounds hℓ hT _) hu).trans
    (mul_le_mul_of_nonneg_right (by linarith) hd)

/-- Uniform graph energy of k over all three mesh parameters. -/
theorem quartic_energy {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ C > (0:ℝ), ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n →
    ∀ a : ZMod N → ℝ, P.ProfileBounds B L a →
    let R := P.ringModel (P.smoothFactor ℓ hℓ hT) n m N
    R.mesh.energy (R.k P (fun x => a x.1)) ≤ C := by
  obtain ⟨D,hD,hd⟩ := P.uniform_quartic hℓ hT hB hL
  have hr := P.radius_pos
  have ht := P.period_pos
  refine ⟨25 * (D^2 * (P.period * (4*π*P.R^2))), by positivity, ?_⟩
  intro n m N _ _ hn a ha R
  let F := P.smoothFactor ℓ hℓ hT
  exact P.ring_energy (m := m) (N := N) (by omega : 0 < n)
    (fun t => P.k (a t) (F.f (P.instant t))) (fun t => F.f (P.instant t))
    (L := D) zero_le_one (by norm_num) (fun _ => P.smooth_bounds hℓ hT _)
    (fun t => (hd N a ha t _).trans (mul_le_mul_of_nonneg_left
      (CircleHeat.distance_step (P.dt_pos N) t).1 hD.le))

/-- Absolute row costs and the weighted short-time error for the actual
two-vertex term. The second inequality is the finite tail hypothesis of
`Cells.displacement_limit` for these samples. -/
theorem quartic_rows {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ C > (0:ℝ), ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n →
    ∀ a : ZMod N → ℝ, P.ProfileBounds B L a →
    let R := P.ringModel (P.smoothFactor ℓ hℓ hT) n m N
    let k := R.k P (fun x => a x.1)
    ∀ i, (∑ j, |R.mesh.w j * (k i - k j) * R.C i j ^ 3|) ≤ C ∧
      ∀ s ∈ Ioc (0:ℝ) 1, (∑ j, |R.mesh.w j * (k i - k j) *
        (R.C i j ^ 3 - R.mesh.cut s i j ^ 3)|) ≤ C * sqrt s := by
  obtain ⟨D,hD,hd⟩ := P.uniform_quartic hℓ hT hB hL
  obtain ⟨E,hE,he⟩ := P.weighted_rows hℓ hT
  refine ⟨E * D, by positivity, ?_⟩
  intro n m N _ _ hn a ha R k i
  exact he n m N hn i (fun j => k i - k j) D hD.le (fun j => hd N a ha i.1 j.1)

end Physical

end Ordered.Charts
