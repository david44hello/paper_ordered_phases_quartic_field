-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoHeatQuartic
public import Ordered.Proofs.LatitudeGeoZoneFrame

/-! Energy of the quartic of a general Lipschitz profile on the folded mesh. The profile takes equal
values at the two ends of the period. The bound depends on its Lipschitz constant only. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical
namespace Ordered.Charts.Physical

variable {P : Physical} {v : E} {a : Motion.Axes v} {ℓ : ℝ} {hℓ : 0 < ℓ} {hT : 20*ℓ < P.period}
  {n : ℕ} {C : ℝ}

theorem Folded.zoneEnergy_time (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C) (i : Y.I) :
    Y.time i ∈ Icc 0 P.period := by
  have hm := P.reach_mem (Y.in_shell i)
  have hp := P.period_pos
  unfold Folded.time
  cases Y.copy i
  · exact ⟨hm.1,by change P.reach _ ≤ _; linarith [hm.2]⟩
  · exact ⟨by change 0 ≤ P.period - P.reach _; linarith [hm.2],
      by change P.period - P.reach _ ≤ _; linarith [hm.1]⟩

/-- The times of two joined labels are close on the circle of length `period`. -/
theorem Folded.zoneEnergy_edge (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C) (i j : Y.I)
    (h : Y.G.c i j ≠ 0) : |Y.time i - Y.time j| ≤ 2 * mesh n ∨
      (Y.time i ≤ mesh n ∧ P.period - Y.time j ≤ mesh n) ∨
      (P.period - Y.time i ≤ mesh n ∧ Y.time j ≤ mesh n) := by
  have hm := mesh_pos n
  have hi := Y.in_shell i
  have hj := Y.in_shell j
  by_cases hc : Y.copy i = Y.copy j
  · left
    have ha : adj (Y.site i) (Y.site j) := by
      by_contra ha
      exact h (by rw [Y.same i j hc, ite_eq_right ha])
    have hd : |‖lattice n (Y.site i)‖ - ‖lattice n (Y.site j)‖| ≤ mesh n := by
      rw [abs_sub_comm]
      exact (abs_norm_sub_norm_le _ _).trans_eq (adj_dist n ha)
    have hs := (P.reach_step hi.1 hj.1).trans hd
    refine le_trans ?_ (by linarith : mesh n ≤ 2 * mesh n)
    unfold Folded.time
    rw [← hc]
    cases Y.copy i
    · exact hs
    · change |P.period - P.reach _ - (P.period - P.reach _)| ≤ _
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
      exact hs
  · have ha : Y.site i = Y.site j ∧ ∃ z, adj (Y.site i) z ∧ lattice n z ∉ P.shell := by
      by_contra ha
      exact h (by rw [Y.cross i j hc, ite_eq_right ha])
    obtain ⟨he,z,haz,hz⟩ := ha
    have hd' := abs_le.mp
      ((abs_norm_sub_norm_le (lattice n z) (lattice n (Y.site i))).trans_eq (adj_dist n haz))
    have mi := P.reach_mem hi
    let t := P.reach ‖lattice n (Y.site i)‖
    have key : t ≤ mesh n ∨ |P.period - t - t| ≤ 2 * mesh n := by
      by_cases hlo : ‖lattice n z‖ < P.R
      · left
        have h1 := (le_abs_self _).trans (P.reach_step hi.1 le_rfl)
        rw [P.reach_base, sub_zero, abs_of_nonneg (by linarith [hi.1])] at h1
        change P.reach _ ≤ _
        linarith
      · right
        have hhi : 5*P.R < ‖lattice n z‖ := by
          by_contra! hh
          exact hz ⟨not_lt.mp hlo,hh⟩
        have h1 := (le_abs_self _).trans (P.reach_step (r := 5*P.R) (by linarith [P.radius_pos]) hi.1)
        rw [P.reach_top, abs_of_nonneg (by linarith [hi.2])] at h1
        change |P.period - P.reach _ - P.reach _| ≤ _
        rw [abs_of_nonneg (by linarith [mi.2])]
        linarith
    unfold Folded.time
    rw [← he]
    cases hci : Y.copy i <;> cases hcj : Y.copy j
    · exact (hc (hci.trans hcj.symm)).elim
    · change |t - (P.period - t)| ≤ _ ∨ (t ≤ _ ∧ P.period - (P.period - t) ≤ _) ∨ _
      rcases key with key | key
      · exact Or.inr (Or.inl ⟨key,by rwa [sub_sub_cancel]⟩)
      · exact Or.inl (by rwa [abs_sub_comm])
    · change |P.period - t - t| ≤ _ ∨ _ ∨ (P.period - (P.period - t) ≤ _ ∧ t ≤ _)
      rcases key with key | key
      · exact Or.inr (Or.inr ⟨by rwa [sub_sub_cancel],key⟩)
      · exact Or.inl key
    · exact (hc (hci.trans hcj.symm)).elim

/-- A function of time which is Lipschitz on one period and closes up changes by O(mesh). -/
theorem Folded.zoneEnergy_step (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C) {g : ℝ → ℝ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ)
    (hg : ∀ s ∈ Icc 0 P.period, ∀ t ∈ Icc 0 P.period, |g s - g t| ≤ Λ * |s-t|)
    (hper : g 0 = g P.period) (i j : Y.I) (h : Y.G.c i j ≠ 0) :
    |g (Y.time i) - g (Y.time j)| ≤ 2 * Λ * mesh n := by
  have hp := P.period_pos
  have hi := Y.zoneEnergy_time i
  have hj := Y.zoneEnergy_time j
  have h0 : (0:ℝ) ∈ Icc 0 P.period := ⟨le_rfl,hp.le⟩
  have h1 : P.period ∈ Icc 0 P.period := ⟨hp.le,le_rfl⟩
  have wrap : ∀ s ∈ Icc 0 P.period, ∀ t ∈ Icc 0 P.period, s ≤ mesh n → P.period - t ≤ mesh n →
      |g s - g t| ≤ 2 * Λ * mesh n := by
    intro s hs t ht hs' ht'
    have e1 := hg s hs 0 h0
    have e2 := hg P.period h1 t ht
    rw [sub_zero, abs_of_nonneg hs.1] at e1
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at e2
    have e3 := abs_sub_le (g s) (g 0) (g t)
    rw [hper] at e3 e1
    nlinarith [mul_le_mul_of_nonneg_left hs' hΛ, mul_le_mul_of_nonneg_left ht' hΛ]
  rcases Y.zoneEnergy_edge i j h with h | h | h
  · refine (hg _ hi _ hj).trans ((mul_le_mul_of_nonneg_left h hΛ).trans_eq ?_)
    ring
  · exact wrap _ hi _ hj h.1 h.2
  · rw [abs_sub_comm]
    exact wrap _ hj _ hi h.2 h.1

/-- Any label function with O(mesh) jumps along the edges has bounded energy. -/
theorem Folded.zoneEnergy_sum (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C) (q : Y.I → ℝ) {L : ℝ}
    (hq : ∀ i j, Y.G.c i j ≠ 0 → |q i - q j| ≤ L * mesh n) : Y.G.energy q ≤
      175/2 * L^2 * (C * (P.coordMeasure (P.smoothFactor ℓ hℓ hT)).real univ) := by
  have hm := mesh_pos n
  have hi : ∀ i, ∑ j, Y.G.c i j * (q i - q j) * (q i - q j) / 2 ≤ 175/2 * L^2 * mesh n ^ 3 := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => Y.G.c i j ≠ 0),
      Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ Y.G.c i j ≠ 0) (fun j hj => by
        rw [not_not.mp (Finset.mem_filter.mp hj).2]; ring), add_zero]
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => Y.G.c i j ≠ 0), 25 * mesh n * (L * mesh n)^2 / 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hs := pow_le_pow_left₀ (abs_nonneg _) (hq i j (Finset.mem_filter.mp hj).2) 2
        rw [sq_abs] at hs
        rw [mul_assoc, ← sq]
        exact div_le_div_of_nonneg_right (mul_le_mul (Y.edge_upper i j) hs (sq_nonneg _)
          (by positivity)) (by norm_num)
      _ ≤ 7 * (25 * mesh n * (L * mesh n)^2 / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Y.degree i) (by positivity)
      _ = _ := by ring
  calc
    Y.G.energy q ≤ ∑ _i : Y.I, 175/2 * L^2 * mesh n ^ 3 := Finset.sum_le_sum fun i _ => hi i
    _ = 175/2 * L^2 * (Fintype.card Y.I * mesh n ^ 3) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Y.count (by positivity)

/-- The bound E₀ is chosen before the profile and before the mesh. The profile needs its values in
[1,5] and its Lipschitz bound only on one period, with equal values at the two ends. -/
theorem zoneEnergy_bound (P : Physical) {v : E} (e : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hT : 20*ℓ < P.period) (C Λ : ℝ) : ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ a : ℝ → ℝ,
      (∀ t ∈ Icc 0 P.period, a t ∈ Icc (1:ℝ) 5) →
      (∀ s ∈ Icc 0 P.period, ∀ t ∈ Icc 0 P.period, |a s - a t| ≤ Λ * |s-t|) →
      a 0 = a P.period → ∀ n, ∀ Y : P.Folded e (P.smoothFactor ℓ hℓ hT) n C,
        Y.G.energy (fun i => P.k (a (Y.time i)) ((P.smoothFactor ℓ hℓ hT).f (Y.time i))) ≤ E₀ := by
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨M,hM,hf⟩ := F.lipschitz
  have hp := P.period_pos
  let L := P.lam * (2*|Λ| + 5*(2*M))
  let V := (P.coordMeasure F).real univ
  refine ⟨175/2 * L^2 * (|C| * V),by positivity,fun a ha hl hper n Y => ?_⟩
  have hf' : ∀ s ∈ Icc 0 P.period, ∀ t ∈ Icc 0 P.period, |F.f s - F.f t| ≤ M * |s-t| :=
    fun s hs t ht => hf s ⟨by linarith [hs.1],hs.2⟩ t ⟨by linarith [ht.1],ht.2⟩
  have hf0 : F.f 0 = F.f P.period := by
    have := F.periodic 0
    rw [zero_add] at this
    simp only [Factor.f, this]
  have hl' : ∀ s ∈ Icc 0 P.period, ∀ t ∈ Icc 0 P.period, |a s - a t| ≤ |Λ| * |s-t| :=
    fun s hs t ht => (hl s hs t ht).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Λ) (abs_nonneg _))
  have h := Y.zoneEnergy_sum (L := L)
    (fun i => P.k (a (Y.time i)) (F.f (Y.time i))) fun i j hc => by
      have hj := ha _ (Y.zoneEnergy_time j)
      refine (P.k_step (zero_le_one.trans hj.1) hj.2 (P.smooth_bounds hℓ hT _).1
        (P.smooth_bounds hℓ hT _).1 (Y.zoneEnergy_step (abs_nonneg Λ) hl' hper i j hc)
        (Y.zoneEnergy_step hM hf' hf0 i j hc)).trans_eq ?_
      simp only [L]
      ring
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_mul_of_nonneg_right (le_abs_self C) measureReal_nonneg

/-- The statement of `folded_energy_zone`. It holds at every mesh. -/
theorem zoneEnergy_profile (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hT : 20*ℓ < P.period) (C Λ : ℝ) : ∃ E₀ : ℝ, ∀ᶠ n in atTop,
    ∀ Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C, ∀ q : ℝ → ℝ, P.LipProfile Λ q →
      Y.G.energy (Y.quarticOf q) ≤ E₀ := by
  obtain ⟨E₀,-,h⟩ := zoneEnergy_bound P a hℓ hT C Λ
  exact ⟨E₀,Eventually.of_forall fun n Y q hq => h q hq.range hq.lip hq.ends n Y⟩

end Ordered.Charts.Physical
end
