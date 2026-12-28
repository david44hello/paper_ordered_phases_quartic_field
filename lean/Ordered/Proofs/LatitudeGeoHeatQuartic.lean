-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoBlocksLattice

/-! The quartic changes by O(mesh) along every edge of the folded mesh, also between the copies. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical
namespace Ordered.Charts

/-- A periodic C¹ factor is Lipschitz on two periods. -/
theorem Factor.lipschitz {P : Physical} (F : Factor P) : ∃ Λ : ℝ, 0 ≤ Λ ∧
    ∀ s ∈ Icc (-P.period) P.period, ∀ t ∈ Icc (-P.period) P.period, |F.f s - F.f t| ≤ Λ * |s-t| := by
  have hv : Continuous F.v := continuous_iff_continuousAt.mpr fun t => (F.second t).continuousAt
  have hc : Continuous fun t => 2 * F.u t * F.v t := (continuous_const.mul F.continuous).mul hv
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -P.period) (b := P.period)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun s hs t ht => ?_⟩
  refine (convex_Icc (-P.period) P.period).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F.f) (f' := fun t => 2 * F.u t * F.v t) (fun x _ => ?_)
    (fun x hx => (hM x hx).trans (le_max_left _ _)) ht hs
  have h := (F.first x).fun_pow 2
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
  exact h.hasDerivWithinAt

namespace Physical
variable (P : Physical)

def reach (r : ℝ) := P.R * log (r/P.R)

theorem reach_step {r s : ℝ} (hr : P.R ≤ r) (hs : P.R ≤ s) : |P.reach r - P.reach s| ≤ |r-s| := by
  have hR := P.radius_pos
  have aux : ∀ {x y : ℝ}, P.R ≤ x → P.R ≤ y → P.reach x - P.reach y ≤ |x-y| := by
    intro x y hx hy
    have hy0 := hR.trans_le hy
    have hx0 := hR.trans_le hx
    unfold reach
    rw [← mul_sub, ← log_div (by positivity) (by positivity)]
    have hl := log_le_sub_one_of_pos (show 0 < x/P.R/(y/P.R) by positivity)
    have he : x/P.R/(y/P.R) - 1 = (x-y)/y := by field_simp
    rw [he] at hl
    calc
      _ ≤ P.R * ((x-y)/y) := mul_le_mul_of_nonneg_left hl hR.le
      _ ≤ P.R * (|x-y|/y) := by gcongr; exact le_abs_self _
      _ = (P.R/y) * |x-y| := by ring
      _ ≤ 1 * |x-y| := mul_le_mul_of_nonneg_right ((div_le_one hy0).mpr hy) (abs_nonneg _)
      _ = _ := one_mul _
  refine abs_le.mpr ⟨?_,aux hr hs⟩
  have := aux hs hr
  rw [abs_sub_comm] at this
  linarith

theorem reach_base : P.reach P.R = 0 := by
  rw [reach, div_self P.radius_pos.ne', log_one, mul_zero]

theorem reach_top : P.reach (5*P.R) = P.period/2 := by
  rw [reach, mul_div_cancel_right₀ _ P.radius_pos.ne', period]
  ring

theorem reach_mem {r : ℝ} (hr : r ∈ Icc P.R (5*P.R)) : P.reach r ∈ Icc 0 (P.period/2) := by
  have hR := P.radius_pos
  constructor
  · exact mul_nonneg hR.le (log_nonneg ((one_le_div hR).mpr hr.1))
  · rw [← P.reach_top]
    exact mul_le_mul_of_nonneg_left (log_le_log (div_pos (hR.trans_le hr.1) hR)
      (div_le_div_of_nonneg_right hr.2 hR.le)) hR.le

theorem height_profile (b : Bool) {r : ℝ} (hr : r ∈ Icc P.R (5*P.R)) :
    P.profile (P.heightTime b r) = r / P.R := by
  have hR := P.radius_pos
  have hm := P.reach_mem hr
  have he : exp (P.reach r / P.R) = r / P.R := by
    rw [reach, mul_div_cancel_left₀ _ hR.ne', exp_log (div_pos (hR.trans_le hr.1) hR)]
  rw [← he]
  unfold profile
  congr 2
  cases b
  · change min (P.reach r) (P.period - P.reach r) = _
    rw [min_eq_left (by linarith [hm.2])]
  · change min (P.period - P.reach r) (P.period - (P.period - P.reach r)) = _
    rw [min_eq_right (by linarith [hm.2]), sub_sub_cancel]

theorem k_step {ρ σ f g δ ε : ℝ} (hσ : 0 ≤ σ) (hs : σ ≤ 5) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (h : |ρ-σ| ≤ δ) (h' : |f-g| ≤ ε) : |P.k ρ f - P.k σ g| ≤ P.lam * (δ + 5*ε) := by
  have hl := P.hlam
  have hf0 : 0 < f := by linarith
  have hg0 : 0 < g := by linarith
  have he : P.k ρ f - P.k σ g = P.lam * ((ρ-σ)/f + σ*(g-f)/(f*g)) := by
    unfold k; field_simp; ring
  rw [he, abs_mul, abs_of_pos hl]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hl.le
  · rw [abs_div, abs_of_pos hf0]
    exact (div_le_self (abs_nonneg _) hf).trans h
  · rw [abs_div, abs_mul, abs_of_nonneg hσ, abs_of_pos (mul_pos hf0 hg0), abs_sub_comm]
    refine (div_le_self (by positivity) (by nlinarith)).trans ?_
    exact mul_le_mul hs h' (abs_nonneg _) (by norm_num)

variable {P} {v : E} {a : Motion.Axes v} {ℓ : ℝ} {hℓ : 0 < ℓ} {hT : 20*ℓ < P.period}
  {n : ℕ} {C : ℝ}

theorem Folded.quartic_step {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hf : ∀ s ∈ Icc (-P.period) P.period, ∀ t ∈ Icc (-P.period) P.period,
      |(P.smoothFactor ℓ hℓ hT).f s - (P.smoothFactor ℓ hℓ hT).f t| ≤ Λ * |s-t|)
    (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C) (i j : Y.I) (h : Y.G.c i j ≠ 0) :
    |Y.quartic i - Y.quartic j| ≤ P.lam * (1+10*Λ) * mesh n := by
  let F := P.smoothFactor ℓ hℓ hT
  have hp := P.period_pos
  have hl := P.hlam
  have hm := mesh_pos n
  have hR := P.radius_pos
  have hi := Y.in_shell i
  have hj := Y.in_shell j
  have mi := P.reach_mem hi
  have mj := P.reach_mem hj
  have bj : ‖lattice n (Y.site j)‖ / P.R ≤ 5 := (div_le_iff₀ hR).mpr hj.2
  have nj : 0 ≤ ‖lattice n (Y.site j)‖ / P.R := by positivity
  have hbd := fun t => (P.smooth_bounds hℓ hT t).1
  have finish : ∀ {δ ε : ℝ}, δ ≤ mesh n → ε ≤ 2*Λ*mesh n →
      |‖lattice n (Y.site i)‖/P.R - ‖lattice n (Y.site j)‖/P.R| ≤ δ →
      |F.f (Y.time i) - F.f (Y.time j)| ≤ ε →
      |Y.quartic i - Y.quartic j| ≤ P.lam * (1+10*Λ) * mesh n := by
    intro δ ε hδ hε h1 h2
    unfold Folded.quartic
    rw [show P.profile (Y.time i) = _ from P.height_profile _ hi,
      show P.profile (Y.time j) = _ from P.height_profile _ hj]
    refine (P.k_step nj bj (hbd _) (hbd _) h1 h2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hl.le
  by_cases hc : Y.copy i = Y.copy j
  · have ha : adj (Y.site i) (Y.site j) := by
      by_contra ha
      exact h (by rw [Y.same i j hc, ite_eq_right ha])
    have hd : |‖lattice n (Y.site i)‖ - ‖lattice n (Y.site j)‖| ≤ mesh n := by
      rw [abs_sub_comm]
      exact (abs_norm_sub_norm_le _ _).trans_eq (adj_dist n ha)
    have hs := (P.reach_step hi.1 hj.1).trans hd
    have ht : |Y.time i - Y.time j| ≤ mesh n := by
      unfold Folded.time
      rw [← hc]
      cases Y.copy i
      · exact hs
      · change |P.period - P.reach _ - (P.period - P.reach _)| ≤ _
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact hs
    have hti : Y.time i ∈ Icc (-P.period) P.period := by
      unfold Folded.time
      cases Y.copy i
      · exact ⟨by change _ ≤ P.reach _; linarith [mi.1],by change P.reach _ ≤ _; linarith [mi.2]⟩
      · exact ⟨by change _ ≤ P.period - P.reach _; linarith [mi.2],
          by change P.period - P.reach _ ≤ _; linarith [mi.1]⟩
    have htj : Y.time j ∈ Icc (-P.period) P.period := by
      unfold Folded.time
      cases Y.copy j
      · exact ⟨by change _ ≤ P.reach _; linarith [mj.1],by change P.reach _ ≤ _; linarith [mj.2]⟩
      · exact ⟨by change _ ≤ P.period - P.reach _; linarith [mj.2],
          by change P.period - P.reach _ ≤ _; linarith [mj.1]⟩
    refine finish (δ := mesh n) (ε := Λ * mesh n) le_rfl (by nlinarith) ?_
      ((hf _ hti _ htj).trans (mul_le_mul_of_nonneg_left ht hΛ))
    rw [← sub_div, abs_div, abs_of_pos hR]
    exact (div_le_self (abs_nonneg _) P.hR).trans hd
  · have ha : Y.site i = Y.site j ∧ ∃ z, adj (Y.site i) z ∧ lattice n z ∉ P.shell := by
      by_contra ha
      exact h (by rw [Y.cross i j hc, ite_eq_right ha])
    obtain ⟨he,z,haz,hz⟩ := ha
    have hd := (abs_norm_sub_norm_le (lattice n z) (lattice n (Y.site i))).trans_eq (adj_dist n haz)
    have hd' := abs_le.mp hd
    let t := P.reach ‖lattice n (Y.site i)‖
    have key : |F.f t - F.f (P.period - t)| ≤ 2*Λ*mesh n := by
      by_cases hlo : ‖lattice n z‖ < P.R
      · have h1 := (le_abs_self _).trans (P.reach_step hi.1 le_rfl)
        rw [P.reach_base, sub_zero, abs_of_nonneg (by linarith [hi.1])] at h1
        have hper : F.f (P.period - t) = F.f (-t) := by
          have := F.periodic (-t)
          simp only [Factor.f]
          rw [← this]; ring_nf
        rw [hper]
        refine (hf _ ⟨by linarith [mi.1],by linarith [mi.2]⟩ _ ⟨by linarith [mi.2],by linarith [mi.1]⟩).trans ?_
        rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg mi.1 mi.1)]
        nlinarith
      · have hhi : 5*P.R < ‖lattice n z‖ := by
          by_contra! hh
          exact hz ⟨not_lt.mp hlo,hh⟩
        have h1 := (le_abs_self _).trans (P.reach_step (r := 5*P.R) (by linarith) hi.1)
        rw [P.reach_top, abs_of_nonneg (by linarith [hi.2])] at h1
        refine (hf _ ⟨by linarith [mi.1],by linarith [mi.2]⟩ _ ⟨by linarith [mi.2],by linarith [mi.1]⟩).trans ?_
        rw [abs_sub_comm, abs_of_nonneg (by linarith [mi.2])]
        nlinarith
    refine finish (δ := 0) (ε := 2*Λ*mesh n) hm.le le_rfl (by rw [he, sub_self, abs_zero]) ?_
    unfold Folded.time
    rw [← he]
    cases hci : Y.copy i <;> cases hcj : Y.copy j
    · exact (hc (hci.trans hcj.symm)).elim
    · exact key
    · rw [abs_sub_comm]; exact key
    · exact (hc (hci.trans hcj.symm)).elim

/-- Seven labels at most are joined to a given one. -/
theorem Folded.degree (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C) (i : Y.I) :
    ((Finset.univ.filter fun j => Y.G.c i j ≠ 0).card : ℝ) ≤ 7 := by
  let N : Finset (Site × Bool) := insert (Y.site i,!Y.copy i)
    (Finset.univ.image fun p => (Y.site i + step p,Y.copy i))
  have hN : N.card ≤ 7 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3 × Bool)))
      (f := fun p => (Y.site i + step p,Y.copy i))
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    omega
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun j => Y.G.c i j ≠ 0) (t := N)
    (fun j => (Y.site j,Y.copy j)) ?_ Y.inj.injOn
  · exact_mod_cast h.trans hN
  intro j hj
  have hj' : Y.G.c i j ≠ 0 := (Finset.mem_filter.mp hj).2
  by_cases hc : Y.copy i = Y.copy j
  · have ha : adj (Y.site i) (Y.site j) := by
      by_contra ha
      exact hj' (by rw [Y.same i j hc, ite_eq_right ha])
    obtain ⟨p,hp⟩ := (adj_iff _ _).mp ha
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,Prod.ext hp.symm hc⟩)
  · have ha : Y.site i = Y.site j := by
      by_contra ha
      exact hj' (by rw [Y.cross i j hc, ite_eq_right fun h => ha h.1])
    exact Finset.mem_insert.mpr (Or.inl (Prod.ext ha.symm (Bool.eq_not_of_ne (Ne.symm hc))))

end Physical
end Ordered.Charts
end
