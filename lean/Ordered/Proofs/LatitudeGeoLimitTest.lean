-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoLimitCase

/-! Consistency of the folded graphs with the metric Laplacian on all separated tests, in the form sense and uniformly over functions of bounded energy. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable {P : Physical} {v : E} (a : Motion.Axes v) (F : Factor P)

/-- The form against a sampled test converges to the pairing with its metric Laplacian. -/
def Consistent (χ : Twice) (Y : Angular) (C : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ n, mesh n < δ → ∀ (Z : P.Folded a F n C) (u : Z.I → ℝ),
    |Z.G.form u (Z.sample χ.f Y) -
      Z.G.pair u (fun i => P.source F (Z.copy i) χ Y (Z.pos i))| ≤ ε * Z.size u

variable {a F}

theorem rim_choice {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ ρ > 0, K * √(P.rimMass a F (2*ρ)) ≤ ε := by
  obtain ⟨r,hr,h⟩ := P.rim_small a F (ε := (ε/(K+1))^2) (by positivity)
  refine ⟨r/2, by positivity, ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have h1 := sqrt_le_sqrt h
  rw [sqrt_sq (by positivity)] at h1
  refine (mul_le_mul_of_nonneg_left h1 hK).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- A test which vanishes on both spheres. -/
theorem consistent_zero (χ : Twice) (hχ : Function.Periodic χ.f P.period) (h0 : χ.f 0 = 0)
    (h1 : χ.f (P.period/2) = 0) (Y : Angular) (C : ℝ) : Consistent a F χ Y C := by
  intro ε hε
  obtain ⟨K,hK,h⟩ := form_limit a (F := F) χ hχ Y C
  obtain ⟨ρ,hρ,hr⟩ := rim_choice (a := a) (F := F) hK (show 0 < ε/3 by positivity)
  obtain ⟨d,hd,h2⟩ := h (Twice.const 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
    (fun _ => zero_mul _) ρ hρ (fun _ _ _ _ => rfl) (ε/3) (by positivity)
  obtain ⟨d',hd',h3⟩ := miss_small a (F := F) χ hχ h0 h1 Y C (show 0 < ε/3 by positivity)
  refine ⟨min d d', lt_min hd hd', fun n hn Z u => ?_⟩
  rw [lt_min_iff] at hn
  have a1 := h2 n hn.1 Z u
  have a2 := h3 n hn.2 Z u
  have hs := Z.size_nn u
  have a3 := mul_le_mul_of_nonneg_right hr hs
  change |_ + mesh n * (∑ i, u i * Z.miss (fun _ => 1) χ.f Y i) - _| ≤ _ at a1
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

def Twice.ofSmooth {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Twice where
  f := f
  f₁ := deriv f
  f₂ := deriv (deriv f)
  first t := (hf.differentiable (by norm_num) t).hasDerivAt
  second t := (((contDiff_succ_iff_deriv (n := 1)).mp (by simpa using! hf)).2.2.differentiable
    (by norm_num) t).hasDerivAt
  cont := ((contDiff_succ_iff_deriv (n := 1)).mp (by simpa using! hf)).2.2.continuous_deriv le_rfl

def Twice.sub (U V : Twice) : Twice where
  f t := U.f t - V.f t
  f₁ t := U.f₁ t - V.f₁ t
  f₂ t := U.f₂ t - V.f₂ t
  first t := (U.first t).sub (V.first t)
  second t := (U.second t).sub (V.second t)
  cont := U.cont.sub V.cont

/-- The squared sine of twice the angular time. It vanishes exactly on the two spheres. -/
def wing (P : Physical) (t : ℝ) := sin (2*π*t/P.period)^2

theorem wing_smooth : ContDiff ℝ 2 (wing P) := by unfold wing; fun_prop

theorem wing_flip (t : ℝ) : wing P (P.period - t) = wing P t := by
  have := P.period_pos.ne'
  unfold wing
  rw [show 2*π*(P.period - t)/P.period = 2*π - 2*π*t/P.period by field_simp, sin_two_pi_sub, neg_sq]

theorem wing_time (b : Bool) (r : ℝ) : wing P (P.heightTime b r) = wing P (P.heightTime false r) := by
  cases b
  · rfl
  · rw [time_flip, wing_flip]

theorem wing_close {h : ℝ} (hh : h ≤ P.R/8) {z : E} (hz : Close P h z) (b : Bool) :
    wing P (P.heightTime b ‖z‖) ≤ (8*π*h/P.period)^2 := by
  have hT := P.period_pos
  obtain ⟨t₀,ht,s,hs,he⟩ := close_time hh hz
  rw [wing_time, he]
  have h1 : wing P (t₀ + s) = sin (2*π*s/P.period)^2 := by
    unfold wing
    rcases ht with rfl | rfl
    · rw [zero_add]
    · rw [show 2*π*(P.period/2 + s)/P.period = 2*π*s/P.period + π by field_simp; ring,
        sin_add_pi, neg_sq]
  rw [h1, ← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine abs_sin_le_abs.trans ?_
  rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos two_pi_pos]
  apply div_le_div_of_nonneg_right _ hT.le
  nlinarith [mul_le_mul_of_nonneg_left hs two_pi_pos.le]

theorem wing_pos {z : E} (h1 : P.R < ‖z‖) (h2 : ‖z‖ < 5*P.R) :
    0 < wing P (P.heightTime false ‖z‖) := by
  have hR := P.radius_pos
  have hT := P.period_pos
  have a1 : 0 < P.heightTime false ‖z‖ := by
    simp only [heightTime, Bool.false_eq_true, ite_false]
    exact mul_pos hR (log_pos ((one_lt_div hR).mpr h1))
  have a2 : P.heightTime false ‖z‖ < P.period/2 := by
    simp only [heightTime, Bool.false_eq_true, ite_false]
    unfold period
    have : log (‖z‖/P.R) < log 5 := log_lt_log (div_pos (by linarith) hR)
      ((div_lt_iff₀ hR).mpr h2)
    nlinarith
  apply sq_pos_of_pos
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hT]
  nlinarith [mul_lt_mul_of_pos_left a2 two_pi_pos]

/-- A radial cutoff with its transition inside a small wing. -/
theorem exists_cut {ρ : ℝ} (hρ : 0 < ρ) : ∃ ξ : Twice, (∀ t, 0 ≤ ξ.f t ∧ ξ.f t ≤ 1) ∧
    (∀ t, 1/2 < wing P t → ξ.f₁ t = 0) ∧
    (∀ b, ∀ z ∈ P.shell, z ∉ P.rim ρ → ξ.f (P.heightTime b ‖z‖) = 1) ∧
    ∃ h > 0, ∀ b, ∀ z, Close P h z → ξ.f (P.heightTime b ‖z‖) = 0 := by
  have hR := P.radius_pos
  have hT := P.period_pos
  have hc : ContinuousOn (fun z : E => wing P (P.heightTime false ‖z‖))
      (collar (P.R+ρ) (5*P.R-ρ)) :=
    (wing_smooth.continuous.comp_continuousOn (time_cont false)).mono
      (collar_ne (by linarith))
  obtain ⟨m,hm,hlow⟩ := (collar_compact (P.R+ρ) (5*P.R-ρ)).exists_forall_le' hc (a := 0)
    fun z hz => wing_pos (by linarith [hz.1]) (by linarith [hz.2])
  let η := min (1/4) (m/2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos hm)
  have hη1 : η ≤ 1/4 := min_le_left _ _
  have hη2 : η ≤ m/2 := min_le_right _ _
  let f (t : ℝ) := smoothTransition (wing P t/η - 1)
  have hf : ContDiff ℝ 2 f := smoothTransition.contDiff.comp ((wing_smooth.div_const η).sub contDiff_const)
  refine ⟨Twice.ofSmooth hf, fun t => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun t ht => ?_, fun b z hz hr => ?_, ?_⟩
  · have h1 : f =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [(wing_smooth (P := P)).continuous.continuousAt.eventually (lt_mem_nhds ht)] with s hs
      apply smoothTransition.one_of_one_le
      rw [le_sub_iff_add_le, le_div_iff₀ hη]
      linarith
    change deriv f t = 0
    rw [h1.deriv_eq, deriv_const]
  · apply smoothTransition.one_of_one_le
    have h1 : z ∈ collar (P.R+ρ) (5*P.R-ρ) := by
      change ¬(_ ∨ _) at hr
      push Not at hr
      exact hr
    have h2 := hlow z h1
    rw [wing_time, le_sub_iff_add_le, le_div_iff₀ hη]
    linarith
  · let h := min (P.R/8) (√η * P.period/(8*π))
    have hh : 0 < h := lt_min (by positivity) (by positivity)
    refine ⟨h, hh, fun b z hz => ?_⟩
    apply smoothTransition.zero_of_nonpos
    have h1 := wing_close (min_le_left _ _) hz b
    have h2 : 8*π*h/P.period ≤ √η := by
      rw [div_le_iff₀ hT]
      have h3 : h ≤ √η * P.period/(8*π) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
    have h4 := pow_le_pow_left₀ (by positivity) h2 2
    rw [sq_sqrt hη.le] at h4
    rw [sub_nonpos, div_le_one hη]
    exact h1.trans h4

/-- A test which is constant in time near both spheres. -/
theorem consistent_flat (χ : Twice) (hχ : Function.Periodic χ.f P.period)
    (hf : ∀ t, wing P t ≤ 1/2 → χ.f₁ t = 0) (Y : Angular) (C : ℝ) : Consistent a F χ Y C := by
  intro ε hε
  obtain ⟨K,hK,h⟩ := form_limit a (F := F) χ hχ Y C
  obtain ⟨ρ,hρ,hr⟩ := rim_choice (a := a) (F := F) hK (show 0 < ε/2 by positivity)
  obtain ⟨ξ,h01,hd1,hone,r,hr0,hzero⟩ := exists_cut (P := P) hρ
  obtain ⟨d,hd,h2⟩ := h ξ h01 (fun t => by
    rcases le_or_gt (wing P t) (1/2) with ht | ht
    · rw [hf t ht, mul_zero]
    · rw [hd1 t ht, zero_mul]) ρ hρ hone (ε/2) (by positivity)
  refine ⟨min d (r/2), lt_min hd (by positivity), fun n hn Z u => ?_⟩
  rw [lt_min_iff] at hn
  have a1 := h2 n hn.1 Z u
  have hs := Z.size_nn u
  have a3 := mul_le_mul_of_nonneg_right hr hs
  simp only [Z.miss_zero χ.f Y (by linarith [hn.2] : 2*mesh n ≤ r) hzero, mul_zero,
    Finset.sum_const_zero, add_zero] at a1
  linarith

/-- A periodic plateau function, one at time zero and zero at half the period. -/
def plateau (P : Physical) (t : ℝ) := smoothTransition (1/2 + cos (2*π*t/P.period))

theorem plateau_smooth : ContDiff ℝ 2 (plateau P) :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem plateau_flat {t : ℝ} (ht : wing P t ≤ 1/2) : deriv (plateau P) t = 0 := by
  have hc : Continuous fun t => cos (2*π*t/P.period) := by fun_prop
  have h1 : 1/2 ≤ cos (2*π*t/P.period)^2 := by
    have := sin_sq_add_cos_sq (2*π*t/P.period)
    unfold wing at ht; linarith
  rcases le_total 0 (cos (2*π*t/P.period)) with h0 | h0
  · have h2 : 1/2 < cos (2*π*t/P.period) := by nlinarith
    have h3 : plateau P =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h2)] with s hs
      exact smoothTransition.one_of_one_le (by linarith)
    rw [h3.deriv_eq, deriv_const]
  · have h2 : cos (2*π*t/P.period) < -(1/2) := by nlinarith
    have h3 : plateau P =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h2)] with s hs
      exact smoothTransition.zero_of_nonpos (by linarith)
    rw [h3.deriv_eq, deriv_const]

theorem plateau_periodic : Function.Periodic (plateau P) P.period := fun t => by
  have := P.period_pos.ne'
  unfold plateau
  rw [show 2*π*(t + P.period)/P.period = 2*π*t/P.period + 2*π by field_simp, cos_add_two_pi]

/-- All separated tests. -/
theorem consistent (χ : Twice) (hχ : Function.Periodic χ.f P.period) (Y : Angular) (C : ℝ) :
    Consistent a F χ Y C := by
  have hT := P.period_pos.ne'
  let g (t : ℝ) := χ.f 0 * plateau P t + χ.f (P.period/2) * (1 - plateau P t)
  have hg : ContDiff ℝ 2 g := (contDiff_const.mul plateau_smooth).add
    (contDiff_const.mul (contDiff_const.sub plateau_smooth))
  let α := Twice.ofSmooth hg
  have hα : Function.Periodic α.f P.period := fun t => by
    change g _ = g _
    simp only [g, plateau_periodic t]
  have hflat (t : ℝ) (ht : wing P t ≤ 1/2) : α.f₁ t = 0 := by
    have h1 : HasDerivAt (plateau P) 0 t := by
      rw [← plateau_flat ht]
      exact (plateau_smooth.differentiable (by norm_num) t).hasDerivAt
    have h2 := (h1.const_mul (χ.f 0)).add (((h1.const_sub 1)).const_mul (χ.f (P.period/2)))
    change deriv g t = 0
    refine (HasDerivAt.deriv (f := g) h2).trans (by ring)
  have p0 : plateau P 0 = 1 := smoothTransition.one_of_one_le (by simp)
  have p1 : plateau P (P.period/2) = 0 := by
    apply smoothTransition.zero_of_nonpos
    rw [show 2*π*(P.period/2)/P.period = π by field_simp, cos_pi]
    norm_num
  let β := χ.sub α
  have hβ : Function.Periodic β.f P.period := fun t => by
    change χ.f _ - α.f _ = χ.f _ - α.f _
    rw [hχ, hα]
  have b0 : β.f 0 = 0 := by
    change χ.f 0 - g 0 = 0
    simp only [g, p0]; ring
  have b1 : β.f (P.period/2) = 0 := by
    change χ.f (P.period/2) - g (P.period/2) = 0
    simp only [g, p1]; ring
  intro ε hε
  obtain ⟨d,hd,h1⟩ := consistent_flat (a := a) (F := F) α hα hflat Y C (ε/2) (by positivity)
  obtain ⟨d',hd',h2⟩ := consistent_zero (a := a) (F := F) β hβ b0 b1 Y C (ε/2) (by positivity)
  refine ⟨min d d', lt_min hd hd', fun n hn Z u => ?_⟩
  rw [lt_min_iff] at hn
  have k1 := h1 n hn.1 Z u
  have k2 := h2 n hn.2 Z u
  have e1 : Z.G.form u (Z.sample χ.f Y) =
      Z.G.form u (Z.sample α.f Y) + Z.G.form u (Z.sample β.f Y) := by
    unfold Mesh.form
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Folded.sample, wave, β, Twice.sub]
    ring
  have e2 : Z.G.pair u (fun i => P.source F (Z.copy i) χ Y (Z.pos i)) =
      Z.G.pair u (fun i => P.source F (Z.copy i) α Y (Z.pos i)) +
      Z.G.pair u (fun i => P.source F (Z.copy i) β Y (Z.pos i)) := by
    unfold Mesh.pair
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [source, β, Twice.sub]
    ring
  rw [e1, e2]
  rw [abs_le] at k1 k2 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

end Ordered.Charts.Physical
end
