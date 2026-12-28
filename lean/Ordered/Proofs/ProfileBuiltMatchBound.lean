-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchFlat

/-! Bounds on the residual of the folded law, uniform in the mesh and in the parameter of the test. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField

variable (P : Charts.Physical) {v : E} (a : Motion.Axes v)

/-- Labels far from the interfaces in time are far from them in space. -/
theorem match_deep {n : ℕ} {c : ℝ} (Y : P.Folded a (factor P) n c) {j : Y.I}
    (h : 4 ≤ gap P.R (Y.time j)) :
    ‖Charts.Physical.lattice n (Y.site j)‖ ∈ Icc (P.R+4) (5*P.R-4) := by
  have hm : ‖Charts.Physical.lattice n (Y.site j)‖ ∈ Icc P.R (5*P.R) := (Y.member _ _).mp ⟨j,rfl,rfl⟩
  have hr := P.radius_pos
  have hR := P.hR
  unfold Charts.Physical.Folded.time Charts.Physical.heightTime at h
  set r := ‖Charts.Physical.lattice n (Y.site j)‖
  have hr0 : 0 < r := hr.trans_le hm.1
  let l := P.R*Real.log (r/P.R)
  have hT : P.period = 2*halfTime P.R := rfl
  have hT' : period P.R = 2*halfTime P.R := rfl
  have hh : halfTime P.R = P.R*Real.log 5 := rfl
  have hl0 : 0 ≤ l := mul_nonneg hr.le (Real.log_nonneg ((one_le_div hr).mpr hm.1))
  have hl1 : l ≤ halfTime P.R := by
    rw [hh]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      ((div_le_iff₀ hr).mpr hm.2)) hr.le
  have hkey : 4 ≤ l ∧ 4 ≤ halfTime P.R - l := by
    unfold gap at h
    have h₁ := h.trans (min_le_left _ _)
    have h₂ := h.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h₃ := h.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hc : (if Y.copy j = true then P.period - P.R*Real.log (r/P.R) else P.R*Real.log (r/P.R)) =
        P.period - l ∨ (if Y.copy j = true then P.period - P.R*Real.log (r/P.R) else
          P.R*Real.log (r/P.R)) = l := by
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with hc | hc <;> rw [hc] at h₁ h₂ h₃
    · rw [show P.period - l - period P.R = -l by rw [hT,hT']; ring,abs_neg,abs_of_nonneg hl0] at h₃
      rw [show P.period - l - halfTime P.R = halfTime P.R - l by rw [hT]; ring,
        abs_of_nonneg (by linarith)] at h₂
      exact ⟨h₃,h₂⟩
    · rw [abs_of_nonneg hl0] at h₁
      rw [abs_sub_comm,abs_of_nonneg (by linarith)] at h₂
      exact ⟨h₁,h₂⟩
  have hlog : Real.log (r/P.R) = l/P.R := by unfold l; field_simp
  have he : r = P.R*Real.exp (l/P.R) := by
    rw [← hlog,Real.exp_log (by positivity)]
    field_simp
  constructor
  · have h₁ := Real.add_one_le_exp (l/P.R)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hr.le
    have h₃ : P.R*(l/P.R+1) = l + P.R := by field_simp
    rw [he]
    linarith [hkey.1]
  · let u := (halfTime P.R - l)/P.R
    have hu : r * Real.exp u = 5*P.R := by
      rw [he,mul_assoc,← Real.exp_add]
      have hs : l/P.R + u = Real.log 5 := by
        unfold u
        rw [hh]
        field_simp
        ring
      rw [hs,Real.exp_log (by norm_num)]
      ring
    have h₁ := Real.add_one_le_exp u
    have h₂ : P.R*u = halfTime P.R - l := by unfold u; field_simp
    have h₃ : r*(u+1) ≤ 5*P.R := (mul_le_mul_of_nonneg_left h₁ hr0.le).trans_eq hu
    have h₄ : P.R*u ≤ r*u := mul_le_mul_of_nonneg_right hm.1 (div_nonneg (by linarith) hr.le)
    linarith [hkey.2]

/-- The resolvent of the folded graph is bounded between a point off the zone and a point of the
core of the test. Outside a flat ball about the core point it is largest next to the ball. -/
theorem match_far (c A₀ : ℝ) : ∃ M : ℝ, ∀ᶠ n in atTop, ∀ Y : P.Folded a (factor P) n c,
    Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀ → ∀ i j, ¬matchZone P a Y i →
      4 ≤ gap P.R (Y.time j) → 0 ≤ Y.valid.C i j ∧ Y.valid.C i j ≤ M := by
  have hρ : 20*width ≤ (1/4:ℝ) := by norm_num [width]
  have hr : 0 < (1/4:ℝ)/10 := by norm_num
  refine ⟨CubicWindow.Flat.compareConst A₀ ((1/4:ℝ)/10),?_⟩
  filter_upwards [Charts.Physical.cubic_mesh_limit.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < (1/4)/10/32))] with n hn Y hY i j hi hj
  let Bz := P.cubic_zone width_pos (width_small P) (Y.copy j) hρ
  have hsr : 32*QuarticField.mesh n ≤ (1/4:ℝ)/10 := by linarith
  have hs : 32*QuarticField.mesh n ≤ Bz.r := hsr
  have hd := match_deep P a Y hj
  have X := P.cubic_folded_flat Bz Y hs
  have hin : Y.CubicInner (Y.copy j) (P.zoneRadii (1/4)) j :=
    ⟨rfl,by linarith [hd.1],by linarith [hd.2]⟩
  have hroom := P.cubic_inner_room Bz Y hin
  refine ⟨CubicWindow.Flat.green_nn hY Y.valid i j,?_⟩
  rw [Y.valid.C_symm j i]
  refine X.outside hY Y.valid rfl hr (by linarith [hsr,QuarticField.mesh_pos n]) hroom i fun hnear => hi ?_
  have h₁ : CubicWindow.gap (QuarticField.mesh n) (CubicWindow.Flat.center (QuarticField.mesh n) Y.site j)
      (Y.site i) = ‖Charts.Physical.lattice n (Y.site i) - Charts.Physical.lattice n (Y.site j)‖^2 :=
    CubicWindow.gap_norm (QuarticField.mesh n) (Charts.Physical.lattice n (Y.site j)) (Y.site i)
  have h₂ := hnear.2
  rw [h₁] at h₂
  have h₃ := lt_of_pow_lt_pow_left₀ 2 hr.le h₂
  have h₄ := norm_sub_norm_le (Charts.Physical.lattice n (Y.site i)) (Charts.Physical.lattice n (Y.site j))
  have h₅ := norm_sub_norm_le (Charts.Physical.lattice n (Y.site j)) (Charts.Physical.lattice n (Y.site i))
  rw [norm_sub_rev] at h₅
  exact ⟨by linarith [hd.1],by linarith [hd.2]⟩

variable (hR : 8 ≤ P.R) {b : ℝ} (hb : 0 < b) (hb' : 4 ≤ b)

theorem match_dFlat_bound (lam mu : ℝ) : ∃ c : ℝ, ∀ x ∈ Icc (1/5:ℝ) 5, |dFlat lam mu x| ≤ c := by
  have hc : ContinuousOn (dFlat lam mu) (Icc (1/5) 5) := by
    unfold dFlat
    have hl : ContinuousOn Real.log (Icc (1/5:ℝ) 5) :=
      Real.continuousOn_log.mono fun x hx => ((by norm_num : (0:ℝ) < 1/5).trans_le hx.1).ne'
    fun_prop
  obtain ⟨c,h⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨c,fun x hx => by simpa using h x hx⟩

theorem match_abs_mul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

include hR hb' in
/-- One bound for all fine folded graphs, both tests and all parameters. -/
theorem matchResidual_bound (c A₀ Λ g₀ : ℝ) : ∃ M : ℝ, ∀ᶠ n in atTop,
    ∀ Y : P.Folded a (factor P) n c, Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀ →
      ∀ g : Coordinates → ℝ, (∀ x, |g x| ≤ g₀) → ∀ (x : ℝ) (w : Bool), x ∈ Icc (1:ℝ) 5 →
        P.LipProfile Λ (test (ramp P.R hb) x w) →
          ∀ i, |matchResidual P a Y g (test (ramp P.R hb) x w) i| ≤ M := by
  have hρ : 20*width ≤ (1/4:ℝ) := by norm_num [width]
  obtain ⟨M₀,h₀⟩ := P.cubic_bounds_zone a width_pos (width_small P) false hρ c A₀ Λ
  obtain ⟨M₁,h₁⟩ := P.cubic_bounds_zone a width_pos (width_small P) true hρ c A₀ Λ
  obtain ⟨M₂,hM₂,h₂⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ Y : P.Folded a (factor P) n c,
      Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀ → ∀ i j, ¬matchZone P a Y i →
        4 ≤ gap P.R (Y.time j) → 0 ≤ Y.valid.C i j ∧ Y.valid.C i j ≤ M := by
    obtain ⟨M,hM⟩ := match_far P a c A₀
    exact ⟨|M|,abs_nonneg _,hM.mono fun n h Y hY i j hi hj =>
      ⟨(h Y hY i j hi hj).1,(h Y hY i j hi hj).2.trans (le_abs_self _)⟩⟩
  obtain ⟨c₀,hc₀⟩ := match_dFlat_bound P.lam P.mu
  let V := (P.coordMeasure (factor P)).real univ
  let l := P.lam*5
  let N := max M₀ M₁
  have hl : 0 < P.lam := P.hlam
  refine ⟨max (c₀ + 12*l*N + 96*(l^2*N + l*N)) (g₀ + 96*l*(V*(2*l*M₂^3))),?_⟩
  filter_upwards [h₀,h₁,h₂] with n h₀ h₁ h₂ Y hY g hg x w hx hq i
  have hk (q : ℝ → ℝ) (hq : ∀ t ∈ Icc 0 (period P.R), q t ∈ Icc (1:ℝ) 5) (i : Y.I) :
      0 ≤ Y.quarticOf q i ∧ Y.quarticOf q i ≤ l := by
    have hf := P.smooth_bounds width_pos (width_small P) (Y.time i)
    have hr := hq _ (matchTime_mem P a Y i)
    have h0 : 0 ≤ P.lam * q (Y.time i) := mul_nonneg hl.le (zero_le_one.trans hr.1)
    exact ⟨div_nonneg h0 (zero_le_one.trans hf.1),(div_le_self h0 hf.1).trans
      (mul_le_mul_of_nonneg_left hr.2 hl.le)⟩
  have hkq := hk _ hq.range
  have hkp := hk P.profile (fun t ht => profile_mem P.radius_pos ht)
  by_cases hi : matchZone P a Y i
  · refine le_trans ?_ (le_max_left _ _)
    rw [matchResidual_in P a Y g _ hi]
    have hb₁ : |Y.valid.C i i - QuarticField.green n 0| ≤ N ∧
        |QuarticField.mesh n ^ 3 * (∑' z : QuarticField.Site, QuarticField.green n z ^ 3) -
          Y.G.row Y.valid.C 1 i| ≤ N ∧
        |Y.G.increment Y.valid.C (Y.quarticOf (test (ramp P.R hb) x w)) i| ≤ N := by
      have hz := (matchZone_iff P a Y i).mp hi
      cases hs : Y.copy i
      · rw [hs] at hz
        obtain ⟨e₁,e₂,e₃⟩ := h₀ Y hY i hz
        exact ⟨e₁.trans (le_max_left _ _),e₂.trans (le_max_left _ _),(e₃ _ hq).trans (le_max_left _ _)⟩
      · rw [hs] at hz
        obtain ⟨e₁,e₂,e₃⟩ := h₁ Y hY i hz
        exact ⟨e₁.trans (le_max_right _ _),e₂.trans (le_max_right _ _),(e₃ _ hq).trans (le_max_right _ _)⟩
    obtain ⟨e₁,e₂,e₃⟩ := hb₁
    have hkk := hkq i
    have ha : |Y.quarticOf (test (ramp P.R hb) x w) i| ≤ l := by rw [abs_of_nonneg hkk.1]; exact hkk.2
    have hp : P.profile (Y.time i) ∈ Icc (1:ℝ) 5 := profile_mem P.radius_pos (matchTime_mem P a Y i)
    have hd := hc₀ _ (show test (ramp P.R hb) x w (Y.time i) / P.profile (Y.time i) ∈ Icc (1/5:ℝ) 5 from by
      have hr := hq.range _ (matchTime_mem P a Y i)
      have hp0 := zero_lt_one.trans_le hp.1
      exact ⟨(div_le_div_iff₀ (by norm_num) hp0).mpr (by linarith [hr.1,hp.2]),
        (div_le_iff₀ hp0).mpr (by linarith [hr.2,hp.1])⟩)
    have h12 : |12 * Y.quarticOf (test (ramp P.R hb) x w) i| ≤ 12*l :=
      match_abs_mul (by norm_num) ha
    have hq2 : |Y.quarticOf (test (ramp P.R hb) x w) i ^ 2| ≤ l^2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    unfold Charts.Physical.bracket
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hd (match_abs_mul h12 e₁))) ?_)
    exact match_abs_mul (by norm_num) ((abs_add_le _ _).trans
      (add_le_add (match_abs_mul hq2 e₂) (match_abs_mul ha e₃)))
  · refine le_trans ?_ (le_max_right _ _)
    rw [matchResidual_out P a Y g _ hi]
    have hbuf : test (ramp P.R hb) x w (Y.time i) = P.profile (Y.time i) :=
      match_buffer P a Y hR hb hb' hi x w
    have hki : Y.quarticOf (test (ramp P.R hb) x w) i = Y.quartic i := by
      change P.k _ _ = P.k _ _
      rw [hbuf]
    have hinc : |Y.G.increment Y.valid.C (Y.quarticOf (test (ramp P.R hb) x w)) i -
        Y.G.increment Y.valid.C Y.quartic i| ≤ V*(2*l*M₂^3) := by
      unfold Mesh.increment
      rw [← Finset.sum_sub_distrib]
      have hv : ∑ j, Y.G.w j = V := by
        have hs := Y.cells.sum_eq (fun _ => 1)
        simp only [Y.exact,mul_one,integral_const,smul_eq_mul] at hs
        exact hs.symm
      rw [← hv,Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [hki]
      have he : Y.G.w j * (Y.quartic i - Y.quarticOf (test (ramp P.R hb) x w) j) * Y.valid.C i j ^ 3 -
          Y.G.w j * (Y.quartic i - Y.quartic j) * Y.valid.C i j ^ 3 =
          Y.G.w j * ((Y.quartic j - Y.quarticOf (test (ramp P.R hb) x w) j) * Y.valid.C i j ^ 3) := by ring
      rw [he,abs_mul,abs_of_pos (Y.valid.pos j)]
      refine mul_le_mul_of_nonneg_left ?_ (Y.valid.pos j).le
      by_cases hgap : gap P.R (Y.time j) ≤ b
      · have h0 : Y.quartic j - Y.quarticOf (test (ramp P.R hb) x w) j = 0 := by
          have ht : test (ramp P.R hb) x w (Y.time j) = P.profile (Y.time j) := by
            cases w
            · rfl
            · exact ramp_buffer P.R _ hb hgap x
          change P.k _ _ - P.k _ _ = 0
          rw [ht,sub_self]
        rw [h0,zero_mul,abs_zero]
        positivity
      · obtain ⟨hc,hc'⟩ := h₂ Y hY i j hi (by linarith [not_le.mp hgap])
        refine match_abs_mul ?_ ?_
        · have e₁ := hkp j
          have e₂ := hkq j
          change 0 ≤ Y.quartic j ∧ Y.quartic j ≤ l at e₁
          rw [abs_le]
          constructor <;> linarith [e₁.1,e₁.2,e₂.1,e₂.2]
        · rw [abs_of_nonneg (pow_nonneg hc 3)]
          exact pow_le_pow_left₀ hc hc' 3
    have hav := Y.cells.avg_bound Y.valid (ae_of_all _ hg) i
    have h96 : |96 * Y.quartic i| ≤ 96*l := by
      have e₁ := hkp i
      change 0 ≤ Y.quartic i ∧ Y.quartic i ≤ l at e₁
      exact match_abs_mul (by norm_num) (by rw [abs_of_nonneg e₁.1]; exact e₁.2)
    exact (abs_add_le _ _).trans (add_le_add hav (match_abs_mul h96 hinc))

end Ordered.Profile.Built
end
