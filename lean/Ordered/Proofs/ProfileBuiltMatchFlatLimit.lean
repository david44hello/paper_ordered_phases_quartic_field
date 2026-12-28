-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchBound

/-! Free limits of the folded graphs. On the zone the finite parts turn the lattice prescription into that of the ring, outside the cell average carries the limit for the base. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField RingModes.Model
open Annular.Data (fill limit_congr constant_limit)

variable (P : Charts.Physical) {v : E} (a : Motion.Axes v)

theorem match_zone_arc {ρ : ℝ} (hρ : 20*width ≤ ρ) (s : Bool) {x : Coordinates}
    (hx : x ∈ P.zoneOf ρ s) : P.clock x ∈ P.arcs width := by
  have h := (P.matchSide_zone (Motion.axes (v := EuclideanSpace.single 0 1) (by simp)) s width_pos
    (width_small P) hρ hx).1
  rw [Charts.Physical.matchSide_time] at h
  cases s
  · exact Or.inl h
  · have h' : P.period - P.clock x ∈ Ioo width (P.period/2 - width) := h
    exact Or.inr ⟨by linarith [h'.2],by linarith [h'.1]⟩

/-- Off the zone in coordinates, the test is the physical profile. -/
theorem match_buffer_time {b : ℝ} (hR : 8 ≤ P.R) (hb : 0 < b) (hb' : 4 ≤ b) (x : ℝ) (w : Bool) {t : ℝ}
    (ht : t ∈ Icc 0 P.period) (h : P.R * P.profile t ∉ P.zoneRadii (1/4)) :
    test (ramp P.R hb) x w t = P.profile t := by
  cases w
  · rfl
  have hr := P.radius_pos
  refine ramp_buffer P.R t hb (le_trans ?_ hb') x
  let m := min t (P.period - t)
  have hp : P.profile t = Real.exp (m/P.R) := rfl
  have hT : P.period = 2*halfTime P.R := rfl
  have hT' : period P.R = 2*halfTime P.R := rfl
  have hm0 : 0 ≤ m := le_min ht.1 (by linarith [ht.2])
  have hm1 : m ≤ halfTime P.R := by
    have h1 : m ≤ t := min_le_left _ _
    have h2 : m ≤ P.period - t := min_le_right _ _
    linarith
  have key : m ≤ 1 ∨ halfTime P.R - m ≤ 1 := by
    by_cases h1 : P.R + 1/4 < P.R * P.profile t
    · right
      have h2 : 5*P.R - 1/4 ≤ P.R * P.profile t := not_lt.mp fun h2 => h ⟨h1,h2⟩
      let u := (halfTime P.R - m)/P.R
      have hu : Real.exp (m/P.R) = 5 * Real.exp (-u) := by
        have he : m/P.R = Real.log 5 + -u := by
          have hh : halfTime P.R = P.R*Real.log 5 := rfl
          unfold u
          rw [hh]
          field_simp
          ring
        rw [he,Real.exp_add,Real.exp_log (by norm_num)]
      rw [hp,hu] at h2
      have h3 := Real.add_one_le_exp u
      have h4 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      have h5 := Real.exp_pos u
      have h6 : (5*P.R - 1/4) * Real.exp u ≤ 5*P.R := by
        calc _ ≤ P.R * (5*Real.exp (-u)) * Real.exp u := mul_le_mul_of_nonneg_right h2 h5.le
          _ = 5*P.R*(Real.exp (-u) * Real.exp u) := by ring
          _ = _ := by rw [h4,mul_one]
      have h7 : (5*P.R - 1/4) * (u+1) ≤ 5*P.R :=
        (mul_le_mul_of_nonneg_left h3 (by linarith)).trans h6
      have h8 : P.R*u = halfTime P.R - m := by unfold u; field_simp
      have hu0 : 0 ≤ u := div_nonneg (by linarith) hr.le
      rw [← h8]
      nlinarith
    · left
      have h2 := Real.add_one_le_exp (m/P.R)
      have h3 : P.R*(m/P.R + 1) ≤ P.R*P.profile t := mul_le_mul_of_nonneg_left h2 hr.le
      have h4 : P.R*(m/P.R + 1) = m + P.R := by field_simp
      linarith [not_lt.mp h1]
  unfold Collars.gap
  rcases le_total t (P.period - t) with hc | hc
  · have hmt : m = t := min_eq_left hc
    rcases key with h1 | h1
    · refine (min_le_left _ _).trans ?_
      rw [abs_of_nonneg ht.1]
      linarith
    · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      rw [abs_sub_comm,abs_of_nonneg (by linarith)]
      linarith
  · have hmt : m = P.period - t := min_eq_right hc
    rcases key with h1 | h1
    · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      rw [hT',abs_sub_comm,abs_of_nonneg (by linarith [ht.2])]
      linarith
    · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      rw [abs_of_nonneg (by linarith)]
      linarith

variable (S : P.HeatFamily (factor P)) {c A₀ : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
  (Y : ∀ i, P.Folded a (factor P) (n i) c)
  (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)
  (hop : ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ i,
      (((Y i).cells.embedded t).diff (S.kernel t)).Small (P.coordMeasure (factor P)) (δ i))
  {d b₀ : ℝ} (hd : (P.coordMeasure (factor P)).real univ ≤ d) (hu : P.lam*5 ≤ d) (h₀ : 0 < b₀)
  (hb₀ : b₀*25 ≤ P.lam) (g : Coordinates → ℝ)
  {Λ : ℝ} {q : ℕ → ℝ → ℝ} {r : ℝ → ℝ} (hq : MatchTests P Λ q r)
  (he : ∀ i, (Y i).G.energy ((Y i).quarticOf (q i)) ≤ d)
  (hr : ∀ i j, |matchResidual P a (Y i) g (q i) j| ≤ d)

abbrev matchFoldeds (i : ℕ) :=
  matchFolded P a (Y i) g hd hu h₀ hb₀ (hY i) (hq.each i) (he i) (hr i)

include hop in
theorem matchFolded_operator :
    ScaleEvolution.Grid.OperatorLimit (matchFoldeds P a Y hY hd hu h₀ hb₀ g hq he hr) S.kernel :=
  ⟨fun i j => (Y i).exact j,hop⟩

include hn hq in
theorem matchFolded_coupling : Converges (P.coordMeasure (factor P))
    (fun i x => (Y i).quarticOf (q i) ((Y i).vertex x))
    (fun x => P.k (r (P.clock x)) ((factor P).f (P.clock x))) :=
  Converges.ae (fun i => (Y i).cells.step ((Y i).quarticOf (q i))) (ae_of_all _ fun x =>
    P.quartic_limit_zone a width_pos (width_small P) hn Y hq.each
      (fun _ ht => hq.lim.tendsto_at ht) x)

include hn hY hop hd hu h₀ hb₀ hq he hr in
theorem matchFolded_increment : Converges (P.coordMeasure (factor P))
    (fun i x => (Y i).G.increment (Y i).valid.C ((Y i).quarticOf (q i)) ((Y i).vertex x))
    (matchCorrection P width_pos (width_small P) S r) := by
  let H := matchFoldeds P a Y hY hd hu h₀ hb₀ g hq he hr
  have hp := (matchFolded_operator P a S Y hY hop hd hu h₀ hb₀ g hq he hr).heat _ S.measurable S.half
  exact (Cells.increment_mean_limit (fun i => (Y i).cells) (fun i => (Y i).exact)
    (fun i => (H i).mesh.blocks) (fun _ => rfl)
    (fun x => P.quartic_limit_zone a width_pos (width_small P) hn Y hq.each
      (fun _ ht => hq.lim.tendsto_at ht) x) hp.raw).conv one_ne_zero

/-- The physical value of the finite part at almost every point of the zone. -/
def matchDiagLimit (D₁ : Coordinates → ℝ) (x : Coordinates) : ℝ :=
  D₁ x - P.B (P.profile (P.clock x)) / P.profile (P.clock x)
def matchCubeLimit (D₃ : Coordinates → ℝ) (x : Coordinates) : ℝ :=
  D₃ x + P.J (P.profile (P.clock x))

theorem match_window_meas {n : ℕ} (Y : P.Folded a (factor P) n c) (ρ : ℝ) (s : Bool) :
    MeasurableSet (Y.windowOf ρ s) := by
  have h : Y.windowOf ρ s = (fun x => if Y.InnerOf ρ s (Y.cells.site x) then (1:ℝ) else 0) ⁻¹' {1} := by
    ext x
    change Y.InnerOf ρ s (Y.cells.site x) ↔ (if Y.InnerOf ρ s (Y.cells.site x) then (1:ℝ) else 0) = 1
    by_cases hx : Y.InnerOf ρ s (Y.cells.site x) <;> simp [hx]
  rw [h]
  exact Y.cells.step (fun i => if Y.InnerOf ρ s i then (1:ℝ) else 0) (measurableSet_singleton 1)

/-- On the zone the lattice prescription with the finite parts is that of the ring. -/
theorem match_zone_mass {D₁ D₃ : Coordinates → ℝ} {r : ℝ → ℝ} (hr0 : ∀ t ∈ Icc 0 P.period, 0 < r t)
    (s : Bool) {x : Coordinates} (hx : x ∈ P.zoneOf (1/4) s) :
    let K := P.k (r (P.clock x)) ((factor P).f (P.clock x))
    (dFlat P.lam P.mu (K/P.lam) + 12*K*matchDiagLimit P D₁ x + 96*Charts.Physical.bracket K
      (matchCubeLimit P D₃ x) (matchCorrection P width_pos (width_small P) S r x))/2 =
      matchMass P width_pos (width_small P) S D₁ D₃ r x := by
  have ha := match_zone_arc P (by norm_num [width] : 20*width ≤ (1/4:ℝ)) s hx
  have hf : (factor P).f (P.clock x) = P.profile (P.clock x) :=
    P.smooth_exact width_pos (width_small P) ha
  have hv : (factor P).potential (P.clock x) = P.V (P.profile (P.clock x)) :=
    P.smooth_potential width_pos (width_small P) ha
  have hp : 0 < P.profile (P.clock x) := Real.exp_pos _
  have hq := hr0 _ (match_clock_mem x)
  have hk : P.k (r (P.clock x)) (P.profile (P.clock x)) / P.lam =
      r (P.clock x) / P.profile (P.clock x) := by
    have := P.hlam.ne'
    unfold Charts.Physical.k
    field_simp
  dsimp only
  change _ = P.ringE (r (P.clock x)) ((factor P).f (P.clock x)) ((factor P).potential (P.clock x))
    (D₁ x) (Charts.Physical.bracket (P.k (r (P.clock x)) ((factor P).f (P.clock x))) (D₃ x)
      (matchCorrection P width_pos (width_small P) S r x)) / 2
  rw [hf,hv,P.match_finite_parts hq hp,hk]
  unfold Charts.Physical.cubicE Charts.Physical.bracket matchDiagLimit matchCubeLimit
  change _ = (dFlat P.lam P.mu (r (P.clock x) / P.profile (P.clock x)) + _ + _)/2
  ring

end Ordered.Profile.Built
end
