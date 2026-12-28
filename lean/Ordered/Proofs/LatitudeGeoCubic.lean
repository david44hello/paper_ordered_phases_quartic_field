-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicBand

/-! Diagonal and cube on the exact window against the infinite lattice. The window of the paper is a band of the first copy, see LatitudeGeoCubicBand. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

variable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT))
    {C A₀ : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (Y : ∀ i, P.Folded a (P.smoothFactor ℓ hℓ hT) (n i) C)
    (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)
    (hop : ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ i,
      (((Y i).cells.embedded t).diff (S.kernel t)).Small
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (δ i))

/-- The window of the paper as a band of the first copy. -/
def cubic_printed : P.CubicBand (P.smoothFactor ℓ hℓ hT) false (Ioo (8/5*P.R) (4*P.R)) where
  r := P.R/30
  lo := 6/5*P.R
  hi := 25/6*P.R
  pos := div_pos P.radius_pos (by norm_num)
  low := by linarith [P.radius_pos]
  high := by linarith [P.radius_pos]
  inside r hr := ⟨by linarith [hr.1,P.radius_pos],by linarith [hr.2,P.radius_pos]⟩
  value z hz := by
    obtain ⟨h1,h2⟩ := P.flat_value hℓ hT (z := z) hz
    exact ⟨h1.trans h2.symm,h2⟩

theorem cubic_zoneSet : P.cubic_set false (Ioo (8/5*P.R) (4*P.R)) = P.zoneSet := by
  have hr := P.radius_pos
  ext x
  unfold cubic_set zoneSet arc
  simp only [Set.mem_ofPred_eq,decide_eq_false_iff_not,not_lt,Set.mem_Ioo]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    have h4 : P.profile (P.clock x) < 4 := by nlinarith
    refine ⟨⟨by nlinarith,h4⟩,lt_of_le_of_ne h3 fun h => ?_⟩
    have h5 : P.profile (P.clock x) = 5 := by
      rw [h,profile,show min (P.period/2) (P.period-P.period/2) = P.R*log 5 by
        rw [min_eq_left (by linarith)]; unfold period; ring,mul_div_cancel_left₀ _ hr.ne',exp_log (by norm_num)]
    linarith
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨⟨by nlinarith,by nlinarith⟩,h3.le⟩

theorem cubic_bounds (C A₀ : ℝ) : ∃ M : ℝ, ∀ᶠ n in atTop,
    ∀ Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C,
      Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀ → ∀ i, Y.Inner i →
        |Y.valid.C i i - QuarticField.green n 0| ≤ M ∧
        |mesh n ^ 3 * (∑' z : Site, QuarticField.green n z ^ 3) - Y.G.row Y.valid.C 1 i| ≤ M ∧
        |Y.G.increment Y.valid.C Y.quartic i| ≤ M := by
  obtain ⟨M,hM⟩ := P.cubic_window_bounds a (P.cubic_printed hℓ hT) C A₀ (5*|P.lam|) 0 le_rfl
  refine ⟨M,hM.mono fun n h Y hp i hi => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h Y hp i hi
  have hflat (j : Y.I) (hj : Y.copy j = false) (hz : ‖lattice n (Y.site j)‖ ∈ Ioo (6/5*P.R) (25/6*P.R)) :
      Y.quartic j = P.lam := by
    obtain ⟨h4,h5⟩ := P.flat_value hℓ hT (z := lattice n (Y.site j)) hz
    unfold Folded.quartic Folded.time
    rw [hj,h4.trans h5.symm]
    exact P.k_physical (exp_pos _)
  refine ⟨h1,h2,h3 Y.quartic (fun j => ?_) fun j k hj hk hzj hzk => ?_⟩
  · have h4 := Y.quartic_range j
    have h5 := (P.smooth_bounds hℓ hT (Y.time j)).1
    unfold Folded.quartic k
    rw [abs_div,abs_mul,abs_of_pos (by linarith : 0 < (P.smoothFactor ℓ hℓ hT).f (Y.time j)),
      abs_of_pos (by linarith [h4.1] : 0 < P.profile (Y.time j)),div_le_iff₀ (by linarith)]
    have h6 := mul_le_mul_of_nonneg_left h4.2 (abs_nonneg P.lam)
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 5*|P.lam|)
    linarith
  · rw [hflat j hj hzj,hflat k hk hzk]
    simp

include hn in
theorem cubic_printed_window : ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), ∀ᶠ i in atTop,
    x ∈ (Y i).cubicWindow false (Ioo (8/5*P.R) (4*P.R)) ↔ x ∈ P.cubic_set false (Ioo (8/5*P.R) (4*P.R)) := by
  rw [P.cubic_zoneSet]
  exact P.window_limit a hℓ hT hn Y

include hn hY hop

theorem cubic_diagonal : ∃ D : Coordinates → ℝ, Measurable D ∧
    Converges (P.coordMeasure (P.smoothFactor ℓ hℓ hT))
      (fun i => (Y i).window.indicator (Y i).delta) (P.zoneSet.indicator D) ∧
    HasDiagonal (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) P.zoneSet
      (fun x => P.resolvent S x - P.flatPair a x.1 x.2) D := by
  have h := P.cubic_diagonal_band (P.cubic_printed hℓ hT) S hn Y hY hop (P.cubic_printed_window a hℓ hT hn Y)
  rw [P.cubic_zoneSet] at h
  exact h

theorem cubic_cube :
    (∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), x ∈ P.zoneSet →
      Integrable (P.flatCubic a (P.smoothFactor ℓ hℓ hT) S x)
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT))) ∧
    Converges (P.coordMeasure (P.smoothFactor ℓ hℓ hT))
      (fun i => (Y i).window.indicator (Y i).cube)
      (P.zoneSet.indicator fun x =>
        (∫ y, P.flatCubic a (P.smoothFactor ℓ hℓ hT) S x y
          ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) + P.flatTail a x) := by
  have h := P.cubic_cube_band (P.cubic_printed hℓ hT) S hn Y hY hop (P.cubic_printed_window a hℓ hT hn Y)
  rw [P.cubic_zoneSet,P.flatCubicOf_false a] at h
  exact h

end Ordered.Charts.Physical
end
