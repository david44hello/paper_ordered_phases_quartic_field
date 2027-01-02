-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicBand
public import Ordered.Proofs.LatitudeGeoZoneGrid
public import Ordered.Proofs.LatitudeGeoZoneSample

/-! Diagonal, cube and increment rows on the general zone of either copy, as a band of width ρ/10 around it. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  {ρ : ℝ} (s : Bool)

/-- The general zone as a band. -/
def cubic_zone (hρ : 20*ℓ ≤ ρ) : P.CubicBand (P.smoothFactor ℓ hℓ hT) s (P.zoneRadii ρ) where
  r := ρ/10
  lo := P.R+ρ/2
  hi := 5*P.R-ρ/2
  pos := by linarith
  low := by linarith
  high := by linarith
  inside r hr := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  value z hz := by
    obtain ⟨h1,h2⟩ := P.zone_value hℓ hT hρ s (z := z) hz
    exact ⟨h1.trans h2.symm,h2⟩

theorem cubic_log_lipschitz {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : |log x - log y| ≤ |x-y| := by
  have key (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : log x - log y ≤ |x-y| := by
    have h1 := log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy))
    rw [log_div (by linarith) (by linarith)] at h1
    have h2 : x/y-1 ≤ |x-y| := by
      rw [div_sub_one (by linarith),div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self (x-y),abs_nonneg (x-y)]
    exact h1.trans h2
  rw [abs_le]
  have h1 := key y x hy hx
  rw [abs_sub_comm] at h1
  exact ⟨by linarith,key x y hx hy⟩

theorem cubic_time_lipschitz (b : Bool) {x y : ℝ} (hx : P.R ≤ x) (hy : P.R ≤ y) :
    |P.heightTime b x - P.heightTime b y| ≤ |x-y| := by
  have hr := P.radius_pos
  have h1 := cubic_log_lipschitz ((one_le_div hr).mpr hx) ((one_le_div hr).mpr hy)
  have h2 : |P.heightTime b x - P.heightTime b y| = P.R * |log (x/P.R) - log (y/P.R)| := by
    cases b
    · simp only [heightTime,Bool.false_eq_true,ite_false]
      rw [← mul_sub,abs_mul,abs_of_pos hr]
    · simp only [heightTime,ite_true]
      rw [show P.period - P.R*log (x/P.R) - (P.period - P.R*log (y/P.R)) = P.R*(log (y/P.R) - log (x/P.R)) by ring,
        abs_mul,abs_of_pos hr,abs_sub_comm]
  have h3 : P.R*|x/P.R - y/P.R| = |x-y| := by
    rw [← sub_div,abs_div,abs_of_pos hr]
    field_simp
  rw [h2,← h3]
  exact mul_le_mul_of_nonneg_left h1 hr.le

variable {a s} in
/-- The coupling of a Lipschitz profile is bounded, and Lipschitz where the metric is flat. -/
theorem cubic_profile_coupling (hρ : 20*ℓ ≤ ρ) {Λ : ℝ} {q : ℝ → ℝ} (hq : P.LipProfile Λ q) {n : ℕ} {C : ℝ}
    (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C) :
    (∀ j, |Y.quarticOf q j| ≤ 5*|P.lam|) ∧ ∀ j k, Y.copy j = s → Y.copy k = s →
      ‖lattice n (Y.site j)‖ ∈ Ioo (P.R+ρ/2) (5*P.R-ρ/2) → ‖lattice n (Y.site k)‖ ∈ Ioo (P.R+ρ/2) (5*P.R-ρ/2) →
      |Y.quarticOf q j - Y.quarticOf q k| ≤
        |P.lam| * (|Λ|+5/P.R)*‖lattice n (Y.site k) - lattice n (Y.site j)‖ := by
  have hr := P.radius_pos
  have ht (j : Y.I) : Y.time j ∈ Icc 0 P.period := P.zone_height_mem _ ((Y.member _ _).mp ⟨j,rfl,rfl⟩)
  constructor
  · intro j
    have h4 := hq.range _ (ht j)
    have h5 := (P.smooth_bounds hℓ hT (Y.time j)).1
    unfold Folded.quarticOf k
    rw [abs_div,abs_mul,abs_of_pos (by linarith : 0 < (P.smoothFactor ℓ hℓ hT).f (Y.time j)),
      abs_of_pos (by linarith [h4.1] : 0 < q (Y.time j)),div_le_iff₀ (by linarith)]
    have h6 := mul_le_mul_of_nonneg_left h4.2 (abs_nonneg P.lam)
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 5*|P.lam|)
    linarith
  · intro j k hj hk hzj hzk
    let x := ‖lattice n (Y.site j)‖
    let y := ‖lattice n (Y.site k)‖
    let A := x/P.R
    let D := y/P.R
    have hx : P.R ≤ x := by linarith [hzj.1]
    have hy : P.R ≤ y := by linarith [hzk.1]
    have hA : 1 ≤ A := (one_le_div hr).mpr hx
    have hD : 1 ≤ D := (one_le_div hr).mpr hy
    have hfj : (P.smoothFactor ℓ hℓ hT).f (Y.time j) = A := by
      unfold Folded.time
      rw [hj]
      exact (P.zone_value hℓ hT hρ s hzj).1
    have hfk : (P.smoothFactor ℓ hℓ hT).f (Y.time k) = D := by
      unfold Folded.time
      rw [hk]
      exact (P.zone_value hℓ hT hρ s hzk).1
    have hd : |x-y| ≤ ‖lattice n (Y.site k) - lattice n (Y.site j)‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
    have h1 : |q (Y.time j) - q (Y.time k)| ≤ |Λ| * |x-y| := by
      refine (hq.lip _ (ht j) _ (ht k)).trans ?_
      have h2 : |Y.time j - Y.time k| ≤ |x-y| := by
        unfold Folded.time
        rw [hj,hk]
        exact P.cubic_time_lipschitz s hx hy
      exact (mul_le_mul_of_nonneg_right (le_abs_self Λ) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg Λ))
    have h3 : |D-A| = |x-y|/P.R := by
      rw [show D-A = (y-x)/P.R from (sub_div _ _ _).symm,abs_div,abs_of_pos hr,abs_sub_comm]
    have hqk := hq.range _ (ht k)
    have h4 : |q (Y.time j)/A - q (Y.time k)/D| ≤ (|Λ|+5/P.R)*|x-y| := by
      have hA0 : 0 < A := zero_lt_one.trans_le hA
      have hD0 : 0 < D := zero_lt_one.trans_le hD
      have he : q (Y.time j)/A - q (Y.time k)/D = (q (Y.time j) - q (Y.time k))/A + q (Y.time k)*(D-A)/(A*D) := by
        field_simp
        ring
      have e1 : |(q (Y.time j) - q (Y.time k))/A| ≤ |Λ| * |x-y| := by
        rw [abs_div,abs_of_pos hA0]
        exact (div_le_self (abs_nonneg _) hA).trans h1
      have e2 : |q (Y.time k)*(D-A)/(A*D)| ≤ 5*(|x-y|/P.R) := by
        rw [abs_div,abs_of_pos (mul_pos hA0 hD0),abs_mul,abs_of_pos (by linarith [hqk.1] : 0 < q (Y.time k)),h3]
        have h6 : 0 ≤ |x-y|/P.R := by positivity
        refine (div_le_self (mul_nonneg (by linarith [hqk.1]) h6) (one_le_mul_of_one_le_of_one_le hA hD)).trans ?_
        exact mul_le_mul_of_nonneg_right hqk.2 h6
      rw [he]
      refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans_eq ?_)
      ring
    have h5 : Y.quarticOf q j - Y.quarticOf q k = P.lam*(q (Y.time j)/A - q (Y.time k)/D) := by
      unfold Folded.quarticOf Physical.k
      rw [hfj,hfk]
      ring
    rw [h5,abs_mul,mul_assoc]
    refine mul_le_mul_of_nonneg_left (h4.trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left hd (by positivity)

/-- The third bound is uniform in the profile. -/
theorem cubic_bounds_zone (hρ : 20*ℓ ≤ ρ) (C A₀ Λ : ℝ) : ∃ M : ℝ, ∀ᶠ n in atTop,
    ∀ Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C,
      Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀ → ∀ i, Y.InnerOf ρ s i →
        |Y.valid.C i i - QuarticField.green n 0| ≤ M ∧
        |mesh n ^ 3 * (∑' z : Site, QuarticField.green n z ^ 3) - Y.G.row Y.valid.C 1 i| ≤ M ∧
        ∀ q : ℝ → ℝ, P.LipProfile Λ q → |Y.G.increment Y.valid.C (Y.quarticOf q) i| ≤ M := by
  obtain ⟨M,hM⟩ := P.cubic_window_bounds a (P.cubic_zone hℓ hT s hρ) C A₀ (5*|P.lam|) (|P.lam| * (|Λ|+5/P.R))
    (by have := P.radius_pos; positivity)
  refine ⟨M,hM.mono fun n h Y hp i hi => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h Y hp i hi
  refine ⟨h1,h2,fun q hq => ?_⟩
  obtain ⟨h4,h5⟩ := P.cubic_profile_coupling hℓ hT (s := s) hρ hq Y
  exact h3 (Y.quarticOf q) h4 h5

section Limits
variable {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
  (Y : ∀ i, P.Folded a (P.smoothFactor ℓ hℓ hT) (n i) C)
include hn

variable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) {A₀ : ℝ}
    (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)
    (hop : ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ i,
      (((Y i).cells.embedded t).diff (S.kernel t)).Small
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (δ i))
include hY hop

theorem cubic_diagonal_zone (hρ : 20*ℓ ≤ ρ) : ∃ D : Coordinates → ℝ, Measurable D ∧
    Converges (P.coordMeasure (P.smoothFactor ℓ hℓ hT))
      (fun i => ((Y i).windowOf ρ s).indicator (Y i).delta) ((P.zoneOf ρ s).indicator D) ∧
    HasDiagonal (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (P.zoneOf ρ s)
      (fun x => P.resolvent S x - P.flatPair a x.1 x.2) D := by
  exact P.cubic_diagonal_band (P.cubic_zone hℓ hT s hρ) S hn Y hY hop (P.window_limit_zone a hℓ hT s hn Y ρ)

theorem cubic_cube_zone (hρ : 20*ℓ ≤ ρ) :
    (∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), x ∈ P.zoneOf ρ s →
      Integrable (P.flatCubicOf a (P.smoothFactor ℓ hℓ hT) S s x)
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT))) ∧
    Converges (P.coordMeasure (P.smoothFactor ℓ hℓ hT))
      (fun i => ((Y i).windowOf ρ s).indicator (Y i).cube)
      ((P.zoneOf ρ s).indicator fun x =>
        (∫ y, P.flatCubicOf a (P.smoothFactor ℓ hℓ hT) S s x y
          ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) + P.flatTail a x) := by
  exact P.cubic_cube_band (P.cubic_zone hℓ hT s hρ) S hn Y hY hop (P.window_limit_zone a hℓ hT s hn Y ρ)

end Limits

end Ordered.Charts.Physical
end
