-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldLaw
public import Ordered.Proofs.ProfileBuiltScalarFoldFourLimit

/-! The chord distance on one copy in Euclidean coordinates, the push of a flat ball, and the cube outside a chord ball. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField FiniteParts FiniteParts.Flux

variable (P : Charts.Physical) {v : E} (a : Motion.Axes v)

/-- The chord distance to z₀ as a function of the Euclidean point. -/
def scalarFold_dist (R : ℝ) (z₀ z : E) : ℝ := R*‖z - z₀‖/√(‖z₀‖*‖z‖)

theorem scalarFold_chord {x y : Coordinates} (h : P.arc y = P.arc x) :
    chord (P.lift a x) (P.lift a y) = scalarFold_dist P.R (P.place a x) (P.place a y) := by
  have hR := P.radius_pos
  let ρ := P.profile (P.clock x)
  let σ := P.profile (P.clock y)
  have hρ : 0 < ρ := exp_pos _
  have hσ : 0 < σ := exp_pos _
  let q := exp ((P.clock y - P.clock x)/(2*P.R))
  have hq : 0 < q := exp_pos _
  let c := inner ℝ (P.direction a x) (P.direction a y)
  have hrat : σ*q^2 = ρ ∨ σ = ρ*q^2 := by
    have hq2 : q^2 = exp ((P.clock y - P.clock x)/P.R) := by
      rw [← exp_natCast_mul]; congr 1; push_cast; field_simp
    have hf (z : Coordinates) (hz : P.arc z = false) : P.profile (P.clock z) = exp (P.clock z/P.R) := by
      have h2 : ¬P.period/2 < P.clock z := by simpa [Charts.Physical.arc] using hz
      rw [Charts.Physical.profile,min_eq_left (by linarith)]
    have ht (z : Coordinates) (hz : P.arc z = true) : P.profile (P.clock z) = exp ((P.period - P.clock z)/P.R) := by
      have h2 : P.period/2 < P.clock z := by simpa [Charts.Physical.arc] using hz
      rw [Charts.Physical.profile,min_eq_right (by linarith)]
    rcases hx : P.arc x with _ | _
    · right
      simp only [ρ,σ]
      rw [hf x hx,hf y (h.trans hx),hq2,← exp_add]; congr 1; field_simp; ring
    · left
      simp only [ρ,σ]
      rw [ht x hx,ht y (h.trans hx),hq2,← exp_add]; congr 1; field_simp; ring
  have hnx := P.direction_unit a x
  have hny := P.direction_unit a y
  have hD : cylDistSq P.R (P.clock y - P.clock x) (P.R • P.direction a x) (P.R • P.direction a y) =
      P.R^2*((q-q⁻¹)^2 + 2 - 2*c) := by
    unfold cylDistSq
    have h1 : sinh ((P.clock y - P.clock x)/(2*P.R)) = (q-q⁻¹)/2 := by rw [sinh_eq,exp_neg]
    rw [h1,← smul_sub,norm_smul,mul_pow,norm_sub_sq_real,hnx,hny,Real.norm_eq_abs,sq_abs]
    ring
  have hE : ‖P.place a y - P.place a x‖^2 = P.R^2*(σ^2 + ρ^2 - 2*(σ*ρ)*c) := by
    rw [Charts.Physical.place,Charts.Physical.place,norm_sub_sq_real,norm_smul,norm_smul,hnx,hny,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm,mul_one,mul_one,Real.norm_eq_abs,
      Real.norm_eq_abs,sq_abs,sq_abs]
    ring
  have hden : ‖P.place a x‖*‖P.place a y‖ = P.R^2*(ρ*σ) := by
    rw [P.place_norm,P.place_norm]; ring
  have hsq : cylDistSq P.R (P.clock y - P.clock x) (P.R • P.direction a x) (P.R • P.direction a y) =
      (scalarFold_dist P.R (P.place a x) (P.place a y))^2 := by
    rw [scalarFold_dist,div_pow,mul_pow,hE,sq_sqrt (by positivity),hden,hD]
    rw [eq_div_iff (by positivity)]
    rcases hrat with h1 | h1
    · rw [← h1]; field_simp; ring
    · rw [h1]; field_simp; ring
  change √(cylDistSq P.R (P.clock y - P.clock x) (P.R • P.direction a x) (P.R • P.direction a y)) = _
  rw [hsq,sqrt_sq]
  unfold scalarFold_dist; positivity

/-- Points of the other copy keep a positive chord distance. -/
theorem scalarFold_other {x : Coordinates} {s : Bool} (hx : x ∈ P.zoneOf (1/4) s) :
    ∃ κ > 0, ∀ y, P.arc y ≠ s → κ ≤ chord (P.lift a x) (P.lift a y) := by
  have hR := P.radius_pos
  refine ⟨|P.clock x - P.period/2|,abs_pos.mpr fun h => ?_,fun y hy => ?_⟩
  · have h1 : P.clock x = P.period/2 := by linarith
    have h2 : P.R*P.profile (P.clock x) = 5*P.R := by
      have h3 : P.period = 2*(P.R*log 5) := rfl
      rw [Charts.Physical.profile,h1,show P.period - P.period/2 = P.period/2 by ring,min_self,h3,
        show 2*(P.R*log 5)/2/P.R = log 5 by field_simp,exp_log (by norm_num)]
      ring
    have h3 := hx.1.2
    rw [h2] at h3
    linarith
  · have h1 : |P.clock x - P.period/2| ≤ |P.clock y - P.clock x| := by
      have hxs := hx.2
      rcases hx' : P.arc x with _ | _
      · have h2 : ¬P.period/2 < P.clock x := by simpa [Charts.Physical.arc] using hx'
        have h3 : P.arc y = true := by
          rw [hx'] at hxs; rw [← hxs] at hy; simpa using hy
        have h4 : P.period/2 < P.clock y := by simpa [Charts.Physical.arc] using h3
        rw [abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)]; linarith
      · have h2 : P.period/2 < P.clock x := by simpa [Charts.Physical.arc] using hx'
        have h3 : P.arc y = false := by
          rw [hx'] at hxs; rw [← hxs] at hy; simpa using hy
        have h4 : ¬P.period/2 < P.clock y := by simpa [Charts.Physical.arc] using h3
        rw [abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)]; linarith
    refine h1.trans (le_sqrt_of_sq_le ?_)
    change _ ≤ 4*P.R^2*sinh ((P.clock y - P.clock x)/(2*P.R))^2 + _
    have h2 : |(P.clock y - P.clock x)/(2*P.R)| ≤ |sinh ((P.clock y - P.clock x)/(2*P.R))| := by
      rw [abs_sinh]
      exact self_le_sinh_iff.mpr (abs_nonneg _)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs,sq_abs,div_pow] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4*P.R^2)
    have h5 : 4*P.R^2*((P.clock y - P.clock x)^2/(2*P.R)^2) = (P.clock y - P.clock x)^2 := by
      field_simp; ring
    rw [h5] at h4
    rw [sq_abs]
    exact h4.trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Integrals over a flat piece of one copy are Lebesgue integrals. -/
theorem scalarFold_push (s : Bool) {A : Set E} (hA : MeasurableSet A) (hf : ∀ z ∈ A, P.flatOf (1/5) z)
    {g : E → ℝ} (hg : Measurable g) :
    ∫ y, (if P.arc y = s ∧ P.place a y ∈ A then g (P.place a y) else 0) ∂P.coordMeasure (factor P) =
      ∫ z in A, g z := by
  let F := factor P
  have hw : 20*width ≤ (1/5:ℝ) := by norm_num [width]
  have hsm : MeasurableSet P.shell := measurable_norm measurableSet_Icc
  let G := A.indicator g
  have hG : Measurable G := hg.indicator hA
  have hqm := (P.cubic_conformal_measurable F s).pow_const 3
  have h1 : (∫ y, (if P.arc y = s ∧ P.place a y ∈ A then g (P.place a y) else 0) ∂P.coordMeasure F) =
      ∫ y in {y | P.arc y = s}, G (P.place a y) ∂P.coordMeasure F := by
    rw [← integral_indicator (P.sf_copy_measurable s)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases h : P.arc y = s <;> by_cases h' : P.place a y ∈ A <;> simp [G,indicator,h,h']
  rw [h1,← integral_map (P.place_measurable a).aemeasurable hG.aestronglyMeasurable,P.push a F s,
    integral_withDensity_eq_integral_toReal_smul hqm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator hsm,← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ A
  · have h2 := P.zone_shell width_pos hw (hf z hz)
    have h3 : P.conformal F s z = 1 := P.zone_conformal width_pos (width_small P) hw s (hf z hz)
    simp only [indicator_of_mem h2,G,indicator_of_mem hz,h3,one_pow,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul]
  · by_cases h2 : z ∈ P.shell
    · simp only [indicator_of_mem h2,G,indicator_of_notMem hz,smul_zero]
    · simp only [indicator_of_notMem h2,indicator_of_notMem hz]

/-- The punctured ball in the chord distance lies between two Euclidean ones. -/
theorem scalarFold_between {R p η : ℝ} {z₀ z : E} (hR : 1 ≤ R) (hp : 1 ≤ p) (hz : ‖z₀‖ = R*p) (hη : 0 < η)
    (hu : p*η ≤ 1/2) (hw : ‖z - z₀‖ < 1) :
    (p*η*(1+p*η) < ‖z - z₀‖ → η < scalarFold_dist R z₀ z) ∧
      (η < scalarFold_dist R z₀ z → p*η*(1-p*η) < ‖z - z₀‖) := by
  let u := p*η
  let w := ‖z - z₀‖
  let m := ‖z₀‖
  have hu0 : 0 < u := by positivity
  have hm : 1 ≤ m := by simp only [m]; rw [hz]; nlinarith
  have hw0 : 0 ≤ w := norm_nonneg _
  have h1 : ‖z‖ ≤ m*(1+w) := by
    have := norm_add_le z₀ (z - z₀)
    rw [add_sub_cancel] at this
    change ‖z‖ ≤ m + w at this
    nlinarith
  have h2 : m*(1-w) ≤ ‖z‖ := by
    have := norm_sub_norm_le z₀ (z₀ - z)
    rw [sub_sub_cancel,norm_sub_rev] at this
    change m - w ≤ ‖z‖ at this
    nlinarith
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos (by linarith) (by change 0 < 1 - w; linarith)) h2
  have hR0 : 0 < R := by linarith
  have key : η < scalarFold_dist R z₀ z ↔ u^2*‖z‖ < w^2*m := by
    unfold scalarFold_dist
    rw [lt_div_iff₀ (by positivity),← abs_of_pos (by positivity : 0 < η*√(‖z₀‖*‖z‖)),
      ← abs_of_nonneg (by positivity : 0 ≤ R*‖z - z₀‖),← sq_lt_sq,mul_pow,mul_pow,sq_sqrt (by positivity)]
    change η^2*(m*‖z‖) < R^2*w^2 ↔ _
    have hm' : m = R*p := hz
    have e1 : p^2*(η^2*(m*‖z‖)) = m*(u^2*‖z‖) := by simp only [u]; ring
    have e2 : p^2*(R^2*w^2) = m*(w^2*m) := by rw [hm']; ring
    rw [← mul_lt_mul_iff_right₀ (by positivity : 0 < p^2),e1,e2,mul_lt_mul_iff_right₀ (by linarith)]
  have hm0 : 0 < m := by linarith
  constructor
  · intro h
    rw [key]
    by_contra! hn
    have h3 : w^2 ≤ u^2*(1+w) := by
      have : w^2*m ≤ u^2*(m*(1+w)) := hn.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg u))
      nlinarith
    have h4 : w ≤ 2*u := by
      by_contra! h5
      nlinarith
    have h5 : w^2 ≤ (u*(1+u))^2 := by nlinarith [sq_nonneg u, mul_pos hu0 hu0]
    have := le_of_sq_le_sq h5 (by positivity)
    change u*(1+u) < w at h
    linarith
  · intro h
    rw [key] at h
    by_contra! hn
    change w ≤ u*(1-u) at hn
    change u ≤ 1/2 at hu
    have h3 : w ≤ u := by nlinarith
    have h4 : w^2 ≤ (u*(1-u))^2 := pow_le_pow_left₀ hw0 hn 2
    have h5 : w^2*m ≤ u^2*‖z‖ := by
      have h6 : w^2 ≤ u^2*(1-w) := by nlinarith [sq_nonneg u, mul_pos hu0 hu0, sq_nonneg (1-u)]
      calc w^2*m ≤ u^2*(1-w)*m := mul_le_mul_of_nonneg_right h6 hm0.le
        _ = u^2*(m*(1-w)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
    linarith

end Ordered.Profile.Built
end
