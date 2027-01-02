-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoMatchGap

/-! The finite parts B and J of the cylinder are the differences of the diagonal and of the cube of the two subtractions, on the zone.
The ring limit makes almost all rows of the resolvent integrable. The averages of a row that is not integrable are zero by convention. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

variable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (K : FiniteParts.Flux.Resolution P.R)

theorem diagonal_match (hS : P.RingLimit hℓ hT S) (hB : P.B₁ = K.B) {D₁ D : Coordinates → ℝ}
    (h₁ : HasDiagonal (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) univ
      (fun x => P.resolvent S x - P.ringPair a (P.smoothFactor ℓ hℓ hT) K x.1 x.2) D₁)
    (h : HasDiagonal (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) P.zoneSet
      (fun x => P.resolvent S x - P.flatPair a x.1 x.2) D) :
    ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), x ∈ P.zoneSet →
      D x = D₁ x - P.B (P.profile (P.clock x)) / P.profile (P.clock x) := by
  filter_upwards [h₁,h,P.core_ae (P.smoothFactor ℓ hℓ hT),P.resolvent_rows hℓ hT S hS]
    with x h₁ h hc hG hz
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨hi,hl⟩ := punctured_average ((P.flat_meas a x).sub (P.ring_meas a F K x))
    (P.gap_limit a hℓ hT K hB hc hz)
  have hd := (h₁ (mem_univ x)).sub (h hz)
  obtain ⟨r₀,hr₀,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (P.core_open.mem_nhds hc)
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ),
      (⨍ y in Metric.ball x r, (P.flatPair a x y - P.ringPair a F K x y)) =
      (⨍ y in Metric.ball x r, (P.resolvent S (x,y) - P.ringPair a F K x y)) -
        ⨍ y in Metric.ball x r, (P.resolvent S (x,y) - P.flatPair a x y) := by
    filter_upwards [hi,Ioo_mem_nhdsGT hr₀] with r hr hr'
    have h₂ : IntegrableOn (fun y => P.resolvent S (x,y) - P.ringPair a F K x y)
        (Metric.ball x r) :=
      (P.local_integrable F (hG.sub (P.ring_integrable a hℓ hT K x))
        (isCompact_closedBall x r₀) hb).mono_set
        ((Metric.ball_subset_ball hr'.2.le).trans Metric.ball_subset_closedBall)
    have h₃ : IntegrableOn (fun y => P.resolvent S (x,y) - P.flatPair a x y) (Metric.ball x r) :=
      (h₂.sub hr).congr (ae_of_all _ fun y => sub_sub_sub_cancel_right _ _ _)
    rw [← setAverage_sub h₂ h₃]
    congr 1
    funext y
    exact (sub_sub_sub_cancel_left _ _ _).symm
  have hu := tendsto_nhds_unique (hd.congr' (he.mono fun r hr => hr.symm)) hl
  linarith

theorem cube_match (hJ : P.J₁ = K.J)
    (h₁ : ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
      Integrable (P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S x)
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT)))
    (h : ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), x ∈ P.zoneSet →
      Integrable (P.flatCubic a (P.smoothFactor ℓ hℓ hT) S x)
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT))) :
    ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), x ∈ P.zoneSet →
      (∫ y, P.flatCubic a (P.smoothFactor ℓ hℓ hT) S x y
          ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) + P.flatTail a x =
        (∫ y, P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S x y
          ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) + P.J (P.profile (P.clock x)) := by
  filter_upwards [h₁,h] with x h₁ h hz
  let F := P.smoothFactor ℓ hℓ hT
  have hr := P.radius_pos
  obtain ⟨hc,hp⟩ := P.zone_arc hT hz
  have hx := P.place_ray a (by linarith [hc.2] : P.clock x ≤ P.period/2)
  obtain ⟨hi,hv⟩ := P.balance K hJ (c := P.lift a x) (hℓ.trans hc.1) (by
    change P.clock x < _
    linarith [hc.2])
  have he (y : Coordinates) : P.flatCubic a F S x y - P.ringCubic a F K S x y =
      P.cubeGap K (P.lift a x) (P.lift a y) / F.f (P.clock y) ^ 3 := by
    have hf := F.positive (P.clock y)
    unfold flatCubic ringCubic cubeGap
    simp only [image_eq]
    by_cases hy : P.period/2 < P.clock y
    · have ha : P.arc y = true := decide_eq_true hy
      rw [ha,ite_eq_left rfl,ite_eq_left (show P.period/2 < (P.lift a y).1 from hy)]
      ring
    · have ha : P.arc y = false := decide_eq_false hy
      have hq : P.conformal F false (P.place a y) = F.f (P.clock y) / exp (P.clock y/P.R) := by
        rw [P.place_ray a (not_lt.mp hy),conformal,ray_norm,heightTime,
          ite_eq_right (by decide),mul_div_cancel_left₀ _ hr.ne',log_exp,
          mul_div_cancel₀ _ hr.ne']
        change F.f (P.clock y) * P.R / (P.R * exp (P.clock y/P.R)) = _
        rw [mul_comm P.R,mul_div_mul_right _ _ hr.ne']
      have hg : P.flatPair a x y =
          Curvature.yukawaG ‖ray P.R (P.lift a x) - ray P.R (P.lift a y)‖ := by
        rw [flatPair,hx,P.place_ray a (not_lt.mp hy)]
      rw [ha,ite_eq_right (by decide),
        ite_eq_right (show ¬P.period/2 < (P.lift a y).1 from hy),hq,hg]
      change _ = (exp (P.clock y/P.R) ^ 3 * _ - _) / _
      rw [div_pow,div_div_eq_mul_div]
      ring
  have hs := integral_sub (h hz) h₁
  rw [integral_congr_ae (ae_of_all _ he),P.lift_integral a F hi,hv,← hx] at hs
  rw [hp]
  change P.J (exp (P.clock x/P.R)) - P.flatTail a x = _ at hs
  linarith

end Ordered.Charts.Physical
end
