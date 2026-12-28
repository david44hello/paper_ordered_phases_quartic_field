-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoZoneMatch

/-! The two matches of the finite parts at almost every point of the general zone. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  {ρ : ℝ} (s : Bool)
variable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (K : FiniteParts.Flux.Resolution P.R)

theorem diagonal_match_zone (hρ : 20*ℓ ≤ ρ) (hS : P.RingLimit hℓ hT S) (hB : P.B₁ = K.B)
    {D₁ D : Coordinates → ℝ}
    (h₁ : HasDiagonal (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) univ
      (fun x => P.resolvent S x - P.ringPair a (P.smoothFactor ℓ hℓ hT) K x.1 x.2) D₁)
    (h : HasDiagonal (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (P.zoneOf ρ s)
      (fun x => P.resolvent S x - P.flatPair a x.1 x.2) D) :
    ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), x ∈ P.zoneOf ρ s →
      D x = D₁ x - P.B (P.profile (P.clock x)) / P.profile (P.clock x) := by
  filter_upwards [h₁,h,P.core_ae (P.smoothFactor ℓ hℓ hT),P.resolvent_rows hℓ hT S hS]
    with x h₁ h hc hG hz
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨hi,hl⟩ := punctured_average ((P.flat_meas a x).sub (P.ring_meas a F K x))
    (P.match_gap a hℓ hT s K hB hρ hc hz)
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

theorem cube_match_zone (hρ : 20*ℓ ≤ ρ) (hJ : P.J₁ = K.J)
    (h₁ : ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
      Integrable (P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S x)
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT)))
    (h : ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), x ∈ P.zoneOf ρ s →
      Integrable (P.flatCubicOf a (P.smoothFactor ℓ hℓ hT) S s x)
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT))) :
    ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), x ∈ P.zoneOf ρ s →
      (∫ y, P.flatCubicOf a (P.smoothFactor ℓ hℓ hT) S s x y
          ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) + P.flatTail a x =
        (∫ y, P.ringCubic a (P.smoothFactor ℓ hℓ hT) K S x y
          ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) + P.J (P.profile (P.clock x)) := by
  let F := P.smoothFactor ℓ hℓ hT
  have hr := P.radius_pos
  have hhalf : ∀ᵐ y ∂P.coordMeasure F, P.clock y ≠ P.period/2 := by
    have hc : AxisCells.weighted P.period F.volumeFactor ≪ volume :=
      Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
    have hz : ∀ᵐ t : ℝ, t ≠ P.period/2 := by simp [ae_iff]
    filter_upwards [P.core_ae F,Measure.quasiMeasurePreserving_fst (μ := P.clockMeasure F)
      (ν := P.latMeasure.prod lonMeasure) |>.ae (hc.ae_le hz)] with y hy hn
    rwa [P.core_clock hy]
  filter_upwards [h₁,h] with x h₁ h hz
  obtain ⟨hc,hp⟩ := P.matchSide_zone a s hℓ hT hρ hz
  have hx := P.matchSide_place a s hz.2
  obtain ⟨hi,hv⟩ := P.matchCube_integral s K hJ (c := P.lift a x) (hℓ.trans hc.1)
    (show (P.matchSide a s x).1 < _ by linarith [hc.2])
  have he : ∀ᵐ y ∂P.coordMeasure F, P.flatCubicOf a F S s x y - P.ringCubic a F K S x y =
      P.matchCube s K (P.lift a x) (P.lift a y) / F.f (P.clock y) ^ 3 := by
    filter_upwards [hhalf] with y hn
    have hf := F.positive (P.clock y)
    have hsum : ∑' m : ℤ, P.image a K m x y ^ 3 =
        ∑' m : ℤ, K.C (P.matchSide a s x)
          ((P.matchSide a s y).1 + m*P.period,(P.matchSide a s y).2) ^ 3 := by
      cases s
      · rfl
      · refine ((Equiv.neg ℤ).tsum_eq _).symm.trans (tsum_congr fun m => ?_)
        rw [Equiv.neg_apply,P.image_eq,← line_flip K P.period]
        congr 2
        refine Prod.ext ?_ rfl
        change P.period - ((P.lift a y).1 + ((-m:ℤ):ℝ)*P.period) =
          P.period - (P.lift a y).1 + m*P.period
        push_cast
        ring
    have hm : P.matchCube s K (P.lift a x) (P.lift a y) =
        P.cubeGap K (P.matchSide a s x) (P.matchSide a s y) := rfl
    have hside : P.period/2 < (P.matchSide a s y).1 ↔ ¬P.arc y = s := by
      rw [matchSide_time]
      cases s
      · simp [arc]
      · simp only [ite_true,arc,decide_eq_true_eq,not_lt]
        constructor
        · intro h; linarith
        · intro h; linarith [lt_of_le_of_ne h hn]
    rw [hm]
    unfold flatCubicOf ringCubic cubeGap
    rw [hsum]
    by_cases hy : P.arc y = s
    · have hq : P.conformal F s (P.place a y) =
          F.f (P.clock y) / exp ((P.matchSide a s y).1/P.R) := by
        have ht : P.heightTime s (P.R * exp ((P.matchSide a s y).1/P.R)) = P.clock y := by
          rw [heightTime,mul_div_cancel_left₀ _ hr.ne',log_exp,mul_div_cancel₀ _ hr.ne',
            matchSide_time]
          cases s <;> simp
        rw [P.matchSide_place a s hy,conformal,ray_norm,ht,mul_comm P.R,mul_div_mul_right _ _ hr.ne']
      have hg : P.flatPair a x y =
          Curvature.yukawaG ‖ray P.R (P.matchSide a s x) - ray P.R (P.matchSide a s y)‖ := by
        rw [flatPair,hx,P.matchSide_place a s hy]
      rw [ite_eq_left hy,ite_eq_right (fun h => hside.mp h hy),hq,hg]
      change _ = (exp ((P.matchSide a s y).1/P.R) ^ 3 * _ - _) / _
      rw [div_pow,div_div_eq_mul_div]
      ring
    · rw [ite_eq_right hy,ite_eq_left (hside.mpr hy)]
      ring
  have hs := integral_sub (h hz) h₁
  rw [integral_congr_ae he,P.lift_integral a F hi,hv] at hs
  change P.J (exp ((P.matchSide a s x).1/P.R)) -
    ∫ z in P.shellᶜ, Curvature.yukawaG ‖ray P.R (P.matchSide a s x) - z‖ ^ 3 = _ at hs
  rw [← hx,← hp] at hs
  change _ - P.flatTail a x = _ at hs
  linarith

end Ordered.Charts.Physical
end
