-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldFour

/-! The limit of the corrected fourth row at one point of the zone, along a sequence with converging rows. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} {a : Motion.Axes v} {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  (s : Bool)

theorem sf_inv_measurable (a : Motion.Axes v) : Measurable fun p : Coordinates × Coordinates => P.sf_inv s a p.1 p.2 := by
  have h1 := P.place_measurable a
  have h2 : MeasurableSet {p : Coordinates × Coordinates | P.arc p.2 = s} :=
    (P.sf_copy_measurable s).preimage measurable_snd
  exact Measurable.ite h2 (((h1.comp measurable_snd).sub (h1.comp measurable_fst)).norm.inv) measurable_const

theorem sf_square_le {q : ℝ} (hq : 0 ≤ q) : q^2 ≤ 1 + q^2*√q := by
  rcases le_total q 1 with h | h
  · have : 0 ≤ q^2*√q := by positivity
    nlinarith
  · have : 1 ≤ √q := by rw [← sqrt_one]; exact sqrt_le_sqrt h
    nlinarith [sq_nonneg q]

theorem sf_major_integrable (a : Motion.Axes v) (F : Factor P) (x : Coordinates) :
    Integrable (fun y => P.sf_inv s a x y^2*√(P.sf_inv s a x y)) (P.coordMeasure F) ∧
    Integrable (fun y => P.sf_inv s a x y^2) (P.coordMeasure F) := by
  obtain ⟨B,hB,h⟩ := P.sf_inv_uniform a s F
  have hm : Measurable (P.sf_inv s a x) := (P.sf_inv_measurable s a).comp (measurable_const.prodMk measurable_id)
  have h1 : Integrable (fun y => P.sf_inv s a x y^2*√(P.sf_inv s a x y)) (P.coordMeasure F) := by
    refine ⟨((hm.pow_const 2).mul hm.sqrt).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by
      have := P.sf_inv_nn s x y (a := a); positivity)]
    exact (h x).trans_lt hB.lt_top
  refine ⟨h1,((integrable_const 1).add h1).mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sf_square_le (P.sf_inv_nn s x y)

theorem sf_distinct (a : Motion.Axes v) (F : Factor P) (x : Coordinates) :
    ∀ᵐ y ∂P.coordMeasure F, P.arc y = s → P.place a y ≠ P.place a x :=
  P.sf_null a s F (N := {P.place a x}) (measure_singleton _)

variable {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {C A₀ : ℝ}
    (Y : ∀ i, P.Folded a (P.smoothFactor ℓ hℓ hT) (n i) C)
    (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)
    (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT))
    {ρ ρ₁ r : ℝ} (hρ₁ : 20*ℓ ≤ ρ₁) (hr : 0 < r) (hroom : ρ₁ + 2*r ≤ ρ)

include hn hY hρ₁ hr hroom

/-- Limit of the corrected fourth row. -/
theorem sf_four_limit {x : Coordinates} {D : ℝ}
    (hin : ∀ᶠ i in atTop, (Y i).InnerOf ρ s ((Y i).vertex x))
    (hC : ∀ᵐ y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
      Tendsto (fun i => (Y i).valid.C ((Y i).vertex x) ((Y i).vertex y)) atTop (𝓝 (P.resolvent S (x,y))))
    (hD : Tendsto (fun i => (Y i).delta x) atTop (𝓝 D)) :
    (AEStronglyMeasurable (P.sf_fourLimit hℓ hT s S a r D x) (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) ∧
      ∀ᵐ y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
        ‖P.sf_fourLimit hℓ hT s S a r D x y‖ ≤ sf_fourConst A₀ r*(1 + P.sf_inv s a x y^2)) ∧
    Tendsto (fun i => (Y i).sf_row4 ((Y i).vertex x)) atTop
      (𝓝 ((∫ y, P.sf_fourLimit hℓ hT s S a r D x y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) -
        CubicWindow.sf_outer4 r - 4*D*CubicWindow.outerCube r)) := by
  have hρ0 : 0 < ρ₁ := by linarith
  have hev : ∀ᶠ i in atTop, 4*mesh (n i) ≤ ρ₁ ∧ 4*mesh (n i) ≤ r ∧ mesh (n i) ≤ 1 := by
    filter_upwards [cubic_spacing_small hn (by positivity : 0 < ρ₁/4),
      cubic_spacing_small hn (by positivity : 0 < r/4),cubic_spacing_small hn one_pos] with i h1 h2 h3
    exact ⟨by linarith,by linarith,h3⟩
  have hne := P.sf_distinct s a (P.smoothFactor ℓ hℓ hT) x
  have hns := P.sf_null a s (P.smoothFactor ℓ hℓ hT) (N := Metric.sphere (P.place a x) r)
    (Measure.addHaar_sphere volume (P.place a x) r)
  have hb : ∀ᵐ y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), ∀ᶠ i in atTop,
      ‖P.sf_four hℓ hT s r (Y i) x y‖ ≤ sf_fourConst A₀ r*(1 + P.sf_inv s a x y^2) := by
    filter_upwards [hne] with y h3
    filter_upwards [hev,hin] with i h1 h2
    exact P.sf_four_bound hℓ hT s (Y i) hρ₁ hr hroom h1.1 h1.2.1 (hY i) h2 h3
  have hb' : ∀ᶠ i in atTop, ∀ᵐ y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
      ‖P.sf_four hℓ hT s r (Y i) x y‖ ≤ sf_fourConst A₀ r*(1 + P.sf_inv s a x y^2) := by
    filter_upwards [hev,hin] with i h1 h2
    filter_upwards [hne] with y h3
    exact P.sf_four_bound hℓ hT s (Y i) hρ₁ hr hroom h1.1 h1.2.1 (hY i) h2 h3
  have hlim : ∀ᵐ y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
      Tendsto (fun i => P.sf_four hℓ hT s r (Y i) x y) atTop (𝓝 (P.sf_fourLimit hℓ hT s S a r D x y)) := by
    filter_upwards [hC,hne,hns] with y h1 h2 h3
    have hnorm : Tendsto (fun i => ‖CubicWindow.pt (mesh (n i)) (P.cubic_shift (Y i) x y)‖) atTop
        (𝓝 ‖P.place a y - P.place a x‖) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => (abs_norm_sub_norm_le _ _).trans
        (P.cubic_shift_near (Y i) x y)) ?_
      simpa using (cubic_spacing_limit hn).const_mul 4
    unfold sf_fourLimit
    by_cases ha : P.arc y = s
    · have hd : ‖P.place a y - P.place a x‖ ≠ r := by
        intro h4
        exact h3 ha (by rwa [Metric.mem_sphere,dist_eq_norm])
      rcases lt_or_gt_of_ne hd with h4 | h4
      · rw [ite_eq_left ⟨ha,h4⟩]
        have hE := P.cubic_shift_limit hn Y x y (h2 ha)
        refine (((h1.pow 4).sub (hE.pow 4)).sub ((hD.const_mul 4).mul (hE.pow 3))).congr' ?_
        filter_upwards [hnorm.eventually (gt_mem_nhds h4)] with i h5
        exact (ite_eq_left ((P.sf_near_iff hℓ hT s (Y i) hr.le x y).mpr ⟨ha,h5⟩)).symm
      · rw [ite_eq_right fun h => h.2.not_gt h4]
        refine (h1.pow 4).congr' ?_
        filter_upwards [hnorm.eventually (lt_mem_nhds h4)] with i h5
        exact (ite_eq_right fun h => ((P.sf_near_iff hℓ hT s (Y i) hr.le x y).mp h).2.not_gt h5).symm
    · rw [ite_eq_right fun h => ha h.1]
      refine (h1.pow 4).congr fun i => ?_
      exact (ite_eq_right fun h => ha ((P.sf_near_iff hℓ hT s (Y i) hr.le x y).mp h).1).symm
  have hmaj : Integrable (fun y => sf_fourConst A₀ r*(1 + P.sf_inv s a x y^2))
      (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) :=
    ((integrable_const 1).add (P.sf_major_integrable s a _ x).2).const_mul _
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (P.sf_four_measurable hℓ hT s (Y i) x).aestronglyMeasurable) hlim,?_⟩,?_⟩
  · filter_upwards [hlim,hb] with y h1 h2
    exact le_of_tendsto h1.norm h2
  have h3 := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i => (P.sf_four_measurable hℓ hT s (Y i) x).aestronglyMeasurable) hb' hmaj hlim
  have h4 := CubicWindow.sf_tail4_limit hr (cubic_spacing_limit hn) fun i => mesh_pos (n i)
  have h5 := CubicWindow.tail_limit hr (cubic_spacing_limit hn) fun i => mesh_pos (n i)
  refine ((h3.sub h4).sub ((hD.const_mul 4).mul h5)).congr' ?_
  filter_upwards [hev,hin] with i h6 h7
  exact (P.sf_four_mesh hℓ hT s (Y i) hρ₁ hr hroom h6.1 h6.2.1 h6.2.2 h7).symm

end Ordered.Charts.Physical
end
