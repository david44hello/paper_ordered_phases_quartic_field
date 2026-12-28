-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoPolar
public import Ordered.Proofs.LatitudeGeoBlocksLattice

/-! Blocks of diameter at most 2r and metric volume at least a constant times r³. They are the
nearest-point cells of an r-separated net of the annulus, taken in each copy. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem shell_compact : IsCompact P.shell := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm) ?_
  exact (Metric.isBounded_closedBall (x := (0:E)) (r := 5*P.R)).subset fun z hz => by
    rw [mem_closedBall_zero_iff]; exact hz.2

theorem place_shell (x : Coordinates) : P.place a x ∈ P.shell := by
  have hR := P.radius_pos
  have hp := P.period_pos
  have hc : P.clock x ∈ Ico 0 P.period := AxisCells.rep_mem hp x.1
  have hm : min (P.clock x) (P.period - P.clock x) ≤ P.R * log 5 := by
    have he : P.period = 2 * (P.R * log 5) := rfl
    rcases le_total (P.clock x) (P.R * log 5) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have h0 : 0 ≤ min (P.clock x) (P.period - P.clock x) := le_min hc.1 (by linarith [hc.2])
  change ‖P.place a x‖ ∈ Icc P.R (5*P.R)
  rw [place_norm]
  unfold profile
  constructor
  · exact le_mul_of_one_le_right hR.le (one_le_exp (div_nonneg h0 hR.le))
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hR.le
    rw [← exp_log (show (0:ℝ) < 5 by norm_num)]
    exact exp_le_exp.mpr ((div_le_iff₀ hR).mpr (by linarith))

theorem arc_measurable : Measurable P.arc := by
  have hc : Measurable P.clock := (AxisCells.rep_measurable _).comp measurable_fst
  apply measurable_to_bool
  have : P.arc ⁻¹' {true} = {x | P.period/2 < P.clock x} := by ext x; simp [arc]
  rw [this]
  exact measurableSet_lt measurable_const hc

/-- A measurable nearest-point map to an r-separated net. -/
theorem exists_pick {r : ℝ} (hr : 0 < r) (hne : P.shell.Nonempty) :
    ∃ (m : ℕ) (pick : E → Fin m) (c : Fin m → E), Measurable pick ∧ (∀ i, c i ∈ P.shell) ∧
      (∀ z ∈ P.shell, dist z (c (pick z)) < r) ∧ ∀ i z, dist z (c i) < r/2 → pick z = i := by
  let _ : CompactSpace P.shell := isCompact_iff_compactSpace.mp P.shell_compact
  obtain ⟨N⟩ := exists_net (X := P.shell) (seed := ∅) hr (pairwise_empty _)
  obtain ⟨z0,hz0⟩ := hne
  obtain ⟨i0,hi0,-⟩ := N.cover ⟨z0,hz0⟩
  have : Nonempty N.centers := ⟨⟨i0,hi0⟩⟩
  obtain ⟨M,hM⟩ : ∃ M, Fintype.card N.centers = M+1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let σ := (Fintype.equivFinOfCardEq hM).symm
  let c := fun i : Fin (M+1) => ((σ i).val.val : E)
  let e := fun k : ℕ => c (Fin.ofNat (M+1) k)
  let ind := SimpleFunc.nearestPtInd e M
  let pick := fun z => Fin.ofNat (M+1) (ind z)
  have hnear : ∀ z i, dist (c (pick z)) z ≤ dist (c i) z := by
    intro z i
    have h := SimpleFunc.edist_nearestPt_le e z (Nat.lt_succ_iff.mp i.isLt)
    have he : e i = c i := by simp only [e]; congr 1; exact Fin.ofNat_val_eq_self i
    rw [he] at h
    rw [dist_edist, dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top _ _) h
  refine ⟨M+1,pick,c,(measurable_from_nat (f := Fin.ofNat (M+1))).comp ind.measurable,fun i => (σ i).val.property,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,hd⟩ := N.cover ⟨z,hz⟩
    have h := hnear z (σ.symm ⟨i,hi⟩)
    simp only [c, Equiv.apply_symm_apply] at h
    rw [dist_comm]
    refine h.trans_lt ?_
    rw [dist_comm]
    exact hd
  · intro i z hd
    by_contra hn
    have hs := N.spaced (σ (pick z)).property (σ i).property fun h =>
      hn (σ.injective (Subtype.ext h))
    have h1 := hnear z i
    have h2 := dist_triangle_right (c (pick z)) (c i) z
    rw [dist_comm] at hd
    change r ≤ dist (c (pick z)) (c i) at hs
    linarith

/-- The ball of radius r/8 around a slightly moved center lies in the annulus. -/
theorem inner_center {r : ℝ} (hr : 0 < r) (hR : r ≤ P.R) {w : E} (hw : w ∈ P.shell) :
    ∃ c, Metric.ball c (r/8) ⊆ P.shell ∩ Metric.ball w (r/2) := by
  have h0 := P.radius_pos
  have hn : 0 < ‖w‖ := h0.trans_le hw.1
  have key : ∀ δ : ℝ, |δ| = r/8 → P.R + r/8 ≤ ‖w‖ + δ → ‖w‖ + δ ≤ 5*P.R - r/8 →
      ∃ c, Metric.ball c (r/8) ⊆ P.shell ∩ Metric.ball w (r/2) := by
    intro δ hδ h1 h2
    let c := w + (δ/‖w‖) • w
    have hc : ‖c‖ = ‖w‖ + δ := by
      have : c = (1 + δ/‖w‖) • w := by rw [add_smul, one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg]
      · field_simp
      · have : 1 + δ/‖w‖ = (‖w‖+δ)/‖w‖ := by field_simp
        rw [this]
        exact div_nonneg (by linarith) hn.le
    have hcw : dist c w = r/8 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div, norm_norm,
        div_mul_cancel₀ _ hn.ne', Real.norm_eq_abs, hδ]
    refine ⟨c,fun z hz => ⟨?_,?_⟩⟩
    · rw [mem_ball_iff_norm] at hz
      have h3 := abs_le.mp ((abs_norm_sub_norm_le z c).trans hz.le)
      exact ⟨by linarith [h3.1],by linarith [h3.2]⟩
    · rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z c w]
  have ha : |r/8| = r/8 := abs_of_pos (by positivity)
  by_cases h : ‖w‖ ≤ 3*P.R
  · exact key (r/8) ha (by linarith [hw.1]) (by linarith)
  · exact key (-(r/8)) (by rw [abs_neg, ha]) (by linarith) (by linarith [hw.2])

/-- Volume of one ball in one copy, by the change of variables. -/
theorem ball_volume (β : Bool) {r : ℝ} (hr : 0 < r) {c : E} (hc : Metric.ball c (r/8) ⊆ P.shell) :
    r^3 ≤ 16000 * (P.coordMeasure (P.smoothFactor ℓ hℓ hT)).real
      {x | P.arc x = β ∧ P.place a x ∈ Metric.ball c (r/8)} := by
  let F := P.smoothFactor ℓ hℓ hT
  let B := Metric.ball c (r/8)
  have hB : MeasurableSet B := measurableSet_ball
  have h1 : P.coordMeasure F {x | P.arc x = β ∧ P.place a x ∈ B} =
      ∫⁻ z in B, ENNReal.ofReal (P.conformal F β z ^ 3) := by
    have hp := congrArg (fun μ => μ B) (P.push a F β)
    rw [Measure.map_apply (P.place_measurable a) hB, Measure.restrict_apply (P.place_measurable a hB),
      withDensity_apply _ hB, Measure.restrict_restrict hB, inter_eq_left.mpr hc] at hp
    rw [← hp]
    congr 1
    ext x
    exact and_comm
  have h2 : ENNReal.ofReal (1/125) * volume B ≤ P.coordMeasure F {x | P.arc x = β ∧ P.place a x ∈ B} := by
    rw [h1, ← setLIntegral_const]
    refine setLIntegral_mono' hB fun z hz => ENNReal.ofReal_le_ofReal ?_
    have := pow_le_pow_left₀ (by norm_num) (P.conformal_bounds hℓ hT β (hc hz)).1 3
    norm_num at this ⊢
    exact this
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h3
  change _ ≤ (P.coordMeasure F).real _ at h3
  have h4 : (r/8)^3 * 4 ≤ (r/8)^3 * (π*4/3) :=
    mul_le_mul_of_nonneg_left (by linarith [pi_gt_three]) (by positivity)
  have h5 : (r/8)^3 = r^3/512 := by ring
  rw [h5] at h3 h4
  linarith

theorem exists_blocks {r : ℝ} (hr : 0 < r) (hR : r ≤ P.R) :
    ∃ (m : ℕ) (b : Coordinates → Fin m), Measurable b ∧
      (∀ j, r^3 ≤ 16000 * (P.coordMeasure (P.smoothFactor ℓ hℓ hT)).real {x | b x = j}) ∧
      ∀ x y, b x = b y → P.arc x = P.arc y ∧ ‖P.place a x - P.place a y‖ ≤ 2*r := by
  obtain ⟨m,pick,c,hp,hc,hcov,hsep⟩ := P.exists_pick hr ⟨_,P.place_shell a (0,0,0)⟩
  let q := Fintype.equivFin (Bool × Fin m)
  let b := fun x => q (P.arc x,pick (P.place a x))
  refine ⟨_,b,Measurable.of_discrete.comp
    (P.arc_measurable.prodMk (hp.comp (P.place_measurable a))),fun j => ?_,fun x y h => ?_⟩
  · obtain ⟨w,hw⟩ := P.inner_center hr hR (hc (q.symm j).2)
    refine (P.ball_volume a hℓ hT (q.symm j).1 hr (hw.trans inter_subset_left)).trans ?_
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (by norm_num)
    rintro x ⟨hx,hx'⟩
    change q (P.arc x,pick (P.place a x)) = j
    rw [hx, hsep _ _ (Metric.mem_ball.mp (hw hx').2), Prod.mk.eta, Equiv.apply_symm_apply]
  · have he := q.injective h
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    refine ⟨h1,?_⟩
    have d1 := hcov _ (P.place_shell a x)
    have d2 := hcov _ (P.place_shell a y)
    rw [h2] at d1
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (P.place a x) (P.place a y) (c (pick (P.place a y)))]

end Ordered.Charts.Physical
end
