-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicPoint

/-! Diagonal and cube limits of the folded graphs on a band of either copy. Every subsequence has a further one along which all rows converge, and the pointwise limits determine the limits in measure. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

/-- The points whose label lies in the band. -/
def Folded.cubicWindow {P : Physical} {v : E} {a : Motion.Axes v} {F : Factor P} {n : ℕ} {C : ℝ}
    (Y : P.Folded a F n C) (s : Bool) (W : Set ℝ) : Set Coordinates := {x | Y.CubicInner s W (Y.vertex x)}

variable (P : Physical) {v : E} {a : Motion.Axes v} {F : Factor P} {s : Bool} {W : Set ℝ} (B : P.CubicBand F s W)
  (S : P.HeatFamily F) {C A₀ : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (Y : ∀ i, P.Folded a F (n i) C)
  (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)
  (hop : ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ i,
    (((Y i).cells.embedded t).diff (S.kernel t)).Small (P.coordMeasure F) (δ i))
  (hw : ∀ᵐ x ∂P.coordMeasure F, ∀ᶠ i in atTop, x ∈ (Y i).cubicWindow s W ↔ x ∈ P.cubic_set s W)

include hY hop in
/-- The graph Green functions converge in measure on pairs. -/
theorem cubic_green_converges : TendstoInMeasure ((P.coordMeasure F).prod (P.coordMeasure F))
    (fun i p => (Y i).valid.C ((Y i).vertex p.1) ((Y i).vertex p.2)) atTop (P.resolvent S) := by
  have hs (t : ℝ) (ht : 0 < t) : Strong ((P.coordMeasure F).prod (P.coordMeasure F)) 2
      (Cells.kernel (fun i => (Y i).cells) fun i => (Y i).G.kernel t) (S.kernel t).val := by
    obtain ⟨δ,h1,h2⟩ := hop (t/2) (half_pos ht)
    have h3 := (Cells.kernel_limit (fun i => (Y i).cells) (fun i => (Y i).valid) hY
      (fun i => (cubic_folded_mass (Y i)).le)
      (fun x => by simp only [(Y _).exact]; exact tendsto_const_nhds) (half_pos ht) h2 h1).2
    rw [S.half _ (half_pos ht),add_halves] at h3
    exact h3
  have h4 := Cells.inverse_limit (fun i => (Y i).cells) (fun i => (Y i).valid) hY (D := 1) zero_le_one
    (fun i j => by rw [(Y i).exact,mul_one]) (P := fun t => (S.kernel t).val) S.measurable hs
  exact (h4.conv (by norm_num)).lim

include hY hop in
/-- Every subsequence has a further one along which all rows converge. -/
theorem cubic_green_rows (k : ℕ → ℕ) (hk : StrictMono k) : ∃ t : ℕ → ℕ, StrictMono t ∧
    ∀ᵐ x ∂P.coordMeasure F, ∀ᵐ y ∂P.coordMeasure F,
      Tendsto (fun i => (Y (k (t i))).valid.C ((Y (k (t i))).vertex x) ((Y (k (t i))).vertex y)) atTop
        (𝓝 (P.resolvent S (x,y))) := by
  obtain ⟨t,ht,h⟩ := ((P.cubic_green_converges S Y hY hop).comp hk.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨t,ht,Measure.ae_ae_of_ae_prod h⟩

theorem cubic_indicator_measurable {n : ℕ} (Y : P.Folded a F n C) (f : Y.I → ℝ) :
    Measurable ((Y.cubicWindow s W).indicator fun x => f (Y.vertex x)) := by
  have h := Y.cells.step fun j => if Y.CubicInner s W j then f j else 0
  convert h using 1
  funext x
  by_cases hx : Y.CubicInner s W (Y.vertex x)
  · exact (Set.indicator_of_mem (show x ∈ Y.cubicWindow s W from hx) _).trans (ite_eq_left hx).symm
  · exact (Set.indicator_of_notMem (show x ∉ Y.cubicWindow s W from hx) _).trans (ite_eq_right hx).symm

theorem cubic_delta_measurable {n : ℕ} (Y : P.Folded a F n C) : Measurable ((Y.cubicWindow s W).indicator Y.delta) :=
  P.cubic_indicator_measurable Y fun j => Y.valid.C j j - QuarticField.green n 0

theorem cubic_cube_measurable {n : ℕ} (Y : P.Folded a F n C) : Measurable ((Y.cubicWindow s W).indicator Y.cube) :=
  P.cubic_indicator_measurable Y fun j => mesh n^3 * (∑' z : Site, QuarticField.green n z ^ 3) - Y.G.row Y.valid.C 1 j

include hn hY hw in
/-- Pointwise limit of the diagonal along a sequence with converging rows. -/
theorem cubic_diagonal_rows (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hC : ∀ᵐ x ∂P.coordMeasure F, ∀ᵐ y ∂P.coordMeasure F,
      Tendsto (fun i => (Y (k i)).valid.C ((Y (k i)).vertex x) ((Y (k i)).vertex y)) atTop
        (𝓝 (P.resolvent S (x,y)))) :
    ∀ᵐ x ∂P.coordMeasure F, ∃ L,
      Tendsto (fun i => ((Y (k i)).cubicWindow s W).indicator (Y (k i)).delta x) atTop (𝓝 L) ∧
      (x ∈ P.cubic_set s W → P.CubicRegularAt B S a A₀ x L) ∧ (x ∉ P.cubic_set s W → L = 0) := by
  filter_upwards [hC,hw] with x h1 h0
  have h2 := hk.eventually h0
  by_cases hx : x ∈ P.cubic_set s W
  · have hin : ∀ᶠ i in atTop, x ∈ (Y (k i)).cubicWindow s W := h2.mono fun i h => h.mpr hx
    obtain ⟨L,h3,h4⟩ := P.cubic_regular_limit B (hn.comp hk) (fun i => Y (k i)) (fun i => hY (k i)) S hx hin h1
    refine ⟨L,h3.congr' ?_,fun _ => h4,fun h => (h hx).elim⟩
    filter_upwards [hin] with i hi using (Set.indicator_of_mem hi _).symm
  · refine ⟨0,tendsto_const_nhds.congr' ?_,fun h => (hx h).elim,fun _ => rfl⟩
    filter_upwards [h2] with i hi using (Set.indicator_of_notMem (fun h => hx (hi.mp h)) _).symm

include B hn hY hop hw

theorem cubic_diagonal_band : ∃ D : Coordinates → ℝ, Measurable D ∧
    Converges (P.coordMeasure F) (fun i => ((Y i).cubicWindow s W).indicator (Y i).delta) ((P.cubic_set s W).indicator D) ∧
    HasDiagonal (P.coordMeasure F) (P.cubic_set s W) (fun x => P.resolvent S x - P.flatPair a x.1 x.2) D := by
  have hK : 0 ≤ P.cubic_slope B A₀ := P.cubic_slope_nn B (Y 0) (hY 0)
  obtain ⟨t,ht,h1⟩ := P.cubic_green_rows S Y hY hop id strictMono_id
  have h2 := P.cubic_diagonal_rows B S hn Y hY hw t ht.tendsto_atTop h1
  obtain ⟨D,hD,h3⟩ := measurable_limit_of_tendsto_metrizable_ae (L := atTop)
    (fun i => (P.cubic_delta_measurable (s := s) (W := W) (Y (t i))).aemeasurable)
    (h2.mono fun x h => ⟨h.choose,h.choose_spec.1⟩)
  have h4 : ∀ᵐ x ∂P.coordMeasure F, x ∈ P.cubic_set s W → P.CubicRegularAt B S a A₀ x (D x) := by
    filter_upwards [h2,h3] with x h5 h6 hx
    obtain ⟨L,h7,h8,-⟩ := h5
    rw [tendsto_nhds_unique h6 h7]
    exact h8 hx
  refine ⟨D,hD,⟨fun i => P.cubic_delta_measurable (Y i),?_⟩,?_⟩
  · rw [exists_seq_tendstoInMeasure_atTop_iff fun i => (P.cubic_delta_measurable (Y i)).aestronglyMeasurable]
    intro k hk
    obtain ⟨u,hu,h5⟩ := P.cubic_green_rows S Y hY hop k hk
    refine ⟨u,hu,?_⟩
    filter_upwards [P.cubic_diagonal_rows B S hn Y hY hw (k ∘ u) (hk.tendsto_atTop.comp hu.tendsto_atTop) h5,h4] with x h6 h7
    obtain ⟨L,h8,h9,h10⟩ := h6
    by_cases hx : x ∈ P.cubic_set s W
    · rw [Set.indicator_of_mem hx,← P.cubic_regular_unique B S hK hx (h9 hx) (h7 hx)]
      exact h8
    · rw [Set.indicator_of_notMem hx,← h10 hx]
      exact h8
  · filter_upwards [h4,P.cubic_box_ae F] with x h5 h6 hx
    exact P.cubic_regular_average B S hK h6 hx (h5 hx)

theorem cubic_cube_band :
    (∀ᵐ x ∂P.coordMeasure F, x ∈ P.cubic_set s W → Integrable (P.flatCubicOf a F S s x) (P.coordMeasure F)) ∧
    Converges (P.coordMeasure F) (fun i => ((Y i).cubicWindow s W).indicator (Y i).cube)
      ((P.cubic_set s W).indicator fun x =>
        (∫ y, P.flatCubicOf a F S s x y ∂P.coordMeasure F) + P.flatTail a x) := by
  have key (k : ℕ → ℕ) (hk : StrictMono k) : ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ᵐ x ∂P.coordMeasure F,
        (x ∈ P.cubic_set s W → Integrable (P.flatCubicOf a F S s x) (P.coordMeasure F)) ∧
        Tendsto (fun i => ((Y (k (t i))).cubicWindow s W).indicator (Y (k (t i))).cube x) atTop
          (𝓝 ((P.cubic_set s W).indicator (fun x => (∫ y, P.flatCubicOf a F S s x y
            ∂P.coordMeasure F) + P.flatTail a x) x)) := by
    obtain ⟨t,ht,h1⟩ := P.cubic_green_rows S Y hY hop k hk
    have hkt : Tendsto (k ∘ t) atTop atTop := hk.tendsto_atTop.comp ht.tendsto_atTop
    refine ⟨t,ht,?_⟩
    filter_upwards [h1,hw] with x h2 h0
    have h3 := hkt.eventually h0
    by_cases hx : x ∈ P.cubic_set s W
    · have hin : ∀ᶠ i in atTop, x ∈ (Y (k (t i))).cubicWindow s W := h3.mono fun i h => h.mpr hx
      obtain ⟨h4,h5⟩ := P.cubic_cube_limit_at B S (hn.comp hkt) (fun i => Y (k (t i))) (fun i => hY (k (t i))) hx hin h2
      rw [Set.indicator_of_mem hx]
      refine ⟨fun _ => h4,h5.congr' ?_⟩
      filter_upwards [hin] with i hi using (Set.indicator_of_mem hi _).symm
    · rw [Set.indicator_of_notMem hx]
      refine ⟨fun h => (hx h).elim,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [h3] with i hi using (Set.indicator_of_notMem (fun h => hx (hi.mp h)) _).symm
  constructor
  · obtain ⟨t,-,h⟩ := key id strictMono_id
    exact h.mono fun x hx => hx.1
  · refine ⟨fun i => P.cubic_cube_measurable (Y i),?_⟩
    rw [exists_seq_tendstoInMeasure_atTop_iff fun i => (P.cubic_cube_measurable (Y i)).aestronglyMeasurable]
    intro k hk
    obtain ⟨t,ht,h⟩ := key k hk
    exact ⟨t,ht,h.mono fun x hx => hx.2⟩

end Ordered.Charts.Physical
end
