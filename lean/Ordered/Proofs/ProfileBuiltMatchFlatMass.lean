-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchFlatLimit

/-! The residuals of the folded graphs converge to the limit of the ring residuals. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField RingModes.Model
open Annular.Data (fill limit_congr constant_limit)

variable (P : Charts.Physical) {v : E} (a : Motion.Axes v)
  (S : P.HeatFamily (factor P)) {c A₀ : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
  (Y : ∀ i, P.Folded a (factor P) (n i) c)
  (hY : ∀ i, Thermal.MarkovHeatSemigroup (Y i).G.w (Y i).G.matrix (Y i).G.kernel A₀)
  (hop : ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ i,
      (((Y i).cells.embedded t).diff (S.kernel t)).Small (P.coordMeasure (factor P)) (δ i))
  {d b₀ : ℝ} (hd : (P.coordMeasure (factor P)).real univ ≤ d) (hu : P.lam*5 ≤ d) (h₀ : 0 < b₀)
  (hb₀ : b₀*25 ≤ P.lam) (g : Coordinates → ℝ)
  (hf : ∀ i j, matchZone P a (Y i) j → (factor P).f ((Y i).time j) = P.profile ((Y i).time j))
  {D₁ D₃ : Coordinates → ℝ} (hm₁ : Measurable D₁) (hm₃ : Measurable D₃)
  (hdiag : ∀ s, ∃ D : Coordinates → ℝ, Converges (P.coordMeasure (factor P))
      (fun i => ((Y i).windowOf (1/4) s).indicator (Y i).delta) ((P.zoneOf (1/4) s).indicator D) ∧
    ∀ᵐ x ∂P.coordMeasure (factor P), x ∈ P.zoneOf (1/4) s → D x = matchDiagLimit P D₁ x)
  (hcube : ∀ s, ∃ D : Coordinates → ℝ, Converges (P.coordMeasure (factor P))
      (fun i => ((Y i).windowOf (1/4) s).indicator (Y i).cube) ((P.zoneOf (1/4) s).indicator D) ∧
    ∀ᵐ x ∂P.coordMeasure (factor P), x ∈ P.zoneOf (1/4) s → D x = matchCubeLimit P D₃ x)
  (hg : Measurable g) {g₀ : ℝ} (hgb : ∀ x, |g x| ≤ g₀)
  (hgm : ∀ᵐ x ∂P.coordMeasure (factor P),
    g x / 2 = matchMass P width_pos (width_small P) S D₁ D₃ P.profile x)
  {Λ : ℝ} {q : ℕ → ℝ → ℝ} {r : ℝ → ℝ} (hq : MatchTests P Λ q r)
  (he : ∀ i, (Y i).G.energy ((Y i).quarticOf (q i)) ≤ d)
  (hr : ∀ i j, |matchResidual P a (Y i) g (q i) j| ≤ d)
  (hp : MatchTests P Λ (fun _ => P.profile) P.profile)
  (hep : ∀ i, (Y i).G.energy ((Y i).quarticOf P.profile) ≤ d)
  (hrp : ∀ i j, |matchResidual P a (Y i) g P.profile j| ≤ d)
  (hbuf : ∀ t ∈ Icc 0 P.period, P.R * P.profile t ∉ P.zoneRadii (1/4) → r t = P.profile t)

theorem match_clock_meas : Measurable P.clock := (AxisCells.rep_measurable _).comp measurable_fst

theorem match_profile_meas : Measurable (fun x => P.profile (P.clock x)) :=
  (show Measurable P.profile by unfold Charts.Physical.profile; fun_prop).comp (match_clock_meas P)

include hm₁ in
theorem matchDiagLimit_meas : Measurable (matchDiagLimit P D₁) := by
  have h := match_profile_meas P
  unfold matchDiagLimit Charts.Physical.B
  fun_prop

include hm₃ in
theorem matchCubeLimit_meas : Measurable (matchCubeLimit P D₃) := by
  have h := match_profile_meas P
  unfold matchCubeLimit Charts.Physical.J
  exact hm₃.add (measurable_const.sub ((Real.measurable_log.comp h).div_const _))

include hn hY hop hd hu h₀ hb₀ hf hm₁ hm₃ hdiag hcube hg hgb hgm hq he hr hp hep hrp hbuf in
theorem matchFolded_mass : Converges (P.coordMeasure (factor P))
    (fun i x => matchResidual P a (Y i) g (q i) ((Y i).vertex x) / 2)
    (matchMass P width_pos (width_small P) S D₁ D₃ r) := by
  let ν := P.coordMeasure (factor P)
  let K := fun x => P.k (r (P.clock x)) ((factor P).f (P.clock x))
  let K₀ := fun x => P.k (P.profile (P.clock x)) ((factor P).f (P.clock x))
  let corr := matchCorrection P width_pos (width_small P) S
  let W := fun (s : Bool) i => (Y i).windowOf (1/4) s
  let Z := fun s : Bool => P.zoneOf (1/4) s
  have hK : Converges ν (fun i x => (Y i).quarticOf (q i) ((Y i).vertex x)) K :=
    matchFolded_coupling P a hn Y hq
  have hK₀ : Converges ν (fun i x => (Y i).quartic ((Y i).vertex x)) K₀ :=
    matchFolded_coupling P a hn Y hp
  have hI : Converges ν (fun i x => (Y i).G.increment (Y i).valid.C ((Y i).quarticOf (q i))
      ((Y i).vertex x)) (corr r) :=
    matchFolded_increment P a S hn Y hY hop hd hu h₀ hb₀ g hq he hr
  have hI₀ : Converges ν (fun i x => (Y i).G.increment (Y i).valid.C (Y i).quartic
      ((Y i).vertex x)) (corr P.profile) :=
    matchFolded_increment P a S hn Y hY hop hd hu h₀ hb₀ g hp hep hrp
  have hA : Converges ν (fun i x => (Y i).cells.avg g ((Y i).vertex x)) g :=
    P.average_limit a width_pos (width_small P) hn Y hg g₀ hgb
  have hmw (s) (i) : MeasurableSet (W s i) := match_window_meas P a (Y i) (1/4) s
  have hwin (s) : ∀ᵐ x ∂ν, ∀ᶠ i in atTop, x ∈ W s i ↔ x ∈ Z s :=
    P.window_limit_zone a width_pos (width_small P) s hn Y (1/4)
  have hfl : Converges ν (fun i x => dFlat P.lam P.mu ((Y i).quarticOf (q i) ((Y i).vertex x)/P.lam))
      (fun x => dFlat P.lam P.mu (K x/P.lam)) := by
    refine Converges.ae (fun i => (Y i).cells.step
      (fun j => dFlat P.lam P.mu ((Y i).quarticOf (q i) j/P.lam))) (ae_of_all _ fun x => ?_)
    have hx := (P.quartic_limit_zone a width_pos (width_small P) hn Y hq.each
      (fun _ ht => hq.lim.tendsto_at ht) x).div_const P.lam
    have hpos : 0 < K x/P.lam := div_pos (div_pos (mul_pos P.hlam (zero_lt_one.trans_le
      (hq.limit.range _ (match_clock_mem x)).1)) ((factor P).positive _)) P.hlam
    have hc : ContinuousAt (dFlat P.lam P.mu) (K x/P.lam) := by
      have hl := Real.continuousAt_log hpos.ne'
      unfold dFlat
      fun_prop
    exact hc.tendsto.comp hx
  let diag := fun (s : Bool) i x => if x ∈ W s i then (Y i).delta x else matchDiagLimit P D₁ x
  let cube := fun (s : Bool) i x => if x ∈ W s i then (Y i).cube x else matchCubeLimit P D₃ x
  have hdl (s) : Converges ν (diag s) (matchDiagLimit P D₁) := by
    obtain ⟨D,hD,hD'⟩ := hdiag s
    exact fill hD (matchDiagLimit_meas P hm₁) (hmw s) (hwin s) hD'
  have hcl (s) : Converges ν (cube s) (matchCubeLimit P D₃) := by
    obtain ⟨D,hD,hD'⟩ := hcube s
    exact fill hD (matchCubeLimit_meas P hm₃) (hmw s) (hwin s) hD'
  have hc := Converges.const ν
  have hE (s) := ((hfl.add (((hc 12).mul hK).mul (hdl s))).add
    ((hc 96).mul (Charts.Physical.bracket_limit hK (hcl s) hI)))
  have hO := hA.add (((hc 96).mul hK₀).mul (hI.sub hI₀))
  have hall := (((hE false).paste ((hE true).paste hO (hmw true) (hwin true)) (hmw false)
    (hwin false)).div (hc 2) (ae_of_all _ fun _ => by norm_num))
  refine limit_congr (hall.congr (fun i x => ?_) (fun _ => rfl)) ?_
  · have hin (s : Bool) (hx : x ∈ W s i) : dFlat P.lam P.mu ((Y i).quarticOf (q i) ((Y i).vertex x)/P.lam) +
        12 * (Y i).quarticOf (q i) ((Y i).vertex x) * diag s i x + 96 * Charts.Physical.bracket
          ((Y i).quarticOf (q i) ((Y i).vertex x)) (cube s i x)
          ((Y i).G.increment (Y i).valid.C ((Y i).quarticOf (q i)) ((Y i).vertex x)) =
        matchResidual P a (Y i) g (q i) ((Y i).vertex x) := by
      have hz : matchZone P a (Y i) ((Y i).vertex x) := hx.2
      rw [matchResidual_in P a (Y i) g (q i) hz]
      have h₁ : diag s i x = (Y i).delta x := ite_eq_left hx
      have h₂ : cube s i x = (Y i).cube x := ite_eq_left hx
      have hk : (Y i).quarticOf (q i) ((Y i).vertex x)/P.lam =
          q i ((Y i).time ((Y i).vertex x)) / P.profile ((Y i).time ((Y i).vertex x)) := by
        have hl := P.hlam.ne'
        have hp0 : P.profile ((Y i).time ((Y i).vertex x)) ≠ 0 := (Real.exp_pos _).ne'
        unfold Charts.Physical.Folded.quarticOf Charts.Physical.k
        rw [hf i _ hz]
        field_simp
      rw [h₁,h₂,hk]
      rfl
    by_cases hx : x ∈ W false i
    · simp only [Pi.add_apply,indicator_of_mem hx,indicator_of_notMem (notMem_compl_iff.mpr hx),
        add_zero]
      exact congrArg (· / 2) (hin false hx)
    · by_cases hy : x ∈ W true i
      · simp only [Pi.add_apply,indicator_of_notMem hx,indicator_of_mem (mem_compl hx),
          indicator_of_mem hy,indicator_of_notMem (notMem_compl_iff.mpr hy),add_zero,zero_add]
        exact congrArg (· / 2) (hin true hy)
      · have hz : ¬matchZone P a (Y i) ((Y i).vertex x) := fun h => by
          cases hs : (Y i).copy ((Y i).vertex x)
          · exact hx ⟨hs,h⟩
          · exact hy ⟨hs,h⟩
        simp only [Pi.add_apply,indicator_of_notMem hx,indicator_of_mem (mem_compl hx),
          indicator_of_notMem hy,indicator_of_mem (mem_compl hy),zero_add]
        rw [matchResidual_out P a (Y i) g (q i) hz]
  · have hpos : ∀ t ∈ Icc 0 P.period, 0 < r t := fun t ht =>
      zero_lt_one.trans_le (hq.limit.range t ht).1
    filter_upwards [hgm] with x hx
    by_cases h₁ : x ∈ Z false
    · simp only [Pi.add_apply,indicator_of_mem h₁,indicator_of_notMem (notMem_compl_iff.mpr h₁),
        add_zero]
      exact match_zone_mass P S hpos false h₁
    · by_cases h₂ : x ∈ Z true
      · simp only [Pi.add_apply,indicator_of_notMem h₁,indicator_of_mem (mem_compl h₁),
          indicator_of_mem h₂,indicator_of_notMem (notMem_compl_iff.mpr h₂),add_zero,zero_add]
        exact match_zone_mass P S hpos true h₂
      · simp only [Pi.add_apply,indicator_of_notMem h₁,indicator_of_mem (mem_compl h₁),
          indicator_of_notMem h₂,indicator_of_mem (mem_compl h₂),zero_add]
        have hz : P.R * P.profile (P.clock x) ∉ P.zoneRadii (1/4) := fun h => by
          cases hs : P.arc x
          · exact h₁ ⟨h,hs⟩
          · exact h₂ ⟨h,hs⟩
        have hb := hbuf _ (match_clock_mem x) hz
        have hk : K₀ x = K x := by change P.k _ _ = P.k _ _; rw [hb]
        change (g x + 96 * K₀ x * (corr r x - corr P.profile x))/2 = _
        have hs : (g x + 96 * K₀ x * (corr r x - corr P.profile x))/2 =
            g x/2 + 48 * K₀ x * (corr r x - corr P.profile x) := by ring
        rw [hs,hx]
        unfold matchMass Charts.Physical.ringE Charts.Physical.bracket
        dsimp only
        rw [hb]
        change _ + 48 * P.k (P.profile (P.clock x)) ((P.smoothFactor width width_pos (width_small P)).f
          (P.clock x)) * (matchCorrection P width_pos (width_small P) S r x -
            matchCorrection P width_pos (width_small P) S P.profile x) = _
        ring

end Ordered.Profile.Built
end
