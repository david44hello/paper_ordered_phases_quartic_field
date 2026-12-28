-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchTest

/-! The ring laws and the folded laws, for the test and for the base, have common free limits. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Charts Curvature Collars Pressure QuarticField RingModes RingModes.Model Annular
open Annular.Data (limit_bound)

variable {R b lam mu : ℝ} {B : Budget} (K : Kernel R B) (hl : 0 < lam)

theorem matchRing_cast {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j : ℕ) {Λ d a b : ℝ} {Q : Ring R lam}
    (hQ : Q = graph K hn hl mu j) (Z : Q.Conformal) (hZ : RingLaw (P := metric K hl mu) Z)
    (C : MatchCaps (metric K hl mu) width_pos (width_small _) Λ d a b)
    {q : ℝ → ℝ} (ha : Valid R q) (hq : (metric K hl mu).LipProfile Λ q)
    (hr : ∀ y, |profileResidual (metric K hl mu) width_pos (width_small _) (matchModel K hl mu hn)
      (matchGrid K hl mu j) (matchGrid_two K hl mu j) q y| ≤ d) :
    Nonempty (MatchAttached (Z.physical ha) (matchRing (metric K hl mu) width_pos (width_small _)
      (matchModel K hl mu hn) (matchGrid K hl mu j) C (matchGrid_two K hl mu j) hq hr)) := by
  subst hQ
  exact ⟨matchRing_attached Z hZ C ha hq hr⟩

theorem match_core (L : FiniteParts.Flux.Resolution R) (hBR : K.K.BR1 = L.B) (hJR : K.K.JR1 = L.J)
    {v : E} (e : Motion.Axes v) (hb : 0 < b) (hb' : 4 ≤ b) (hR : 8 ≤ R)
    {n m : ℕ → ℕ} (hn : ∀ i, 2 ≤ n i) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5)
    (hax : Tendsto a atTop (𝓝 x)) (Z : Grids B R lam hb a)
    (hZ : ∀ i, Z.P i = graph K (hn i) hl mu (m i))
    (hZ' : ∀ i, RingLaw (P := metric K hl mu) (Z.Q i)) :
    ∃ (n₀ : ℕ) (c : ℝ) (Y : ∀ i, (metric K hl mu).Folded e (factor (metric K hl mu)) (i+n₀+1) c)
      (C : ℕ → Cartesian R lam mu), (∀ i, FoldedLaw (metric K hl mu) e (Y i) (C i)) ∧
      ∀ w, Law.Matched (fun i => Z.KLaw ha i w) (fun i => (C i).law (ramp R hb) (ha i) w) := by
  let P := metric K hl mu
  have hρ : 20*width ≤ (1/4:ℝ) := by norm_num [width]
  obtain ⟨S,hS⟩ := P.exists_heat width_pos (width_small P)
  obtain ⟨c₀,-,hmesh⟩ := P.exists_folded e width_pos (width_small P)
  obtain ⟨A₁,hA₁,hheat⟩ := P.folded_heat e width_pos (width_small P) c₀
  obtain ⟨E₀,hE⟩ := P.folded_energy_zone e width_pos (width_small P) c₀ 6
  obtain ⟨D₁,hm₁,hc₁,hd₁⟩ := P.ring_diagonal_zone e width_pos (width_small P) S hS L
  obtain ⟨hint,hm₃,hc₃⟩ := P.ring_cube_zone e width_pos (width_small P) S hS L
  let D₃ := fun x => ∫ y, P.ringCubic e (factor P) L S x y ∂P.coordMeasure (factor P)
  -- the ring graphs
  have _ : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  let H := fun i => matchModel K hl mu (hn i)
  let g := fun i => matchGrid K hl mu (m i)
  have hN : ∀ i, 2 ≤ (g i).N := fun i => matchGrid_two K hl mu (m i)
  have hgm : Tendsto (fun i => (g i).m) atTop atTop := (fine_full P.radius_pos).comp hm
  have hgN : Tendsto (fun i => (g i).N) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) hm
    change m i ≤ 2*(m i+2)
    omega
  let q := fun (w : Bool) i => test (ramp P.R hb) (a i) w
  let r := fun w : Bool => test (ramp P.R hb) x w
  have ht (w : Bool) : MatchTests P 6 (q w) (r w) := match_tests P hb hb' ha hx hax w
  obtain ⟨d₀,N₀,hbound⟩ := profile_bound P width_pos (width_small P) 6
  obtain ⟨D,-,hD⟩ := match_absorb (T := fun i D => ∀ w y,
      |profileResidual P width_pos (width_small P) (H i) (g i) (hN i) (q w i) y| ≤ D)
    (fun i x y hxy h w z => (h w z).trans hxy) (fun i => by
      obtain ⟨D,hD⟩ := (Set.finite_range (fun p : Bool × IndexAt (n i) (g i) =>
        |profileResidual P width_pos (width_small P) (H i) (g i) (hN i) (q p.1 i) p.2|)).bddAbove
      exact ⟨D,fun w y => hD ⟨(w,y),rfl⟩⟩)
    ((hgN.eventually_ge_atTop N₀).mono fun i hi w y => hbound (H i) (g i) (hN i) hi _ ((ht w).each i) y)
  -- the bounds
  let mf := matchMass P width_pos (width_small P) S D₁ D₃ P.profile
  obtain ⟨M,hM⟩ := matchResidual_bound P e hR hb hb' c₀ A₁ 6 |D|
  obtain ⟨d,hd⟩ := Finset.exists_le ({D,M,E₀,(P.coordMeasure (factor P)).real univ,P.lam*5,
    25^3 * (P.period * (4*Real.pi*P.R^2)),25 * (matchSlope P width_pos (width_small P) 6 ^ 2 *
      (P.period * (4*Real.pi*P.R^2)))} : Finset ℝ)
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq] at hd
  obtain ⟨hdD,hdM,hdE,hdν,hdl,hdv,hde⟩ := hd
  let A := max A₁ (8 * √(ScaleEvolution.Conformal.costNash (4*16*Charts.Latitude.spatialConstant)))
  have hlam : 0 < P.lam := hl
  have h₀ : 0 < P.lam/25 := by positivity
  have hb₀ : P.lam/25*25 ≤ P.lam := (div_mul_cancel₀ _ (by norm_num)).le
  have caps : MatchCaps P width_pos (width_small P) 6 d A (P.lam/25) :=
    ⟨by norm_num,le_max_right _ _,hdv,h₀,hb₀,hdl,hde⟩
  have hrd (w : Bool) (i) (y) : |profileResidual P width_pos (width_small P) (H i) (g i) (hN i)
      (q w i) y| ≤ d := (hD i w y).trans hdD
  have hL₁ := hc₁ n (fun i => (g i).m) (fun i => (g i).N) hn hn' hgm hgN
  have hL₃ := hc₃ n (fun i => (g i).m) (fun i => (g i).N) hn hn' hgm hgN
  let ringFree := fun w : Bool => matchRings_free width_pos (width_small P) S H g caps hN (ht w)
    (hrd w) hn' hgm hgN hS hL₁ hL₃
  have hmf : ∀ᵐ x ∂P.coordMeasure (factor P), |mf x| ≤ D/2 := by
    refine limit_bound (ringFree false).residual fun i x => ?_
    change |profileResidual P width_pos (width_small P) (H i) (g i) (hN i) (q false i) _ / 2| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hD i false _) (by norm_num)
  have hD0 : 0 ≤ |D| := abs_nonneg D
  have hprof : Measurable P.profile := (continuous_profile R).measurable
  let G := fun x => max (-|D|) (min |D| (2*mf x))
  have hmfm : Measurable mf := matchMass_meas P hprof S hm₁ hm₃
  have hGm : Measurable G := measurable_const.max (measurable_const.min (hmfm.const_mul 2))
  have hGb (x) : |G x| ≤ |D| :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hGe : ∀ᵐ x ∂P.coordMeasure (factor P), G x / 2 = mf x := by
    filter_upwards [hmf] with x hx
    have h := abs_le.mp hx
    have h' := le_abs_self D
    unfold G
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  -- the folded graphs
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hmesh.and (hheat.and (hE.and (hM.and
    ((P.exists_grid_zone e width_pos (width_small P) false hρ).and
      (P.exists_grid_zone e width_pos (width_small P) true hρ))))))
  let k := fun i : ℕ => i+n₀+1
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun i => (by omega : i ≤ i+n₀+1)) tendsto_id
  have hf := fun i => hn₀ (k i) (show n₀ ≤ i+n₀+1 by omega)
  let Y : ∀ i, P.Folded e (factor P) (k i) c₀ := fun i => (hf i).1.some
  have hY₁ := fun i => (hf i).2.1 (Y i)
  have hY := fun i => Annular.Data.MetricData.heat_mono (le_max_left A₁ _ : A₁ ≤ A) (hY₁ i)
  have hexact : ∀ i j, matchZone P e (Y i) j →
      (factor P).f ((Y i).time j) = P.profile ((Y i).time j) := by
    intro i j hj
    cases hs : (Y i).copy j
    · obtain ⟨_,-,h⟩ := (hf i).2.2.2.2.1
      exact ((h c₀ (Y i)).1 j ⟨hs,hj⟩).2.2
    · obtain ⟨_,-,h⟩ := (hf i).2.2.2.2.2
      exact ((h c₀ (Y i)).1 j ⟨hs,hj⟩).2.2
  have hop := P.folded_limit e width_pos (width_small P) S hS
    (P.generates e width_pos (width_small P) S hS) hk Y hY₁
  have hdiag : ∀ s, ∃ D : Coordinates → ℝ, Converges (P.coordMeasure (factor P))
      (fun i => ((Y i).windowOf (1/4) s).indicator (Y i).delta) ((P.zoneOf (1/4) s).indicator D) ∧
      ∀ᵐ x ∂P.coordMeasure (factor P), x ∈ P.zoneOf (1/4) s → D x = matchDiagLimit P D₁ x := by
    intro s
    obtain ⟨D₂,-,h₁,h₂⟩ := P.cubic_diagonal_zone e width_pos (width_small P) s hk Y S hY₁ hop hρ
    exact ⟨D₂,h₁,P.diagonal_match_zone e width_pos (width_small P) s S L hρ hS hBR hd₁ h₂⟩
  have hcube : ∀ s, ∃ D : Coordinates → ℝ, Converges (P.coordMeasure (factor P))
      (fun i => ((Y i).windowOf (1/4) s).indicator (Y i).cube) ((P.zoneOf (1/4) s).indicator D) ∧
      ∀ᵐ x ∂P.coordMeasure (factor P), x ∈ P.zoneOf (1/4) s → D x = matchCubeLimit P D₃ x := by
    intro s
    obtain ⟨h₁,h₂⟩ := P.cubic_cube_zone e width_pos (width_small P) s hk Y S hY₁ hop hρ
    exact ⟨_,h₂,P.cube_match_zone e width_pos (width_small P) s S L hρ hJR hint h₁⟩
  have hen (w : Bool) (i) : (Y i).G.energy ((Y i).quarticOf (q w i)) ≤ d :=
    ((hf i).2.2.1 (Y i) _ ((ht w).each i)).trans hdE
  have hrf (w : Bool) (i) (j) : |matchResidual P e (Y i) G (q w i) j| ≤ d :=
    ((hf i).2.2.2.1 (Y i) (hY₁ i) G hGb (a i) w (ha i) ((ht w).each i) j).trans hdM
  have hbuf (w : Bool) : ∀ t ∈ Icc 0 P.period, P.R * P.profile t ∉ P.zoneRadii (1/4) →
      r w t = P.profile t := fun t ht h => match_buffer_time P hR hb hb' x w ht h
  let flatFree := fun w : Bool => (⟨
    (matchFolded_operator P e S Y hY hop hdν hdl h₀ hb₀ G (ht w) (hen w) (hrf w)).heat _
      S.measurable S.half,
    matchFolded_coupling P e hk Y (ht w),
    matchFolded_mass P e S hk Y hY hop hdν hdl h₀ hb₀ G hexact hm₁ hm₃ hdiag hcube hGm hGb hGe
      (ht w) (hen w) (hrf w) (ht false) (hen false) (hrf false) (hbuf w)⟩ :
    ScaleEvolution.Grid.Free (matchFoldeds P e Y hY hdν hdl h₀ hb₀ G (ht w) (hen w) (hrf w))
      (fun t => (S.kernel t).val) (fun x => P.k (r w (P.clock x)) ((factor P).f (P.clock x)))
      (matchMass P width_pos (width_small P) S D₁ D₃ (r w)))
  refine ⟨n₀,c₀,Y,fun i => matchCartesian P e (Y i) G,fun i => matchCartesian_folded P e (Y i) G,
    fun w => ?_⟩
  exact matchAttached_law
    (fun i => (matchRing_cast K hl (hn i) (m i) (hZ i) (Z.Q i) (hZ' i) caps
      (valid_test (ramp R hb) (Z.P i).hR (ha i) w) ((ht w).each i) (hrd w i)).some)
    (fun i => (matchFolded_attached P e (Y i) G hR hb hb' (hexact i) (ha i) hdν hdl h₀ hb₀ (hY i) w
      ((ht w).each i) (hen w i) (hrf w i)).some)
    (match_coupling_meas P (match_test_meas P hb x w))
    (matchMass_meas P (match_test_meas P hb x w) S hm₁ hm₃) (ringFree w) (flatFree w)

end Ordered.Profile.Built
end
