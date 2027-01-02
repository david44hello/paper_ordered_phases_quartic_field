-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoPolar
public import Ordered.Proofs.LatitudeGeoLimitFold

/-! Volumes on the folded graph. The mass near the two spheres is small, the volume of a full cube is the cube of the conformal factor times the lattice volume, and vertex samples converge uniformly. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) (F : Factor P)

/-- Points near one of the two spheres, or outside the shell. -/
def rim (ρ : ℝ) : Set E := {z | ‖z‖ < P.R + ρ ∨ 5*P.R - ρ < ‖z‖}
def rimMass (ρ : ℝ) : ℝ := (P.coordMeasure F).real (P.place a ⁻¹' P.rim ρ)

theorem rim_meas (ρ : ℝ) : MeasurableSet (P.rim ρ) :=
  (measurableSet_lt continuous_norm.measurable measurable_const).union
    (measurableSet_lt measurable_const continuous_norm.measurable)

theorem rim_mono {r s : ℝ} (h : r ≤ s) : P.rim r ⊆ P.rim s := by
  rintro z (hz | hz)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem rimMass_mono {r s : ℝ} (h : r ≤ s) : P.rimMass a F r ≤ P.rimMass a F s :=
  measureReal_mono (preimage_mono (P.rim_mono h))

theorem rimMass_nn (r : ℝ) : 0 ≤ P.rimMass a F r := measureReal_nonneg

theorem copy_meas (b : Bool) : MeasurableSet {x : Coordinates | P.arc x = b} := by
  have h : Measurable P.clock := (AxisCells.rep_measurable _).comp measurable_fst
  have h1 : MeasurableSet {x : Coordinates | P.period/2 < P.clock x} :=
    measurableSet_lt measurable_const h
  cases b
  · have : {x : Coordinates | P.arc x = false} = {x | P.period/2 < P.clock x}ᶜ := by
      ext x; simp [arc]
    rw [this]; exact h1.compl
  · have : {x : Coordinates | P.arc x = true} = {x | P.period/2 < P.clock x} := by
      ext x; simp [arc]
    rw [this]; exact h1

theorem closed_meas : MeasurableSet P.shell :=
  measurableSet_Icc.preimage continuous_norm.measurable

/-- The mass of a set in one copy. -/
theorem copy_mass (b : Bool) {A : Set E} (hA : MeasurableSet A) :
    P.coordMeasure F (P.place a ⁻¹' A ∩ {x | P.arc x = b}) =
      ∫⁻ z in A, ENNReal.ofReal (P.conformal F b z^3) ∂volume.restrict P.shell := by
  rw [← withDensity_apply _ hA, ← P.push a F b, Measure.map_apply (P.place_measurable a) hA,
    Measure.restrict_apply (P.place_measurable a hA)]

theorem sphere_null : P.coordMeasure F (P.place a ⁻¹' {z | ‖z‖ ≤ P.R ∨ 5*P.R ≤ ‖z‖}) = 0 := by
  let A : Set E := {z | ‖z‖ ≤ P.R ∨ 5*P.R ≤ ‖z‖}
  have hA : MeasurableSet A :=
    (measurableSet_le continuous_norm.measurable measurable_const).union
      (measurableSet_le measurable_const continuous_norm.measurable)
  have h0 : volume.restrict P.shell A = 0 := by
    rw [Measure.restrict_apply hA]
    refine measure_mono_null (t := Metric.sphere 0 P.R ∪ Metric.sphere 0 (5*P.R)) ?_ ?_
    · rintro z ⟨hz | hz, h1, h2⟩
      · exact Or.inl (by rw [mem_sphere_zero_iff_norm]; exact le_antisymm hz h1)
      · exact Or.inr (by rw [mem_sphere_zero_iff_norm]; exact le_antisymm h2 hz)
    · rw [measure_union_null_iff]
      exact ⟨Measure.addHaar_sphere _ _ _, Measure.addHaar_sphere _ _ _⟩
  have h1 (b : Bool) : P.coordMeasure F (P.place a ⁻¹' A ∩ {x | P.arc x = b}) = 0 := by
    rw [P.copy_mass a F b hA]
    exact setLIntegral_measure_zero _ _ h0
  refine measure_mono_null (t := (P.place a ⁻¹' A ∩ {x | P.arc x = false}) ∪
    (P.place a ⁻¹' A ∩ {x | P.arc x = true})) (fun x hx => ?_)
    (measure_union_null (h1 false) (h1 true))
  rcases h : P.arc x with _ | _
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr ⟨hx,h⟩

theorem rim_small {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, P.rimMass a F ρ ≤ ε := by
  let s (k : ℕ) : Set Coordinates := P.place a ⁻¹' P.rim (1/((k:ℝ)+1))
  have h1 : Tendsto (P.coordMeasure F ∘ s) atTop (𝓝 (P.coordMeasure F (⋂ k, s k))) := by
    apply tendsto_measure_iInter_atTop
    · exact fun k => (P.place_measurable a (P.rim_meas _)).nullMeasurableSet
    · intro k l hkl
      exact preimage_mono (P.rim_mono (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hkl)))
    · exact ⟨0, measure_ne_top _ _⟩
  have h0 : P.coordMeasure F (⋂ k, s k) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (P.sphere_null a F)
    rw [mem_iInter] at hx
    change ‖P.place a x‖ ≤ P.R ∨ 5*P.R ≤ ‖P.place a x‖
    by_contra hn
    push Not at hn
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < min (‖P.place a x‖ - P.R)
      (5*P.R - ‖P.place a x‖) from lt_min (by linarith [hn.1]) (by linarith [hn.2]))
    rw [lt_min_iff] at hk
    rcases hx k with h | h <;> linarith [hk.1, hk.2]
  rw [h0] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h2
  obtain ⟨k,hk⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  exact ⟨1/((k:ℝ)+1), by positivity, hk.le⟩

variable {P a F}

theorem place_in (x : Coordinates) : P.place a x ∈ P.shell := by
  have hR := P.radius_pos
  have hc : P.clock x ∈ Ico 0 P.period := AxisCells.rep_mem P.period_pos _
  have h0 : 0 ≤ min (P.clock x) (P.period - P.clock x) := le_min hc.1 (by linarith [hc.2])
  have h1 : min (P.clock x) (P.period - P.clock x) ≤ P.R * log 5 := by
    have h2 : P.period = 2*(P.R * log 5) := rfl
    rcases le_total (P.clock x) (P.R * log 5) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have h3 : 1 ≤ P.profile (P.clock x) := one_le_exp (div_nonneg h0 hR.le)
  have h4 : P.profile (P.clock x) ≤ 5 := by
    rw [← exp_log (show (0:ℝ) < 5 by norm_num)]
    exact exp_le_exp.mpr ((div_le_iff₀ hR).mpr (by linarith))
  change ‖P.place a x‖ ∈ Icc _ _
  rw [place_norm]
  exact ⟨by nlinarith, by nlinarith⟩

theorem shell_collar : P.shell = collar P.R (5*P.R) := rfl

theorem conformal_cont (b : Bool) : ContinuousOn (P.conformal F b) {0}ᶜ := by
  have hf : Continuous F.f := F.continuous.pow 2
  exact ((hf.comp_continuousOn (time_cont b)).mul continuousOn_const).div
    continuous_norm.continuousOn fun z hz => (norm_pos_iff.mpr hz).ne'

theorem factor_pos (b : Bool) {z : E} (hz : z ≠ 0) : 0 < P.conformal F b z :=
  div_pos (mul_pos (F.positive _) P.radius_pos) (norm_pos_iff.mpr hz)

namespace Folded
variable {n : ℕ} {C : ℝ} (Y : P.Folded a F n C)

def pos (i : Y.I) : E := lattice n (Y.site i)

theorem pos_shell (i : Y.I) : Y.pos i ∈ P.shell := (Y.member _ _).mp ⟨i,rfl,rfl⟩

theorem pos_ne (i : Y.I) : Y.pos i ≠ 0 := collar_ne P.radius_pos (Y.pos_shell i)

theorem weight (i : Y.I) : Y.G.w i = (P.coordMeasure F).real {x | Y.cells.site x = i} := by
  rw [Y.cells.mass, Y.exact, one_mul]

theorem const_pos (i : Y.I) : 0 < C := by
  have h1 := Y.lower i
  have h2 := Y.valid.pos i
  have h3 : 0 < mesh n^3 := pow_pos (mesh_pos n) 3
  by_contra hn
  nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hn)) h2.le]

include Y in
theorem C_pos : 0 < C := Y.const_pos (Y.cells.site 0)

theorem sum_cells (f : Y.I → ℝ) :
    (∫ x, f (Y.cells.site x) ∂P.coordMeasure F) = ∑ i, Y.G.w i * f i := by
  rw [← Y.cells.sum_eq]
  simp only [Y.exact, one_mul]

theorem rim_sum (ρ : ℝ) : (∑ i, Y.G.w i * (if Y.pos i ∈ P.rim ρ then 1 else 0)) ≤
    P.rimMass a F (ρ + 2*mesh n) := by
  rw [← Y.sum_cells]
  have hm : MeasurableSet {x | Y.pos (Y.cells.site x) ∈ P.rim ρ} := by
    have := Y.cells.step (fun i => if Y.pos i ∈ P.rim ρ then (1:ℝ) else 0)
    have he : {x | Y.pos (Y.cells.site x) ∈ P.rim ρ} =
        (fun x => if Y.pos (Y.cells.site x) ∈ P.rim ρ then (1:ℝ) else 0) ⁻¹' {1} := by
      ext x; simp
    rw [he]
    exact this (measurableSet_singleton 1)
  have hi : (fun x => if Y.pos (Y.cells.site x) ∈ P.rim ρ then (1:ℝ) else 0) =
      {x | Y.pos (Y.cells.site x) ∈ P.rim ρ}.indicator fun _ => 1 := by
    funext x; simp [indicator]
  rw [hi, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  have h1 := Y.near x
  have h2 := abs_norm_sub_norm_le (P.place a x) (lattice n (Y.site (Y.cells.site x)))
  have h3 := abs_le.mp (h2.trans h1)
  change ‖P.place a x‖ < _ ∨ _ < ‖P.place a x‖
  rcases hx with hx | hx
  · left
    change ‖lattice n _‖ < _ at hx
    linarith [h3.2]
  · right
    change _ < ‖lattice n _‖ at hx
    linarith [h3.1]

/-- Uniform convergence of the vertex samples. -/
theorem _root_.Ordered.Charts.Physical.sample_uniform {φ : Bool → E → ℝ}
    (hφ : ∀ b, ContinuousOn (φ b) {0}ᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n, mesh n < δ → ∀ (C : ℝ) (Y : P.Folded a F n C) x,
      |φ (Y.copy (Y.cells.site x)) (Y.pos (Y.cells.site x)) - φ (P.arc x) (P.place a x)| ≤ ε := by
  have hu (b : Bool) := (collar_compact P.R (5*P.R)).uniformContinuousOn_of_continuous
    ((hφ b).mono (collar_ne P.radius_pos))
  choose d hd h using fun b => Metric.uniformContinuousOn_iff.mp (hu b) ε hε
  refine ⟨min (d false) (d true)/2, by
    have := lt_min (hd false) (hd true); positivity, fun n hn C Y x => ?_⟩
  rw [Y.side x]
  have h1 : dist (Y.pos (Y.cells.site x)) (P.place a x) < min (d false) (d true) := by
    rw [dist_comm, dist_eq_norm]
    exact (Y.near x).trans_lt (by linarith)
  have h2 : dist (Y.pos (Y.cells.site x)) (P.place a x) < d (P.arc x) := by
    refine h1.trans_le ?_
    cases P.arc x
    · exact min_le_left _ _
    · exact min_le_right _ _
  have := h (P.arc x) _ (Y.pos_shell _) _ (place_in x) h2
  rw [Real.dist_eq] at this
  exact this.le

end Folded

/-- The closed lattice cube. -/
def tile (n : ℕ) (s : Site) : Set E := {z | ∀ k, |z k - lattice n s k| ≤ mesh n/2}

theorem tile_volume (n : ℕ) (s : Site) :
    MeasurableSet (tile n s) ∧ volume (tile n s) = ENNReal.ofReal (mesh n^3) := by
  let c : Fin 3 → ℝ := fun k => lattice n s k
  have he : tile n s = (WithLp.ofLp : E → Fin 3 → ℝ) ⁻¹'
      Icc (fun k => c k - mesh n/2) (fun k => c k + mesh n/2) := by
    ext z
    simp only [tile, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, abs_le]
    constructor
    · intro h
      exact ⟨fun k => by linarith [(h k).1], fun k => by linarith [(h k).2]⟩
    · intro h k
      exact ⟨by linarith [h.1 k], by linarith [h.2 k]⟩
  have hp := PiLp.volume_preserving_ofLp (Fin 3)
  refine ⟨by rw [he]; exact hp.measurable measurableSet_Icc, ?_⟩
  rw [he, hp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have h1 (k : Fin 3) : c k + mesh n/2 - (c k - mesh n/2) = mesh n := by ring
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (mesh_pos n).le]

theorem tile_near {n : ℕ} {s : Site} {z : E} (hz : z ∈ tile n s) :
    ‖z - lattice n s‖ ≤ mesh n := by
  have hm := mesh_pos n
  apply le_of_sq_le_sq _ hm.le
  rw [EuclideanSpace.norm_sq_eq]
  calc _ ≤ ∑ _k : Fin 3, (mesh n/2)^2 := Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hz k) 2
    _ ≤ _ := by simp; nlinarith [sq_nonneg (mesh n)]

theorem cell_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n, mesh n < δ → ∀ (C : ℝ) (Y : P.Folded a F n C) i, Y.pos i ∉ P.rim (4*mesh n) →
      |Y.G.w i - mesh n^3 * P.conformal F (Y.copy i) (Y.pos i)^3| ≤ ε * mesh n^3 := by
  have hu (b : Bool) := (collar_compact P.R (5*P.R)).uniformContinuousOn_of_continuous
    (((conformal_cont (F := F) b).pow 3).mono (collar_ne P.radius_pos))
  choose d hd h using fun b => Metric.uniformContinuousOn_iff.mp (hu b) ε hε
  refine ⟨min (d false) (d true), lt_min (hd false) (hd true), fun n hn C Y i hi => ?_⟩
  have hm := mesh_pos n
  let b := Y.copy i
  let z₀ := Y.pos i
  have hdb : mesh n < d b := by
    refine hn.trans_le ?_
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hr : ‖z₀‖ ∈ Icc (P.R + 4*mesh n) (5*P.R - 4*mesh n) := by
    change ¬(‖z₀‖ < _ ∨ _ < ‖z₀‖) at hi
    push Not at hi
    exact hi
  let A := tile n (Y.site i)
  obtain ⟨hA,hV⟩ := tile_volume n (Y.site i)
  have hsub : A ⊆ P.shell := fun z hz => by
    have h1 := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (tile_near hz))
    change ‖z‖ ∈ Icc _ _
    have h2 : ‖lattice n (Y.site i)‖ = ‖z₀‖ := rfl
    rw [h2] at h1
    exact ⟨by linarith [h1.1, hr.1], by linarith [h1.2, hr.2]⟩
  have hw : Y.G.w i = (∫⁻ z in A, ENNReal.ofReal (P.conformal F b z^3)).toReal := by
    rw [Y.weight, measureReal_def]
    congr 1
    have he : {x | Y.cells.site x = i} =ᵐ[P.coordMeasure F]
        (P.place a ⁻¹' A ∩ {x | P.arc x = b} : Set Coordinates) := by
      filter_upwards [Y.whole i hr] with x hx
      exact hx.trans and_comm
    rw [measure_congr he, P.copy_mass a F b hA, Measure.restrict_restrict_of_subset hsub]
  have hosc (z : E) (hz : z ∈ A) : |P.conformal F b z^3 - P.conformal F b z₀^3| ≤ ε := by
    have := h b z (hsub hz) z₀ (Y.pos_shell i) (by
      rw [dist_eq_norm]; exact (tile_near hz).trans_lt hdb)
    rw [Real.dist_eq] at this
    exact this.le
  let q := P.conformal F b z₀^3
  have hm3 : 0 < mesh n^3 := pow_pos hm 3
  have hup : (∫⁻ z in A, ENNReal.ofReal (P.conformal F b z^3)) ≤
      ENNReal.ofReal ((q+ε) * mesh n^3) := by
    calc _ ≤ ∫⁻ _z in A, ENNReal.ofReal (q+ε) := setLIntegral_mono' hA fun z hz =>
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hosc z hz)).2])
      _ = _ := by
          have : 0 < q := pow_pos (factor_pos b (Y.pos_ne i)) 3
          rw [setLIntegral_const, hV, ← ENNReal.ofReal_mul (by positivity)]
  have hlo : ENNReal.ofReal ((q-ε) * mesh n^3) ≤
      ∫⁻ z in A, ENNReal.ofReal (P.conformal F b z^3) := by
    rcases le_total (q-ε) 0 with h0 | h0
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 hm3.le)]
      exact zero_le
    calc _ = ∫⁻ _z in A, ENNReal.ofReal (q-ε) := by
          rw [setLIntegral_const, hV, ← ENNReal.ofReal_mul h0]
      _ ≤ _ := setLIntegral_mono' hA fun z hz =>
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hosc z hz)).1])
  have hfin : (∫⁻ z in A, ENNReal.ofReal (P.conformal F b z^3)) ≠ ⊤ :=
    (hup.trans_lt ENNReal.ofReal_lt_top).ne
  have k1 : Y.G.w i ≤ (q+ε) * mesh n^3 := by
    rw [hw]
    refine ENNReal.toReal_le_of_le_ofReal ?_ hup
    have : 0 < q := pow_pos (factor_pos b (Y.pos_ne i)) 3
    positivity
  have k2 : (q-ε) * mesh n^3 ≤ Y.G.w i := by
    rw [hw]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hlo
  rw [abs_le]
  constructor <;> nlinarith

end Ordered.Charts.Physical
end
