-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoZoneFrame

/-! Sampling on the folded graphs for general profiles and zones: the couplings converge at every point, also for profiles which change with the mesh, and the windows converge to the zone off two spheres. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  (s : Bool)

/-- The time of a point of the annulus is in the period. -/
theorem zone_height_mem (b : Bool) {r : ℝ} (hr : r ∈ Icc P.R (5*P.R)) :
    P.heightTime b r ∈ Icc 0 P.period := by
  have hR := P.radius_pos
  have h1 : 1 ≤ r/P.R := (one_le_div hR).mpr hr.1
  have h2 := mul_nonneg hR.le (log_nonneg h1)
  have h3 := mul_le_mul_of_nonneg_left
    (log_le_log (zero_lt_one.trans_le h1) ((div_le_iff₀ hR).mpr hr.2)) hR.le
  have h4 : P.period = 2*(P.R*log 5) := rfl
  unfold heightTime
  split <;> constructor <;> linarith

variable {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
  (Y : ∀ i, P.Folded a (P.smoothFactor ℓ hℓ hT) (n i) C)
include hn

theorem time_limit_zone (x : Coordinates) :
    Tendsto (fun i => (Y i).time ((Y i).vertex x)) atTop (𝓝 (P.clock x)) := by
  have hR := P.radius_pos
  have hp : 0 < P.R*P.profile (P.clock x) := mul_pos hR (exp_pos _)
  have hc : ContinuousAt (P.heightTime (P.arc x)) (P.R*P.profile (P.clock x)) := by
    have hl : ContinuousAt (fun r => P.R*log (r/P.R)) (P.R*P.profile (P.clock x)) :=
      continuousAt_const.mul ((continuousAt_id.div_const _).log (div_pos hp hR).ne')
    have hl' : ContinuousAt (fun r => P.period - P.R*log (r/P.R)) (P.R*P.profile (P.clock x)) :=
      continuousAt_const.sub hl
    unfold heightTime
    cases P.arc x
    · simpa using hl
    · simpa using hl'
  have h := hc.tendsto.comp ((P.place_norm a x) ▸ P.radius_limit a hℓ hT hn Y x)
  rw [P.fold_height_clock] at h
  refine h.congr fun i => ?_
  rw [Folded.time,Folded.vertex,(Y i).side]
  rfl

/-- The profile may change with the mesh. -/
theorem quartic_limit_zone {Λ : ℝ} {q : ℕ → ℝ → ℝ} (hq : ∀ i, P.LipProfile Λ (q i)) {r : ℝ → ℝ}
    (hr : ∀ t ∈ Icc 0 P.period, Tendsto (fun i => q i t) atTop (𝓝 (r t))) (x : Coordinates) :
    Tendsto (fun i => (Y i).quarticOf (q i) ((Y i).vertex x)) atTop
      (𝓝 (P.k (r (P.clock x)) ((P.smoothFactor ℓ hℓ hT).f (P.clock x)))) := by
  let F := P.smoothFactor ℓ hℓ hT
  have ht := P.time_limit_zone a hℓ hT hn Y x
  have hx : P.clock x ∈ Icc 0 P.period := Ico_subset_Icc_self (P.fold_clock_mem x)
  have hm (i : ℕ) : (Y i).time ((Y i).vertex x) ∈ Icc 0 P.period :=
    P.zone_height_mem _ (((Y i).member _ _).mp ⟨_,rfl,rfl⟩)
  have h0 : Tendsto (fun i => q i ((Y i).time ((Y i).vertex x)) - q i (P.clock x)) atTop (𝓝 0) := by
    have h1 := ((ht.sub_const (P.clock x)).abs).const_mul Λ
    rw [sub_self,abs_zero,mul_zero] at h1
    exact squeeze_zero_norm (fun i => (hq i).lip _ (hm i) _ hx) h1
  have h2 := h0.add (hr _ hx)
  simp only [zero_add,sub_add_cancel] at h2
  have hf : Continuous F.f := F.continuous.pow 2
  exact (h2.const_mul P.lam).div ((hf.tendsto _).comp ht) (F.positive _).ne'

/-- No condition on ρ is needed. -/
theorem window_limit_zone (ρ : ℝ) : ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
    ∀ᶠ i in atTop, x ∈ (Y i).windowOf ρ s ↔ x ∈ P.zoneOf ρ s := by
  have hs (r : ℝ) : ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT), ‖P.place a x‖ ≠ r := by
    refine P.fold_push_ae a _ (q := fun z => ‖z‖ ≠ r) ?_
    refine measure_mono_null (fun z hz => ?_) (Measure.addHaar_sphere volume (0:E) r)
    exact mem_sphere_zero_iff_norm.mpr (not_not.mp hz)
  filter_upwards [hs (P.R+ρ),hs (5*P.R-ρ)] with x h1 h2
  have hl := P.radius_limit a hℓ hT hn Y x
  have hz : x ∈ P.zoneOf ρ s ↔ P.arc x = s ∧ ‖P.place a x‖ ∈ Ioo (P.R+ρ) (5*P.R-ρ) := by
    rw [P.place_norm]
    exact and_comm
  have hw (i : ℕ) : x ∈ (Y i).windowOf ρ s ↔ P.arc x = s ∧
      ‖lattice (n i) ((Y i).site ((Y i).vertex x))‖ ∈ Ioo (P.R+ρ) (5*P.R-ρ) := by
    change (Y i).copy ((Y i).cells.site x) = s ∧ _ ↔ _
    rw [(Y i).side]
    rfl
  by_cases h : ‖P.place a x‖ ∈ Ioo (P.R+ρ) (5*P.R-ρ)
  · filter_upwards [hl.eventually (isOpen_Ioo.mem_nhds h)] with i hi
    rw [hw,hz]
    exact and_congr_right fun _ => ⟨fun _ => h,fun _ => hi⟩
  · have h' : ‖P.place a x‖ ∈ (Icc (P.R+ρ) (5*P.R-ρ))ᶜ :=
      fun e => h ⟨e.1.lt_of_ne h1.symm,e.2.lt_of_ne h2⟩
    filter_upwards [hl.eventually (isClosed_Icc.isOpen_compl.mem_nhds h')] with i hi
    rw [hw,hz]
    exact and_congr_right fun _ => ⟨fun e => (hi (Ioo_subset_Icc_self e)).elim,fun e => (h e).elim⟩

end Ordered.Charts.Physical
end
