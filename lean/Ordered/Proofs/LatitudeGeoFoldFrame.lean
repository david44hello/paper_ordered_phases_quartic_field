-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoFoldVolume

/-! The Euclidean point and the copy determine the coordinates off the poles and the cuts. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff RealInnerProductSpace
namespace Ordered.Charts.Physical
open Profile.Annular.Data (polarArc pole_exists)

variable (P : Physical) {v : E} (a : Motion.Axes v)

/-- The half-open box without its two polar faces. -/
def openBox : Set Coordinates :=
  Ico 0 P.period ×ˢ (Ioo 0 P.latLength ×ˢ Ico 0 (2*π))

theorem openBox_measurable : MeasurableSet P.openBox :=
  measurableSet_Ico.prod (measurableSet_Ioo.prod measurableSet_Ico)

theorem weighted_mem {T : ℝ} (f : ℝ → ℝ) : ∀ᵐ x ∂AxisCells.weighted T f, x ∈ Ico 0 T :=
  ae_restrict_mem measurableSet_Ico

theorem weighted_pos {T : ℝ} (f : ℝ → ℝ) : ∀ᵐ x ∂AxisCells.weighted T f, x ∈ Ioo 0 T := by
  have h0 : ∀ᵐ x ∂AxisCells.weighted T f, x ≠ 0 := by
    refine ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le ?_)
    exact measure_singleton (0:ℝ) |> fun h => measure_mono_null (fun x hx => not_not.mp hx) h
  filter_upwards [h0,weighted_mem f] with x hx hm
  exact ⟨hm.1.lt_of_ne hx.symm,hm.2⟩

theorem openBox_ae (F : Factor P) : ∀ᵐ x ∂P.coordMeasure F, x ∈ P.openBox := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := P.clockMeasure F)
    (ν := P.latMeasure.prod lonMeasure)).ae (weighted_mem F.volumeFactor)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := P.clockMeasure F)
    (ν := P.latMeasure.prod lonMeasure)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := P.latMeasure) (ν := lonMeasure)).ae
        (weighted_pos P.meridianDensity))
  have h3 := (Measure.quasiMeasurePreserving_snd (μ := P.clockMeasure F)
    (ν := P.latMeasure.prod lonMeasure)).ae
      ((Measure.quasiMeasurePreserving_snd (μ := P.latMeasure) (ν := lonMeasure)).ae
        (weighted_mem (fun _ => 1)))
  filter_upwards [h1,h2,h3] with x hx hy hz
  exact ⟨hx,hy,hz⟩

/-- Products of the direction with the three axes. -/
theorem direction_inner (x : Coordinates) :
    let s := AxisCells.rep P.latLength x.2.1 / P.R
    let θ := AxisCells.rep (2*π) x.2.2
    ⟪(pole_exists a).choose,P.direction a x⟫ = cos s ∧
      ⟪a.w,P.direction a x⟫ = sin s * cos θ ∧ ⟪v,P.direction a x⟫ = sin s * sin θ := by
  intro s θ
  obtain ⟨he,hv,hw⟩ := (pole_exists a).choose_spec
  have hd : P.direction a x = cos s • (pole_exists a).choose + sin s • (cos θ • a.w + sin θ • v) := by
    rw [direction,polarArc,map_add,map_smul,map_smul,a.rotation_w,a.rotation_fixed _ _ hw hv]
  have h1 : ⟪(pole_exists a).choose,a.w⟫ = 0 := (real_inner_comm _ _).trans hw
  have h2 : ⟪(pole_exists a).choose,v⟫ = 0 := (real_inner_comm _ _).trans hv
  have h3 : ⟪a.w,v⟫ = 0 := (real_inner_comm _ _).trans a.orth
  rw [hd]
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,a.norm_w,a.norm_v,
    hv,hw,h1,h2,h3,a.orth]
  exact ⟨by ring,by ring,by ring⟩

theorem longitude_inj {θ φ : ℝ} (hθ : θ ∈ Ico 0 (2*π)) (hφ : φ ∈ Ico 0 (2*π))
    (hc : cos θ = cos φ) (hs : sin θ = sin φ) : θ = φ := by
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  have hp := pi_pos
  have h1 : (k:ℝ) < 1 := by nlinarith [hθ.2,hφ.1]
  have h2 : (-1:ℝ) < k := by nlinarith [hθ.1,hφ.2]
  have h3 : k < 1 := by exact_mod_cast h1
  have h4 : -1 < k := by exact_mod_cast h2
  have h5 : k = 0 := by omega
  rw [h5,Int.cast_zero,mul_zero] at hk
  linarith

/-- The Euclidean point together with a real label of the copy. -/
def seen (x : Coordinates) : E × ℝ := (P.place a x,if P.arc x then 1 else 0)

theorem seen_measurable : Measurable (P.seen a) :=
  (P.place_measurable a).prodMk (Measurable.ite
    (measurableSet_eq_fun P.fold_arc_measurable measurable_const) measurable_const measurable_const)

theorem seen_inj : InjOn (P.seen a) P.openBox := by
  intro x hx y hy h
  have hr := P.radius_pos
  have hp : P.place a x = P.place a y := congrArg Prod.fst h
  have hb : P.arc x = P.arc y := by
    have h2 : (if P.arc x then (1:ℝ) else 0) = if P.arc y then 1 else 0 := congrArg Prod.snd h
    cases h3 : P.arc x <;> cases h4 : P.arc y <;> simp [h3,h4] at h2 ⊢
  have hn : P.R*P.profile (P.clock x) = P.R*P.profile (P.clock y) := by
    rw [← P.place_norm a x,← P.place_norm a y,hp]
  have ht : P.clock x = P.clock y := by
    rw [← P.fold_height_clock x,← P.fold_height_clock y,hb,hn]
  have hq : 0 < P.R*P.profile (P.clock y) := mul_pos hr (exp_pos _)
  have hd : P.direction a x = P.direction a y := by
    rw [place,place,hn] at hp
    exact smul_right_injective E hq.ne' hp
  obtain ⟨h1,h2,h3⟩ := P.direction_inner a x
  obtain ⟨k1,k2,k3⟩ := P.direction_inner a y
  rw [hd] at h1 h2 h3
  have ex : AxisCells.rep P.latLength x.2.1 = x.2.1 := AxisCells.rep_eq (Ioo_subset_Ico_self hx.2.1)
  have ey : AxisCells.rep P.latLength y.2.1 = y.2.1 := AxisCells.rep_eq (Ioo_subset_Ico_self hy.2.1)
  have fx : AxisCells.rep (2*π) x.2.2 = x.2.2 := AxisCells.rep_eq hx.2.2
  have fy : AxisCells.rep (2*π) y.2.2 = y.2.2 := AxisCells.rep_eq hy.2.2
  simp only [ex,fx] at h1 h2 h3
  simp only [ey,fy] at k1 k2 k3
  have angle {s : ℝ} (hs : s ∈ Ioo 0 P.latLength) : s/P.R ∈ Ioo 0 π :=
    ⟨div_pos hs.1 hr,(div_lt_iff₀ hr).mpr hs.2⟩
  have gx := angle hx.2.1
  have gy := angle hy.2.1
  have hs : x.2.1/P.R = y.2.1/P.R :=
    injOn_cos (Ioo_subset_Icc_self gx) (Ioo_subset_Icc_self gy) (h1.symm.trans k1)
  have hsin := sin_pos_of_mem_Ioo gy
  rw [hs] at h2 h3
  have hθ : x.2.2 = y.2.2 := longitude_inj hx.2.2 hy.2.2
    (mul_left_cancel₀ hsin.ne' (h2.symm.trans k2)) (mul_left_cancel₀ hsin.ne' (h3.symm.trans k3))
  have hc : x.1 = y.1 := by
    have cx : P.clock x = x.1 := AxisCells.rep_eq hx.1
    have cy : P.clock y = y.1 := AxisCells.rep_eq hy.1
    rw [← cx,← cy,ht]
  exact Prod.ext hc (Prod.ext ((div_left_inj₀ hr.ne').mp hs) hθ)

end Ordered.Charts.Physical
end
