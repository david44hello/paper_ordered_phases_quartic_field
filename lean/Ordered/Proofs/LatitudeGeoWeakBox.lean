-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoWeakEquation

/-! The direction map of the coordinate box in an orthonormal frame, its injectivity off the poles, zonal tests as angular functions, and integrals in the time variable. -/
@[expose] public section
noncomputable section
open Polynomial Real Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal RealInnerProductSpace
namespace Ordered.Charts.Zonal
open Latitude RingHeat AxisCells

variable {v : V} (a : Motion.Axes v)

def pole : V := (Profile.Annular.Data.pole_exists a).choose

theorem pole_spec : ‖pole a‖ = 1 ∧ ⟪v,pole a⟫ = 0 ∧ ⟪a.w,pole a⟫ = 0 :=
  (Profile.Annular.Data.pole_exists a).choose_spec

theorem frame_orthonormal : Orthonormal ℝ ![pole a,a.w,v] := by
  obtain ⟨h1,h2,h3⟩ := pole_spec a
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact h1
    · exact a.norm_w
    · exact a.norm_v
  · have h4 := a.orth
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · change ⟪pole a,a.w⟫ = 0; rw [real_inner_comm]; exact h3
    · change ⟪pole a,v⟫ = 0; rw [real_inner_comm]; exact h2
    · exact h3
    · change ⟪a.w,v⟫ = 0; rw [real_inner_comm]; exact h4
    · exact h2
    · exact h4

def frame : OrthonormalBasis (Fin 3) ℝ V :=
  OrthonormalBasis.mk (frame_orthonormal a)
    ((frame_orthonormal a).linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge

theorem frame_square {e : V} (he : ‖e‖ = 1) : ⟪e,pole a⟫^2 + ⟪e,a.w⟫^2 + ⟪e,v⟫^2 = 1 := by
  have h := (frame a).sum_sq_inner_left e
  rw [he, one_pow, Fin.sum_univ_three] at h
  simpa [frame] using h

variable (P : Physical)

theorem direction_eq (x : Coordinates) : P.direction a x =
    cos ((base P x).2.1/P.R) • pole a + sin ((base P x).2.1/P.R) •
      (cos (base P x).2.2 • a.w + sin (base P x).2.2 • v) := by
  obtain ⟨h1,h2,h3⟩ := pole_spec a
  have hr (θ : ℝ) : a.rotation θ (pole a) = pole a := by
    rw [Motion.Axes.rotation_apply, Motion.Axes.matrix_apply, h2, h3]
    simp
  change a.rotation (base P x).2.2 (cos ((base P x).2.1/P.R) • pole a +
    sin ((base P x).2.1/P.R) • a.w) = _
  rw [map_add, map_smul, map_smul, hr, Motion.Axes.rotation_w]

theorem direction_height (e : V) (x : Coordinates) : ⟪e,P.direction a x⟫ =
    arcHeight ⟪e,pole a⟫ ⟪e,a.w⟫ ⟪e,v⟫ ((base P x).2.1/P.R) (base P x).2.2 := by
  rw [direction_eq]
  simp only [inner_add_right, real_inner_smul_right, arcHeight]
  ring

theorem direction_measurable : Measurable (P.direction a) := by
  have h := base_meas P
  rw [funext (direction_eq a P)]
  have h1 : Measurable fun x => (base P x).2.1/P.R := h.snd.fst.div_const _
  have h2 : Measurable fun x => (base P x).2.2 := h.snd.snd
  exact ((measurable_cos.comp h1).smul_const _).add ((measurable_sin.comp h1).smul
    (((measurable_cos.comp h2).smul_const _).add ((measurable_sin.comp h2).smul_const _)))

/-- The direction as a function of meridian distance and longitude. -/
def sphereMap (y : ℝ × ℝ) : V := P.direction a (0,y)

def openBox : Set (ℝ × ℝ) := Ioo 0 P.latLength ×ˢ Ico 0 (2*π)

theorem sphere_injective : InjOn (sphereMap a P) (openBox P) := by
  rintro ⟨s,θ⟩ ⟨h1,h2⟩ ⟨s',θ'⟩ ⟨h1',h2'⟩ he
  have hR := P.radius_pos
  have b1 : base P (0,s,θ) = (rep P.period 0,s,θ) := by
    unfold base; rw [rep_eq (Ioo_subset_Ico_self h1), rep_eq h2]
  have b2 : base P (0,s',θ') = (rep P.period 0,s',θ') := by
    unfold base; rw [rep_eq (Ioo_subset_Ico_self h1'), rep_eq h2']
  have key (e : V) : arcHeight ⟪e,pole a⟫ ⟪e,a.w⟫ ⟪e,v⟫ (s/P.R) θ =
      arcHeight ⟪e,pole a⟫ ⟪e,a.w⟫ ⟪e,v⟫ (s'/P.R) θ' := by
    have h3 := congrArg (fun z => ⟪e,z⟫) he
    simp only [sphereMap] at h3
    rw [direction_height, direction_height, b1, b2] at h3
    exact h3
  obtain ⟨p1,p2,p3⟩ := pole_spec a
  have p2' : ⟪pole a,v⟫ = 0 := by rw [real_inner_comm]; exact p2
  have p3' : ⟪pole a,a.w⟫ = 0 := by rw [real_inner_comm]; exact p3
  have p4 := a.orth
  have p4' : ⟪a.w,v⟫ = 0 := by rw [real_inner_comm]; exact p4
  have k1 := key (pole a)
  have k2 := key a.w
  have k3 := key v
  simp only [arcHeight, real_inner_self_eq_norm_sq, p1, p2, p3, p2', p3', p4, p4', a.norm_w,
    a.norm_v, one_pow, one_mul, zero_mul, add_zero, zero_add, mul_zero] at k1 k2 k3
  have range {r : ℝ} (hr : r ∈ Ioo 0 P.latLength) : r/P.R ∈ Ioo 0 π :=
    ⟨div_pos hr.1 hR, (div_lt_iff₀ hR).mpr hr.2⟩
  have e1 : s/P.R = s'/P.R := injOn_cos (Ioo_subset_Icc_self (range h1))
    (Ioo_subset_Icc_self (range h1')) k1
  have hs := (sin_pos_of_mem_Ioo (range h1)).ne'
  rw [← e1] at k2 k3
  have c1 := mul_left_cancel₀ hs k2
  have c2 := mul_left_cancel₀ hs k3
  have e2 : cos (θ - θ') = 1 := by
    rw [cos_sub, c1, c2]
    have := sin_sq_add_cos_sq θ'
    nlinarith
  have e3 := (cos_eq_one_iff_of_lt_of_lt (by linarith [h2.1, h2'.2]) (by linarith [h2.2, h2'.1])).mp e2
  have e4 : s = s' := by field_simp at e1; exact e1
  rw [e4, sub_eq_zero.mp e3]

theorem sphere_conull : ∀ᵐ y ∂P.latMeasure.prod Physical.lonMeasure, y ∈ openBox P := by
  have h1 : ∀ᵐ s ∂P.latMeasure, s ∈ Ioo 0 P.latLength := by
    filter_upwards [weighted_generic P.latLength P.meridianDensity 1 one_pos,
      ae_restrict_mem measurableSet_Ico] with s hs hm
    have h2 := hs 0
    rw [rep_eq hm, div_one, Nat.cast_zero] at h2
    exact ⟨lt_of_le_of_ne hm.1 (Ne.symm h2), hm.2⟩
  have h2 : ∀ᵐ θ ∂Physical.lonMeasure, θ ∈ Ico 0 (2*π) := ae_restrict_mem measurableSet_Ico
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h2] with y a1 a2
  exact ⟨a1,a2⟩

theorem zonal_on (e : V) (p : ℝ[X]) : ContDiffOn ℝ ∞ (zonal e p) {0}ᶜ := fun x hx => by
  have h : x ≠ 0 := by simpa using hx
  exact (zonal_smooth e p h (n := ∞)).contDiffWithinAt

/-- A zonal eigenfunction as an angular part. -/
def angular {e : V} (he : ‖e‖ = 1) {p : ℝ[X]} {k : ℕ} (hp : Eigen p k) : Physical.Angular where
  H := zonal e p
  κ := rate k
  nonneg := rate_nonneg k
  smooth := zonal_on e p
  scale := fun r hr x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact zonal_scale e p (Nat.cast_pos.mpr hr) x
  eigen := fun x hx => by
    rw [zonal_laplacian he p hx, hp, eval_smul, smul_eq_mul]
    rfl

theorem zonal_direction (e : V) (p : ℝ[X]) (x : Coordinates) :
    zonal e p (P.direction a x) = p.eval ⟪e,P.direction a x⟫ := by
  rw [zonal, height, P.direction_unit, div_one]

theorem angular_test {e : V} (he : ‖e‖ = 1) {p : ℝ[X]} {k : ℕ} (hp : Eigen p k) (χ : ℝ → ℝ)
    (x : Coordinates) : P.test a χ (angular he hp) x =
      sample P χ ⟪e,pole a⟫ ⟪e,a.w⟫ ⟪e,v⟫ p (base P x) := by
  change χ (P.clock x) * zonal e p (P.direction a x) = _
  rw [zonal_direction, direction_height]
  rfl

theorem angular_tested (F : Factor P) {e : V} (he : ‖e‖ = 1) {p : ℝ[X]} {k : ℕ}
    (hp : Eigen p k) (χ : ℝ → ℝ) (x : Coordinates) : P.tested a F χ (angular he hp) x =
      model P F χ (rate k) ⟪e,pole a⟫ ⟪e,a.w⟫ ⟪e,v⟫ p (base P x) := by
  change zonal e p (P.direction a x) * clockPart P F χ (rate k) (P.clock x) = _
  rw [zonal_direction, direction_height, mul_comm]
  rfl

variable {P} (F : Factor P)

theorem clock_density : P.clockMeasure F =
    (volume.restrict (Ico 0 P.period)).withDensity fun t => ENNReal.ofReal (F.volumeFactor t) :=
  restrict_withDensity measurableSet_Ico _

theorem clock_integral (g : ℝ → ℝ) : ∫ t, g t ∂P.clockMeasure F =
    ∫ t in Ico 0 P.period, F.f t^3 * g t := by
  rw [clock_density, integral_withDensity_eq_integral_toReal_smul
    F.volume_continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change (ENNReal.ofReal (F.f t^3)).toReal * g t = _
  rw [ENNReal.toReal_ofReal (pow_pos (F.positive t) 3).le]

theorem clock_lower (hf : ∀ t, 1 ≤ F.f t) :
    volume.restrict (Ico 0 P.period) ≤ P.clockMeasure F := by
  rw [clock_density]
  conv_lhs => rw [← withDensity_one (μ := volume.restrict (Ico 0 P.period))]
  refine withDensity_mono (ae_of_all _ fun t => ?_)
  rw [Pi.one_apply, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (hf t))

theorem clock_absolute : P.clockMeasure F ≪ volume.restrict (Ico 0 P.period) := by
  rw [clock_density]
  exact withDensity_absolutelyContinuous _ _

end Ordered.Charts.Zonal
end
