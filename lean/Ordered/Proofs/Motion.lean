-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Linter.HaveILetI
public import Ordered.Model

/-! Section 25. Rotations about parallel axes and uniform Taylor estimates.
Use a realization for smoothness
and countable difference quotients for the generator on smear coordinates.

Given `hv : ‖v‖ = 1`, use `a := axes hv` and `a.estimates hF R` for the two
signed centers. The common term is `mean P (a.generator 0 F)`. The unbundled
theorem `rotation_estimates` gives the same estimates for the mean increment.
The almost-everywhere estimates on the product are for each fixed motion.
The simultaneous result on the realizing subtype is `Axes.taylor_realization`.
-/

@[expose] public section
noncomputable section

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Ordered.Motion

/-- The oriented plane has first axis `w` and second axis `v`. -/
structure Axes (v : E) where
  w : E
  norm_v : ‖v‖ = 1
  norm_w : ‖w‖ = 1
  orth : ⟪v, w⟫_ℝ = 0

variable {v : E}

/-- Complete the prescribed direction by a unit vector in its orthogonal complement. -/
def axes (hv : ‖v‖ = 1) : Axes v := by
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hv
  letI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hv0
  exact ⟨b 0, hv, b.norm_eq_one 0, Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (b 0).property⟩

namespace Axes

variable (a : Axes v)

/-- Orthogonal projection to the plane. -/
def plane : E →L[ℝ] E :=
  (innerSL ℝ a.w).smulRight a.w + (innerSL ℝ v).smulRight v

/-- The infinitesimal rotation, zero on the orthogonal complement. -/
def spin : E →L[ℝ] E :=
  (innerSL ℝ a.w).smulRight v - (innerSL ℝ v).smulRight a.w

@[simp] theorem spin_w : a.spin a.w = v := by
  simp [spin, innerSL_apply_apply, a.norm_w, a.orth]

/-- Rotation by the real angle θ from w toward v, in operator coordinates. -/
def matrix (θ : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (Real.cos θ - 1) • a.plane + Real.sin θ • a.spin

theorem matrix_apply (θ : ℝ) (x : E) :
    a.matrix θ x = x +
      ((Real.cos θ - 1) * ⟪a.w, x⟫_ℝ - Real.sin θ * ⟪v, x⟫_ℝ) • a.w +
      ((Real.cos θ - 1) * ⟪v, x⟫_ℝ + Real.sin θ * ⟪a.w, x⟫_ℝ) • v := by
  change x + (Real.cos θ - 1) • (⟪a.w, x⟫_ℝ • a.w + ⟪v, x⟫_ℝ • v) +
    Real.sin θ • (⟪a.w, x⟫_ℝ • v - ⟪v, x⟫_ℝ • a.w) = _
  simp only [smul_add, smul_sub, sub_smul, add_smul, mul_smul]
  abel

theorem norm_matrix (θ : ℝ) (x : E) : ‖a.matrix θ x‖ = ‖x‖ := by
  have h : ‖a.matrix θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, a.matrix_apply]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a.w x, real_inner_comm v x, real_inner_comm v a.w, a.orth]
    simp only [real_inner_self_eq_norm_sq, a.norm_w, a.norm_v]
    linear_combination (⟪a.w, x⟫_ℝ ^ 2 + ⟪v, x⟫_ℝ ^ 2) * Real.sin_sq_add_cos_sq θ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The actual orthogonal transformation used in the field action. -/
def rotation (θ : ℝ) : O :=
  let g : E →ₗᵢ[ℝ] E := ⟨(a.matrix θ).toLinearMap, a.norm_matrix θ⟩
  g.toLinearIsometryEquiv rfl

theorem rotation_apply (θ : ℝ) (x : E) : a.rotation θ x = a.matrix θ x := rfl

theorem rotation_w (θ : ℝ) :
    a.rotation θ a.w = Real.cos θ • a.w + Real.sin θ • v := by
  rw [rotation_apply, matrix_apply]
  simp only [real_inner_self_eq_norm_sq, a.norm_w, a.orth]
  module

theorem rotation_v (θ : ℝ) :
    a.rotation θ v = Real.cos θ • v - Real.sin θ • a.w := by
  rw [rotation_apply, matrix_apply]
  simp only [real_inner_self_eq_norm_sq, a.norm_v, real_inner_comm v a.w, a.orth]
  module

theorem rotation_fixed (θ : ℝ) (x : E) (hw : ⟪a.w, x⟫_ℝ = 0) (hv : ⟪v, x⟫_ℝ = 0) :
    a.rotation θ x = x := by
  simp [rotation_apply, matrix_apply, hw, hv]

theorem rotation_add (θ φ : ℝ) (x : E) :
    a.rotation (θ + φ) x = a.rotation θ (a.rotation φ x) := by
  rw [rotation_apply, matrix_apply, rotation_apply a φ, matrix_apply,
    map_add, map_add, map_smul, map_smul, rotation_w, rotation_v, rotation_apply, matrix_apply,
    Real.cos_add, Real.sin_add]
  module

@[simp] theorem matrix_zero : a.matrix 0 = ContinuousLinearMap.id ℝ E := by
  simp [matrix, zero_smul ℝ a.plane, zero_smul ℝ a.spin]

@[simp] theorem rotation_zero : a.rotation 0 = LinearIsometryEquiv.refl ℝ E := by
  ext x
  simp [rotation_apply]

theorem smooth :
    ContDiff ℝ ∞ (fun θ => (a.rotation θ).toContinuousLinearEquiv.toContinuousLinearMap) := by
  change ContDiff ℝ ∞ a.matrix
  unfold matrix
  fun_prop

theorem tangent : HasDerivAt a.matrix a.spin 0 := by
  simpa [zero_smul ℝ a.plane] using!
    ((hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ E)).add
      (((Real.hasDerivAt_cos 0).sub_const 1).smul_const a.plane)).add
      ((Real.hasDerivAt_sin 0).smul_const a.spin)

theorem tangent_w : HasDerivAt (fun θ => a.rotation θ a.w) v 0 := by
  simpa only [spin_w, map_zero, add_zero] using!
    a.tangent.clm_apply (hasDerivAt_const (0 : ℝ) a.w)

/-- Coordinates of the rotation about the axis through c. -/
def path (c : E) (θ : ℝ) : MotionCoord := pose (a.rotation θ) (c - a.rotation θ c)

@[simp] theorem path_zero (c : E) : a.path c 0 = origin := by
  change (a.matrix 0, c - a.matrix 0 c) = origin
  simp [origin]

theorem smooth_path (c : E) : ContDiff ℝ ∞ (a.path c) := by
  change ContDiff ℝ ∞ (fun θ => (a.matrix θ, c - a.matrix θ c))
  have h : ContDiff ℝ ∞ a.matrix := a.smooth
  fun_prop

theorem tangent_path (c : E) : HasDerivAt (a.path c) (a.spin, -(a.spin c)) 0 := by
  simpa only [map_zero, add_zero, zero_sub] using!
    a.tangent.prodMk ((hasDerivAt_const (0 : ℝ) c).sub
      (a.tangent.clm_apply (hasDerivAt_const (0 : ℝ) c)))

/-- Evaluation on the field rotated about the axis through c. -/
def rotated (c : E) (θ : ℝ) (F : Field → ℝ) (X : Field) : ℝ :=
  F (act (a.rotation θ) (c - a.rotation θ c) X)

end Axes

/-! Taylor estimates along a smooth path in the motion coordinates. The interval
and constants are chosen before choosing an extension of the observable. -/

private theorem scalar_taylor {f d dd : ℝ → ℝ} {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt f (d s) s)
    (hdd : ∀ s ∈ Icc 0 t, HasDerivAt d (dd s) s)
    (hb : ∀ s ∈ Icc 0 t, ‖d s‖ ≤ C ∧ ‖dd s‖ ≤ C) :
    |f t - f 0| ≤ C * t ∧ |f t - f 0 - t * d 0| ≤ C * t ^ 2 := by
  have hinc := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := d)
    (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s hs => (hb s ⟨hs.1, hs.2.le⟩).1) t (right_mem_Icc.mpr ht)
  have hvar := norm_image_sub_le_of_norm_deriv_le_segment' (f := d) (f' := dd)
    (fun s hs => (hdd s hs).hasDerivWithinAt)
    (fun s hs => (hb s ⟨hs.1, hs.2.le⟩).2)
  have hrem := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => f s - s * d 0) (f' := fun s => d s - d 0)
    (a := 0) (b := t) (C := C * t)
    (fun s hs => by
      simpa using! ((hd s hs).sub ((hasDerivAt_id' s).mul_const (d 0))).hasDerivWithinAt)
    (fun s hs => (hvar s ⟨hs.1, hs.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (by simpa using hs.2.le) hC)) t (right_mem_Icc.mpr ht)
  refine ⟨by simpa [Real.norm_eq_abs] using hinc, ?_⟩
  rw [sub_right_comm, sq, ← mul_assoc]
  simpa [Real.norm_eq_abs] using hrem

private theorem curve_bounds {p : ℝ → MotionCoord} (hp : ContDiff ℝ ∞ p) (hp0 : p 0 = origin)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ s ∈ Icc 0 ε, p s ∈ Metric.ball origin δ ∧
      ‖deriv p s‖ ≤ D ∧ ‖deriv (deriv p) s‖ ≤ D := by
  have hp' := (contDiff_infty_iff_deriv.mp hp).2
  have hp'' := (contDiff_infty_iff_deriv.mp hp').2
  let q := fun s => ‖deriv p s‖ + ‖deriv (deriv p) s‖
  have hq : Continuous q := hp'.continuous.norm.add hp''.continuous.norm
  have hloc : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ Metric.ball origin δ ∧ q s < q 0 + 1 :=
    (hp.continuous.continuousAt.eventually
      (Metric.isOpen_ball.eventually_mem (by rw [hp0]; exact Metric.mem_ball_self hδ))).and
    (hq.continuousAt.eventually (gt_mem_nhds (lt_add_one (q 0))))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hloc
  refine ⟨η / 2, q 0 + 1, by positivity, by unfold q; positivity, ?_⟩
  intro s hs
  have hmem : s ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (half_lt_self hη)
  have h := hball hmem
  exact ⟨h.1, (le_add_of_nonneg_right (norm_nonneg _)).trans h.2.le,
    (le_add_of_nonneg_left (norm_nonneg _)).trans h.2.le⟩

variable {P : State} {r δ M : ℝ} {F : Field → ℝ} {X : Field}

/-- An extension supplied separately at each field. No measurability of the
choice of extensions is required. -/
private structure Chart (F : Field → ℝ) (X : Field) (δ M : ℝ) where
  f : MotionCoord → ℝ
  smooth : ContDiffOn ℝ ∞ f (Metric.ball origin δ)
  agree : ∀ g h, pose g h ∈ Metric.ball origin δ → f (pose g h) = F (act g h X)
  bound : ∀ y ∈ Metric.ball origin δ, ‖fderiv ℝ f y‖ ≤ M ∧
    ∀ u v : MotionCoord, ‖fderiv ℝ (fderiv ℝ f) y u v‖ ≤ M * ‖u‖ * ‖v‖

private theorem charts (hF : SmoothAtIdentity P F) :
    ∃ (S : Set Field) (ν : ProbabilityMeasure S), ν.map Subtype.val = P ∧
      ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ᵐ X ∂ν.toMeasure, Nonempty (Chart F X.val δ M) := by
  obtain ⟨S, ν, hP, δ, M, hδ, hM, h⟩ := hF
  refine ⟨S, ν, hP, δ, M, hδ, hM, ?_⟩
  filter_upwards [h] with X hX
  obtain ⟨f, hf, hagree, hb⟩ := hX
  exact ⟨⟨f, hf, hagree, hb⟩⟩

/-- Only transfer measurable assertions to the raw product. The simultaneous
extension over the whole motion chart stays on the realizing subtype. -/
private theorem ae_of_realization {S : Set Field} {ν : ProbabilityMeasure S}
    (hP : ν.map Subtype.val = P) {p : Field → Prop}
    (hp : MeasurableSet {X | p X}) (h : ∀ᵐ X ∂ν.toMeasure, p X.val) :
    ∀ᵐ X ∂P.toMeasure, p X := by
  rw [← hP, ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff measurable_subtypeVal.aemeasurable hp).2 h

private theorem curve_hasDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ → V} (hp : Differentiable ℝ p) (s : ℝ) : HasDerivAt p (deriv p s) s :=
  (hp s).hasDerivAt

private theorem Chart.taylor (e : Chart F X δ M) (hM : 0 ≤ M)
    {p : ℝ → MotionCoord} (hp : ContDiff ℝ ∞ p) {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc 0 t, p s ∈ Metric.ball origin δ ∧
      ‖deriv p s‖ ≤ D ∧ ‖deriv (deriv p) s‖ ≤ D) :
    |e.f (p t) - e.f (p 0)| ≤ (M * D * D + M * D) * t ∧
    |e.f (p t) - e.f (p 0) - t * fderiv ℝ e.f (p 0) (deriv p 0)| ≤
      (M * D * D + M * D) * t ^ 2 := by
  have hp' := (contDiff_infty_iff_deriv.mp hp).2
  have hp₁ := hp.differentiable (by simp)
  have hp₂ := hp'.differentiable (by simp)
  have hf : ∀ s ∈ Icc 0 t, ContDiffAt ℝ ∞ e.f (p s) :=
    fun s hs => e.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (hb s hs).1)
  refine scalar_taylor (f := fun s => e.f (p s))
    (d := fun s => fderiv ℝ e.f (p s) (deriv p s))
    (dd := fun s => fderiv ℝ (fderiv ℝ e.f) (p s) (deriv p s) (deriv p s) +
      fderiv ℝ e.f (p s) (deriv (deriv p) s)) (by positivity) ht ?_ ?_ ?_
  · intro s hs
    exact ((hf s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (curve_hasDerivAt hp₁ s)
  · intro s hs
    have hf' : ContDiffAt ℝ ∞ (fderiv ℝ e.f) (p s) :=
      (hf s hs).fderiv_right (by simp)
    exact ((hf'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (curve_hasDerivAt hp₁ s)).clm_apply (curve_hasDerivAt hp₂ s)
  · intro s hs
    obtain ⟨hmem, hd, hdd⟩ := hb s hs
    obtain ⟨h1, h2⟩ := e.bound _ hmem
    constructor
    · exact ((fderiv ℝ e.f (p s)).le_of_opNorm_le h1 _).trans
        ((mul_le_mul_of_nonneg_left hd hM).trans (le_add_of_nonneg_left (by positivity)))
    · refine (norm_add_le _ _).trans (add_le_add ((h2 _ _).trans ?_) ?_)
      · gcongr
      · exact ((fderiv ℝ e.f (p s)).le_of_opNorm_le h1 _).trans
          (mul_le_mul_of_nonneg_left hdd hM)

/-! Derivatives on fields. Translation in the model uses the positive physical
shift. The two signs of the center will therefore have opposite translation terms. -/

theorem act_refl_eq_shift (h : E) : act (LinearIsometryEquiv.refl ℝ E) h = shift h := by
  funext X f
  change X (pull _ _ _) = X (translateTest (-coord h) f)
  apply congrArg X
  apply TestFunction.ext
  intro x
  change f (coord (coord.symm x + h)) = f (x + - -coord h)
  rw [map_add, ContinuousLinearEquiv.apply_symm_apply, neg_neg]

@[simp] theorem shift_zero (X : Field) : shift 0 X = X := by
  funext f
  change X (translateTest (-coord 0) f) = X f
  apply congrArg X
  apply TestFunction.ext
  intro x
  change f (x + - -coord 0) = f x
  simp

@[simp] theorem Axes.rotated_zero (a : Axes v) (c : E) : a.rotated c 0 F = F := by
  funext X
  simp [Axes.rotated, act_refl_eq_shift]

/-- A measurable representative of the generator on the raw product. Only
the countably many angles 1/(n+1) are needed to define its value. -/
def Axes.generator (a : Axes v) (c : E) (F : Field → ℝ) (X : Field) : ℝ :=
  limUnder atTop (fun n : ℕ => (n + 1 : ℝ) *
    (a.rotated c (n + 1 : ℝ)⁻¹ F X - F X))

theorem Axes.generator_eq (a : Axes v) (c : E) {d : ℝ}
    (h : HasDerivAt (fun θ => a.rotated c θ F X) d 0) :
    a.generator c F X = d := by
  have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact show 0 < (n + 1 : ℝ)⁻¹ by positivity
  unfold generator
  apply Tendsto.limUnder_eq
  simpa only [Function.comp_def, zero_add, inv_inv, rotated_zero, smul_eq_mul] using
    h.tendsto_slope_zero_right.comp ht

theorem Axes.measurable_rotated (a : Axes v) (c : E) (θ : ℝ) (hF : Measurable F) :
    Measurable (a.rotated c θ F) :=
  hF.comp (measurable_act _ _)

theorem Axes.measurable_generator (a : Axes v) (c : E) (hF : Measurable F) :
    Measurable (a.generator c F) := by
  let q := fun (n : ℕ) (X : Field) => (n + 1 : ℝ) *
    (a.rotated c (n + 1 : ℝ)⁻¹ F X - F X)
  have hq : ∀ n, StronglyMeasurable (q n) := fun n =>
    (measurable_const.mul ((a.measurable_rotated c _ hF).sub hF)).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := atTop) hq).measurable

private theorem Chart.derivative (e : Chart F X δ M) (hδ : 0 < δ)
    {p : ℝ → MotionCoord} {u : MotionCoord} {H : ℝ → ℝ}
    (hp0 : p 0 = origin) (hp : HasDerivAt p u 0)
    (heq : ∀ s, p s ∈ Metric.ball origin δ → H s = e.f (p s)) :
    HasDerivAt H (fderiv ℝ e.f origin u) 0 := by
  have hmem : Metric.ball origin δ ∈ 𝓝 (p 0) := by
    rw [hp0]
    exact Metric.ball_mem_nhds _ hδ
  have hf := (e.smooth.contDiffAt hmem).differentiableAt (by simp)
  have hder := hf.hasFDerivAt.comp_hasDerivAt 0 hp
  rw [hp0] at hder
  apply hder.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually hmem] with s hs using heq s hs

private theorem Chart.rotation_derivative (e : Chart F X δ M) (hδ : 0 < δ)
    (a : Axes v) (c : E) :
    HasDerivAt (fun θ => a.rotated c θ F X) (fderiv ℝ e.f origin (a.spin, -(a.spin c))) 0 :=
  e.derivative hδ (a.path_zero c) (a.tangent_path c) fun _ h => (e.agree _ _ h).symm

private theorem Chart.shift_derivative (e : Chart F X δ M) (hδ : 0 < δ) (v : E) :
    HasDerivAt (fun t : ℝ => F (shift (t • v) X)) (fderiv ℝ e.f origin (0, v)) 0 := by
  let p := fun t : ℝ => pose (LinearIsometryEquiv.refl ℝ E) (t • v)
  have hp0 : p 0 = origin := by simp [p, pose, origin]
  have hp : HasDerivAt p (0, v) 0 := by
    simpa using! (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ E)).prodMk
      ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  apply e.derivative hδ hp0 hp
  intro s hs
  rw [← act_refl_eq_shift]
  exact (e.agree _ _ hs).symm

theorem measurable_of_smoothLocal (hF : SmoothLocal P r F) : Measurable F := by
  obtain ⟨u, _, hu⟩ := hF.1
  exact hu.mono (regionSigma_le _) le_rfl

theorem integrable_of_smoothLocal (hF : SmoothLocal P r F) : Integrable F P.toMeasure := by
  obtain ⟨M, hM⟩ := hF.2.1
  refine Integrable.of_bound (measurable_of_smoothLocal hF).aestronglyMeasurable M ?_
  exact Eventually.of_forall fun X => by simpa using hM X

theorem Axes.integrable_rotated (a : Axes v) (c : E) (θ : ℝ) (hF : SmoothLocal P r F) :
    Integrable (a.rotated c θ F) P.toMeasure := by
  obtain ⟨M, hM⟩ := hF.2.1
  have h := a.measurable_rotated c θ (measurable_of_smoothLocal hF)
  refine Integrable.of_bound h.aestronglyMeasurable M ?_
  exact Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hM _

theorem integrable_dTest (hF : SmoothLocal P r F) (v : E) :
    Integrable (dTest F v) P.toMeasure := by
  obtain ⟨S, ν, hP, δ, M, hδ, _, he⟩ := charts hF.2.2
  have hm := measurable_dTest (measurable_of_smoothLocal hF) v
  refine Integrable.of_bound hm.aestronglyMeasurable (M * ‖((0, v) : MotionCoord)‖) ?_
  refine ae_of_realization hP (measurableSet_le hm.norm measurable_const) ?_
  filter_upwards [he] with X hX
  obtain ⟨e⟩ := hX
  rw [dTest_eq (e.shift_derivative hδ v)]
  exact (fderiv ℝ e.f origin).le_of_opNorm_le (e.bound _ (Metric.mem_ball_self hδ)).1 _

theorem Axes.integrable_generator (a : Axes v) (c : E) (hF : SmoothLocal P r F) :
    Integrable (a.generator c F) P.toMeasure := by
  obtain ⟨S, ν, hP, δ, M, hδ, _, he⟩ := charts hF.2.2
  have hm := a.measurable_generator c (measurable_of_smoothLocal hF)
  refine Integrable.of_bound hm.aestronglyMeasurable (M * ‖(a.spin, -(a.spin c))‖) ?_
  refine ae_of_realization hP (measurableSet_le hm.norm measurable_const) ?_
  filter_upwards [he] with X hX
  obtain ⟨e⟩ := hX
  rw [a.generator_eq c (e.rotation_derivative hδ a c)]
  exact (fderiv ℝ e.f origin).le_of_opNorm_le (e.bound _ (Metric.mem_ball_self hδ)).1 _

namespace Axes

variable (a : Axes v)

/-- Simultaneous differentiability is asserted only on a realization. -/
theorem hasDerivAt_ae (hF : SmoothAtIdentity P F) :
    ∃ (S : Set Field) (ν : ProbabilityMeasure S), ν.map Subtype.val = P ∧
      ∀ᵐ X ∂ν.toMeasure,
        (∀ c : E, HasDerivAt (fun θ => a.rotated c θ F X.val) (a.generator c F X.val) 0) ∧
        (∀ u : E, HasDerivAt (fun t : ℝ => F (shift (t • u) X.val)) (dTest F u X.val) 0) := by
  obtain ⟨S, ν, hP, δ, M, hδ, _, he⟩ := charts hF
  refine ⟨S, ν, hP, ?_⟩
  filter_upwards [he] with X hX
  obtain ⟨e⟩ := hX
  constructor
  · intro c
    have h := e.rotation_derivative hδ a c
    rw [a.generator_eq c h]
    exact h
  · intro u
    have h := e.shift_derivative hδ u
    rw [dTest_eq h]
    exact h

/-- For each fixed signed distance the identity between measurable generators
pushes forward to the law on all smear coordinates. -/
theorem generator_smul_ae (hF : SmoothLocal P r F) (s : ℝ) :
    ∀ᵐ X ∂P.toMeasure, a.generator (s • a.w) F X = a.generator 0 F X - s * dTest F v X := by
  obtain ⟨S, ν, hP, δ, M, hδ, _, he⟩ := charts hF.2.2
  have hm := measurable_of_smoothLocal hF
  refine ae_of_realization hP (measurableSet_eq_fun (a.measurable_generator _ hm)
    ((a.measurable_generator 0 hm).sub (measurable_const.mul (measurable_dTest hm v)))) ?_
  filter_upwards [he] with X hX
  obtain ⟨e⟩ := hX
  have hcoord : ((a.spin, -(a.spin (s • a.w))) : MotionCoord) =
      (a.spin, -(a.spin 0)) - s • ((0, v) : MotionCoord) := by
    apply Prod.ext <;> simp [smul_zero s (A := E →L[ℝ] E)]
  rw [a.generator_eq _ (e.rotation_derivative hδ a _), a.generator_eq 0
    (e.rotation_derivative hδ a 0), dTest_eq (e.shift_derivative hδ v), hcoord,
    map_sub, map_smul, smul_eq_mul]

theorem mean_generator_smul (hF : SmoothLocal P r F) (s : ℝ) :
    mean P (a.generator (s • a.w) F) =
      mean P (a.generator 0 F) - s * mean P (dTest F v) := by
  unfold mean
  rw [integral_congr_ae (show a.generator (s • a.w) F =ᵐ[P.toMeasure]
    fun X => a.generator 0 F X - s * dTest F v X from a.generator_smul_ae hF s)]
  rw [integral_sub (a.integrable_generator 0 hF) ((integrable_dTest hF v).const_mul s),
    integral_const_mul]

/-- Generator subtraction at the two centers. -/
theorem mean_generator_sub (hF : SmoothLocal P r F) (R : ℝ) :
    mean P (a.generator (R • a.w) F) - mean P (a.generator ((-R) • a.w) F) =
      -2 * R * mean P (dTest F v) := by
  rw [a.mean_generator_smul hF, a.mean_generator_smul hF]
  ring

/-- A single interval works on a conull set of the realization. -/
theorem taylor_realization (hF : SmoothAtIdentity P F) (c : E) :
    ∃ (S : Set Field) (ν : ProbabilityMeasure S), ν.map Subtype.val = P ∧
      ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ᵐ X ∂ν.toMeasure, ∀ θ ∈ Icc 0 ε,
        |a.rotated c θ F X.val - F X.val| ≤ C * θ ∧
        |a.rotated c θ F X.val - F X.val - θ * a.generator c F X.val| ≤ C * θ ^ 2 := by
  obtain ⟨S, ν, hP, δ, M, hδ, hM, he⟩ := charts hF
  obtain ⟨ε, D, hε, hD, hb⟩ := curve_bounds (a.smooth_path c) (a.path_zero c) hδ
  refine ⟨S, ν, hP, M * D * D + M * D, ε, by positivity, hε, ?_⟩
  filter_upwards [he] with X hX
  obtain ⟨e⟩ := hX
  have heq : ∀ s ∈ Icc 0 ε, e.f (a.path c s) = a.rotated c s F X.val :=
    fun s hs => e.agree _ _ (hb s hs).1
  intro θ hθ
  have h := e.taylor hM (a.smooth_path c) hD hθ.1
    (fun s hs => hb s ⟨hs.1, hs.2.trans hθ.2⟩)
  rw [heq θ hθ, heq 0 (left_mem_Icc.mpr hε.le), rotated_zero,
    (a.tangent_path c).deriv, a.path_zero] at h
  rw [a.generator_eq c (e.rotation_derivative hδ a c)]
  exact h

/-- On the ambient product each fixed angle has the same bounds, with a
possibly angle-dependent null set. -/
theorem taylor_ae (hF : SmoothLocal P r F) (c : E) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ θ ∈ Icc 0 ε, ∀ᵐ X ∂P.toMeasure,
      |a.rotated c θ F X - F X| ≤ C * θ ∧
      |a.rotated c θ F X - F X - θ * a.generator c F X| ≤ C * θ ^ 2 := by
  obtain ⟨S, ν, hP, C, ε, hC, hε, hb⟩ := a.taylor_realization hF.2.2 c
  refine ⟨C, ε, hC, hε, ?_⟩
  intro θ hθ
  have hm := measurable_of_smoothLocal hF
  have hinc := (a.measurable_rotated c θ hm).sub hm
  have hrem := hinc.sub ((a.measurable_generator c hm).const_mul θ)
  refine ae_of_realization hP ?_ (hb.mono fun _ h => h θ hθ)
  exact (measurableSet_le hinc.abs measurable_const).inter
    (measurableSet_le hrem.abs measurable_const)

theorem mean_increment (hF : SmoothLocal P r F) (c : E) (θ : ℝ) :
    mean P (fun X => a.rotated c θ F X - F X) =
      mean P (a.rotated c θ F) - mean P F :=
  integral_sub (a.integrable_rotated c θ hF) (integrable_of_smoothLocal hF)

theorem mean_taylor (hF : SmoothLocal P r F) (c : E) (θ C : ℝ)
    (hb : ∀ᵐ X ∂P.toMeasure,
      |a.rotated c θ F X - F X - θ * a.generator c F X| ≤ C * θ ^ 2) :
    |mean P (a.rotated c θ F) - mean P F - θ * mean P (a.generator c F)| ≤ C * θ ^ 2 := by
  let f := fun X => a.rotated c θ F X - F X - θ * a.generator c F X
  have h : ‖∫ X, f X ∂P.toMeasure‖ ≤ C * θ ^ 2 * P.toMeasure.real univ := by
    apply norm_integral_le_of_norm_le_const
    simpa only [f, Real.norm_eq_abs] using hb
  have hi : Integrable (fun X => a.rotated c θ F X - F X) P.toMeasure :=
    (a.integrable_rotated c θ hF).sub (integrable_of_smoothLocal hF)
  have hj := (a.integrable_generator c hF).const_mul θ
  unfold f at h
  rw [integral_sub hi hj, integral_const_mul, Real.norm_eq_abs, integral_sub
    (a.integrable_rotated c θ hF) (integrable_of_smoothLocal hF)] at h
  simpa [mean] using h

/-- Section 25, at both signed centers. The origin term, error constant and
angle interval are common to both signs. No invariance property of P enters. -/
theorem estimates (hF : SmoothLocal P r F) (R : ℝ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ s : ℝ, s = R ∨ s = -R → ∀ θ ∈ Icc 0 ε,
      (∀ᵐ X ∂P.toMeasure, |a.rotated (s • a.w) θ F X - F X| ≤ C * θ) ∧
      |mean P (a.rotated (s • a.w) θ F) - mean P F -
        θ * (mean P (a.generator 0 F) - s * mean P (dTest F v))| ≤ C * θ ^ 2 := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, h₁⟩ := a.taylor_ae hF (R • a.w)
  obtain ⟨C₂, ε₂, _, hε₂, h₂⟩ := a.taylor_ae hF ((-R) • a.w)
  let C := max C₁ C₂ + 1
  have h₁C : C₁ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h₂C : C₂ ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, min ε₁ ε₂, (hC₁.trans (le_max_left _ _)).trans_lt (lt_add_one _),
    lt_min hε₁ hε₂, ?_⟩
  intro s hs θ hθ
  have hb : ∀ᵐ X ∂P.toMeasure,
      |a.rotated (s • a.w) θ F X - F X| ≤ C * θ ∧
      |a.rotated (s • a.w) θ F X - F X - θ * a.generator (s • a.w) F X| ≤ C * θ ^ 2 := by
    filter_upwards [h₁ θ ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩,
      h₂ θ ⟨hθ.1, hθ.2.trans (min_le_right _ _)⟩] with X hX₁ hX₂
    rcases hs with rfl | rfl
    · exact ⟨hX₁.1.trans (mul_le_mul_of_nonneg_right h₁C hθ.1),
        hX₁.2.trans (mul_le_mul_of_nonneg_right h₁C (sq_nonneg _))⟩
    · exact ⟨hX₂.1.trans (mul_le_mul_of_nonneg_right h₂C hθ.1),
        hX₂.2.trans (mul_le_mul_of_nonneg_right h₂C (sq_nonneg _))⟩
  refine ⟨hb.mono fun _ h => h.1, ?_⟩
  rw [← a.mean_generator_smul hF s]
  exact a.mean_taylor hF _ θ C (hb.mono fun _ h => h.2)

end Axes

/-- Unbundled form for the two-center argument. The rotation depends only on
the unit direction. The common coefficient L is independent of the radius. -/
theorem rotation_estimates (hv : ‖v‖ = 1) :
    ∃ (w : E) (g : ℝ → O), ‖w‖ = 1 ∧ ⟪v, w⟫_ℝ = 0 ∧
      ContDiff ℝ ∞ (fun θ => (g θ).toContinuousLinearEquiv.toContinuousLinearMap) ∧
      g 0 = LinearIsometryEquiv.refl ℝ E ∧ HasDerivAt (fun θ => g θ w) v 0 ∧
      ∀ (P : State) (r : ℝ) (F : Field → ℝ), SmoothLocal P r F → ∃ L : ℝ, ∀ R : ℝ,
        ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ s : ℝ, s = R ∨ s = -R → ∀ θ ∈ Icc 0 ε,
          let c := s • w
          let U := fun X => F (act (g θ) (c - g θ c) X)
          (∀ᵐ X ∂P.toMeasure, |U X - F X| ≤ C * θ) ∧
          |mean P (fun X => U X - F X) - θ * (L - s * mean P (dTest F v))| ≤ C * θ ^ 2 := by
  let a := axes hv
  refine ⟨a.w, a.rotation, a.norm_w, a.orth, a.smooth, a.rotation_zero, a.tangent_w, ?_⟩
  intro P r F hF
  refine ⟨mean P (a.generator 0 F), ?_⟩
  intro R
  obtain ⟨C, ε, hC, hε, hb⟩ := a.estimates hF R
  refine ⟨C, ε, hC, hε, ?_⟩
  intro s hs θ hθ
  have h := hb s hs θ hθ
  rw [← a.mean_increment hF] at h
  exact h

end Ordered.Motion
end
