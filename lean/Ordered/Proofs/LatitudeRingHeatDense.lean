-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatProducts
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Topology.Algebra.Star.Real
public import Mathlib.Topology.Order.Separable

/-! Products of a periodic time function and a polynomial on the sphere determine a square integrable function. The proof separates finite measures by five bounded coordinates. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal BoundedContinuousFunction
namespace Ordered.Charts.RingHeat
open AxisCells

variable (P : Physical)

abbrev Cube := Fin 5 → Icc (-1:ℝ) 1

def toCube (y : Coordinates) : Cube := fun i => ⟨coord P i y, by
  have h (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : a*b ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  fin_cases i
  · exact cos_mem_Icc _
  · exact sin_mem_Icc _
  · exact h _ _ (abs_sin_le_one _) (abs_cos_le_one _)
  · exact h _ _ (abs_sin_le_one _) (abs_sin_le_one _)
  · exact cos_mem_Icc _⟩

theorem coord_cont (i : Fin 5) : Continuous (coord P i) := by
  fin_cases i
  · change Continuous fun y : Coordinates => cos (2*π/P.period * y.1); fun_prop
  · change Continuous fun y : Coordinates => sin (2*π/P.period * y.1); fun_prop
  · change Continuous fun y : Coordinates => sin (y.2.1/P.R) * cos y.2.2; fun_prop
  · change Continuous fun y : Coordinates => sin (y.2.1/P.R) * sin y.2.2; fun_prop
  · change Continuous fun y : Coordinates => cos (y.2.1/P.R); fun_prop

theorem toCube_cont : Continuous (toCube P) :=
  continuous_pi fun i => (coord_cont P i).subtype_mk _

def axis (i : Fin 5) : Cube →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z => (z i : ℝ), by fun_prop⟩

def polynomials : StarSubalgebra ℝ (Cube →ᵇ ℝ) where
  toSubalgebra := Algebra.adjoin ℝ (range axis)
  star_mem' := fun {f} hf => by
    have : star f = f := by ext x; simp
    rw [this]; exact hf

theorem polynomials_separate :
    (polynomials.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  refine ⟨_, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ (axis i),
    ⟨axis i, Algebra.subset_adjoin ⟨i,rfl⟩, rfl⟩, rfl⟩, ?_⟩
  exact fun h => hi (Subtype.ext h)

theorem polynomials_tests {h : Cube →ᵇ ℝ} (hh : h ∈ polynomials) :
    (fun y => h (toCube P y)) ∈ Submodule.span ℝ (Tests P) := by
  have key : ∀ F ∈ Submodule.span ℝ (Tests P),
      (fun y => h (toCube P y)) * F ∈ Submodule.span ℝ (Tests P) := by
    refine Algebra.adjoin_induction (p := fun h _ => ∀ F ∈ Submodule.span ℝ (Tests P),
      (fun y => h (toCube P y)) * F ∈ Submodule.span ℝ (Tests P)) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨i,rfl⟩ F hF
      exact coord_mem P i hF
    · intro r F hF
      exact Submodule.smul_mem _ r hF
    · intro a b _ _ ha hb F hF
      have : (fun y => (a+b) (toCube P y)) * F = (fun y => a (toCube P y)) * F +
          (fun y => b (toCube P y)) * F := by
        funext y; exact add_mul _ _ _
      rw [this]
      exact add_mem (ha F hF) (hb F hF)
    · intro a b _ _ ha hb F hF
      have : (fun y => (a*b) (toCube P y)) * F = (fun y => a (toCube P y)) *
          ((fun y => b (toCube P y)) * F) := by
        funext y; exact mul_assoc _ _ _
      rw [this]
      exact ha _ (hb F hF)
  have h1 : test P (fun _ => 1) 0 0 0 = 1 := by
    funext y; simp [test, sphereTest, zonal, wave]
  have h2 := key _ (test_mem P (g := fun _ => 1) contDiff_const (fun _ => rfl) 0 0 0)
  rwa [h1, mul_one] at h2

def interior : Set Coordinates := Ioo 0 P.period ×ˢ (Ioo 0 P.latLength ×ˢ Ioo 0 (2*π))

theorem angle_unique {x y : ℝ} (hx : x ∈ Ioo 0 (2*π)) (hy : y ∈ Ioo 0 (2*π))
    (h1 : cos x = cos y) (h2 : sin x = sin y) : x = y := by
  have h : cos (x-y) = 1 := by
    rw [cos_sub, h1, h2]
    linarith [sin_sq_add_cos_sq y]
  exact sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1,hy.2])
    (by linarith [hx.2,hy.1])).mp h)

theorem toCube_inj : InjOn (toCube P) (interior P) := by
  rintro ⟨t,s,θ⟩ ⟨ht,hs,hθ⟩ ⟨t',s',θ'⟩ ⟨ht',hs',hθ'⟩ h
  have hc (i : Fin 5) : coord P i (t,s,θ) = coord P i (t',s',θ') :=
    congrArg Subtype.val (congrFun h i)
  have hT := P.period_pos
  have hR := P.radius_pos
  have c0 : cos (2*π/P.period*t) = cos (2*π/P.period*t') := hc 0
  have c1 : sin (2*π/P.period*t) = sin (2*π/P.period*t') := hc 1
  have c2 : sin (s/P.R)*cos θ = sin (s'/P.R)*cos θ' := hc 2
  have c3 : sin (s/P.R)*sin θ = sin (s'/P.R)*sin θ' := hc 3
  have c4 : cos (s/P.R) = cos (s'/P.R) := hc 4
  have scale {r : ℝ} (hr : r ∈ Ioo 0 P.period) : 2*π/P.period*r ∈ Ioo 0 (2*π) := by
    refine ⟨mul_pos (by positivity) hr.1, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ hT]
    exact mul_lt_mul_of_pos_left hr.2 (by positivity)
  have e1 : t = t' := mul_left_cancel₀ (show 2*π/P.period ≠ 0 by positivity)
    (angle_unique (scale ht) (scale ht') c0 c1)
  have ang {r : ℝ} (hr : r ∈ Ioo 0 P.latLength) : 0 < r/P.R ∧ r/P.R < π :=
    ⟨div_pos hr.1 hR, (div_lt_iff₀ hR).mpr hr.2⟩
  have e2 : s/P.R = s'/P.R := injOn_cos ⟨(ang hs).1.le,(ang hs).2.le⟩
    ⟨(ang hs').1.le,(ang hs').2.le⟩ c4
  have e3 : s = s' := by field_simp at e2; exact e2
  have hsin := sin_pos_of_pos_of_lt_pi (ang hs).1 (ang hs).2
  rw [← e2] at c2 c3
  have e4 := angle_unique hθ hθ' (mul_left_cancel₀ hsin.ne' c2) (mul_left_cancel₀ hsin.ne' c3)
  have e5 : θ = θ' := e4
  rw [e1,e3,e5]

theorem weighted_interior (T : ℝ) (f : ℝ → ℝ) : ∀ᵐ t ∂weighted T f, t ∈ Ioo 0 T := by
  unfold weighted
  rw [ae_restrict_iff' measurableSet_Ico]
  apply (withDensity_absolutelyContinuous volume _).ae_le
  filter_upwards [(countable_singleton (0:ℝ)).ae_notMem volume] with t ht hm
  exact ⟨lt_of_le_of_ne hm.1 (fun e => ht e.symm), hm.2⟩

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem ae_interior : ∀ᵐ y ∂vol P hℓ hT, y ∈ interior P := by
  filter_upwards [ae_axes P hℓ hT (weighted_interior _ _) (weighted_interior _ _)
    (weighted_interior _ _)] with y hy
  exact hy

theorem test_bound {g : ℝ → ℝ} {B : ℝ} (hb : ∀ x, |g x| ≤ B) (k a : ℕ) (β : ℝ)
    (y : Coordinates) : |test P g k a β y| ≤ B := by
  have hB := (abs_nonneg _).trans (hb 0)
  unfold test sphereTest
  rw [abs_mul, abs_mul]
  exact (mul_le_mul (hb _) ((mul_le_mul (zonal_le _ _ _) (wave_le _ _ _) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)) (by positivity) hB).trans_eq (mul_one B)

theorem test_cont {g : ℝ → ℝ} (hg : Continuous g) (k a : ℕ) (β : ℝ) :
    Continuous (test P g k a β) := by
  have h1 := zonal_cont k a
  have h2 := wave_cont k β
  unfold test sphereTest
  fun_prop

/-- Orthogonality to all separated tests implies zero. -/
theorem tests_total {u : Coordinates → ℝ} (hu : Integrable u (vol P hℓ hT))
    (h0 : ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → Function.Periodic g P.period → ∀ k a β,
      ∫ y, u y * test P g k a β y ∂vol P hℓ hT = 0) : u =ᵐ[vol P hℓ hT] 0 := by
  let μ := vol P hℓ hT
  have hall : ∀ F ∈ Submodule.span ℝ (Tests P),
      Integrable (fun y => u y * F y) μ ∧ ∫ y, u y * F y ∂μ = 0 := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨g,hg,hp,k,a,β,rfl⟩ := hF
      obtain ⟨B,hB⟩ := periodic_bounded P.period_pos hp hg.continuous
      exact ⟨hu.mul_bdd (c := B) (test_cont P hg.continuous k a β).aestronglyMeasurable
        (ae_of_all _ (test_bound P hB k a β)), h0 g hg hp k a β⟩
    | zero => simp
    | add F G _ _ h1 h2 =>
      have he : (fun y => u y * (F+G) y) = (fun y => u y * F y) + fun y => u y * G y := by
        funext y; exact mul_add _ _ _
      rw [he]
      exact ⟨h1.1.add h2.1, by rw [integral_add' h1.1 h2.1, h1.2, h2.2, add_zero]⟩
    | smul c F _ h =>
      have he : (fun y => u y * (c • F) y) = fun y => c * (u y * F y) := by
        funext y; exact mul_left_comm _ _ _
      rw [he]
      exact ⟨h.1.const_mul c, by rw [integral_const_mul, h.2, mul_zero]⟩
  let a (y : Coordinates) := ENNReal.ofReal (u y)
  let b (y : Coordinates) := ENNReal.ofReal (-u y)
  have ma : AEMeasurable a μ := hu.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have mb : AEMeasurable b μ := hu.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have la : ∫⁻ y, a y ∂μ ≠ ∞ := ((lintegral_ofReal_le_lintegral_eNorm u).trans_lt hu.2).ne
  have lb : ∫⁻ y, b y ∂μ ≠ ∞ := ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hu.neg.2).ne
  have : IsFiniteMeasure (μ.withDensity a) := isFiniteMeasure_withDensity la
  have : IsFiniteMeasure (μ.withDensity b) := isFiniteMeasure_withDensity lb
  have hcm := (toCube_cont P).measurable
  have hmap : (μ.withDensity a).map (toCube P) = (μ.withDensity b).map (toCube P) := by
    apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) polynomials_separate
    intro g hg
    have hi := hall _ (polynomials_tests P hg)
    have ia : Integrable (fun y => (a y).toReal • g (toCube P y)) μ := by
      have := hu.pos_part.mul_bdd (c := ‖g‖)
        (g.continuous.comp (toCube_cont P)).aestronglyMeasurable
        (ae_of_all _ fun y => g.norm_coe_le_norm _)
      exact this
    have ib : Integrable (fun y => (b y).toReal • g (toCube P y)) μ := by
      have := hu.neg.pos_part.mul_bdd (c := ‖g‖)
        (g.continuous.comp (toCube_cont P)).aestronglyMeasurable
        (ae_of_all _ fun y => g.norm_coe_le_norm _)
      exact this
    rw [integral_map hcm.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hcm.aemeasurable g.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ ma (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ mb (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← sub_eq_zero, ← integral_sub ia ib]
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans hi.2
    change (a y).toReal * _ - (b y).toReal * _ = _
    rw [← sub_mul]
    congr 1
    simp only [a, b, ENNReal.toReal_ofReal']
    rcases le_total 0 (u y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hgm : MeasurableSet (interior P) :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hg := ae_interior P hℓ hT
  have heq : μ.withDensity a = μ.withDensity b := by
    ext s hs
    have hm := (hs.inter hgm).image_of_measurable_injOn hcm
      ((toCube_inj P).mono inter_subset_right)
    have hv (c : Coordinates → ℝ≥0∞) : (μ.withDensity c) s =
        ((μ.withDensity c).map (toCube P)) (toCube P '' (s ∩ interior P)) := by
      rw [Measure.map_apply hcm hm]
      apply measure_congr
      filter_upwards [(withDensity_absolutelyContinuous μ c).ae_le hg] with y hy
      constructor
      · exact fun h => ⟨y,⟨h,hy⟩,rfl⟩
      · rintro ⟨z,⟨hz,hz'⟩,e⟩
        rwa [← toCube_inj P hz' hy e]
    rw [hv, hv, hmap]
  have hab := (withDensity_eq_iff ma mb la).mp heq
  filter_upwards [hab] with y hy
  have h1 : u y ≤ 0 := by
    by_contra! h
    have : a y = 0 := by rw [hy]; exact ENNReal.ofReal_of_nonpos (by linarith)
    exact absurd (ENNReal.ofReal_eq_zero.mp this) (by linarith)
  have h2 : 0 ≤ u y := by
    by_contra! h
    have : b y = 0 := by rw [← hy]; exact ENNReal.ofReal_of_nonpos (by linarith)
    have := ENNReal.ofReal_eq_zero.mp this
    linarith
  exact le_antisymm h1 h2

end Ordered.Charts.RingHeat
end
