-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressureReflection
public import Ordered.Proofs.Angular
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.RingTheory.PiTensorProduct

/-! Section 22. Propagated positive-half smears on the longitude circle. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Real Topology ENNReal InnerProductSpace ComplexConjugate ContDiff
namespace Ordered.MeridianDensity
open Pressure

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The smooth real tests are sufficient. Complex span will be taken later. -/
structure Smear where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  half : tsupport f ⊆ Ioo 0 π

theorem Smear.integrable (s : Smear) : Integrable s.f :=
  s.smooth.continuous.integrable_of_hasCompactSupport s.compact

def wave (k : ℤ) (z : ℂ) := Complex.exp (z * k * Complex.I)

theorem wave_on_circle (k : ℤ) (t : ℝ) :
    AddCircle.fourier k (t : Angular.Angle) = wave k t := by
  rw [Angular.fourier_radians, Angular.wave, wave]
  push_cast
  rfl

theorem wave_norm (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 := by
  rw [← wave_on_circle]
  rw [Angular.fourier_radians, Angular.norm_wave]

def strip (a : ℝ) := {z : ℂ | |z.im| < a}

theorem strip_open (a : ℝ) : IsOpen (strip a) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

theorem strip_connected (a : ℝ) : IsPreconnected (strip a) := by
  have e : strip a = {z : ℂ | -a < z.im} ∩ {z : ℂ | z.im < a} := by
    ext z
    exact abs_lt (a := z.im) (b := a)
  rw [e]
  exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected

theorem real_in_strip {a : ℝ} (ha : 0 < a) (x : ℝ) : (x : ℂ) ∈ strip a := by
  simpa [strip] using ha

theorem wave_growth (k : ℤ) {a : ℝ} {z : ℂ} (hz : z ∈ strip a) :
    ‖wave k z‖ ≤ Real.exp (a * |(k : ℝ)|) := by
  rw [wave, Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub,
    Complex.mul_im, Complex.intCast_im, Complex.intCast_re, zero_add]
  exact (neg_le_abs _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (le_of_lt hz) (abs_nonneg _)))

theorem geometric (a : ℝ) (ha : 0 < a) :
    Summable (fun k : ℤ => Real.exp (-a * |(k : ℝ)|)) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_natCast, Int.cast_neg, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _), ← Real.exp_natCast_mul, mul_comm (-a)] using h

/-- Exponential decay on the integer lattice. -/
structure Decay (c : ℤ → ℂ) (a C : ℝ) : Prop where
  radius : 0 < a
  constant : 0 ≤ C
  le : ∀ k, ‖c k‖ ≤ Real.exp (-a * |(k : ℝ)|) * C

def series (c : ℤ → ℂ) (z : ℂ) := ∑' k, wave k z * c k

variable {a C : ℝ} {c : ℤ → ℂ}

theorem Decay.summable (h : Decay c a C) : Summable (fun k => ‖c k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h.le
    ((geometric a h.radius).mul_right C)

theorem Decay.analytic (h : Decay c a C) {d : ℝ} (hd : d < a) :
    AnalyticOnNhd ℂ (series c) (strip d) := by
  apply DifferentiableOn.analyticOnNhd _ (strip_open d)
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun k z => wave k z * c k)
    ((geometric (a-d) (sub_pos.mpr hd)).mul_right C) (fun k => ?_) (strip_open d) ?_
  · unfold wave
    fun_prop
  · intro k z hz
    rw [norm_mul]
    refine (mul_le_mul (wave_growth k hz) (h.le k) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

theorem Decay.continuous (h : Decay c a C) : Continuous (fun t : ℝ => series c t) :=
  (h.analytic (half_lt_self h.radius)).continuousOn.comp_continuous
    Complex.continuous_ofReal (real_in_strip (half_pos h.radius))

theorem Decay.identity (h : Decay c a C)
    (hzero : ∀ x ∈ Ioo 0 π, series c x = 0) : ∀ t : ℝ, series c t = 0 := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), series c z = 0 := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds Real.pi_pos)] with x hx hy
    exact hzero x ⟨hx,hy⟩
  have hp := half_pos h.radius
  have hh : (0:ℂ) ∈ strip (a/2) := by simpa using real_in_strip hp 0
  exact fun t => (h.analytic (half_lt_self h.radius)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (strip_connected _) hh hf (real_in_strip hp t)

theorem Decay.unique (h : Decay c a C)
    (hzero : ∀ x ∈ Ioo 0 π, series c x = 0) : c = 0 := by
  have f : (fun x : Angular.Angle => ∑' k, AddCircle.fourier k x • c k) = 0 := by
    funext x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    simp_rw [wave_on_circle, smul_eq_mul]
    exact h.identity hzero t
  have hh := AddCircle.fourierCoeff_tsum_fourier_smul (T := 2*π) h.summable
  rw [f] at hh
  rw [← hh]
  funext k
  simp [AddCircle.fourierCoeff]

theorem Decay.of_smears (h : Decay c a C)
    (he : ∀ s : Smear, (∫ t, s.f t • series c t) = 0) : c = 0 := by
  have e := (isOpen_Ioo (a := (0:ℝ)) (b := π)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (h.continuous.locallyIntegrable.locallyIntegrableOn (μ := volume) _)
    (fun f h₁ h₂ h₃ => he ⟨f,h₁,h₂,h₃⟩)
  apply h.unique
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr e)
    isOpen_Ioo h.continuous.continuousOn continuousOn_const

def Smear.coeff (s : Smear) (k : ℤ) : ℂ :=
  conj (∫ t : ℝ, s.f t • wave k t)

theorem Smear.coeff_bound (s : Smear) (k : ℤ) :
    ‖s.coeff k‖ ≤ ∫ t, ‖s.f t‖ := by
  rw [coeff, Complex.norm_conj]
  refine norm_integral_le_of_norm_le s.integrable.norm (ae_of_all _ ?_)
  intro t
  rw [norm_smul, wave_norm, mul_one]

theorem Smear.wave_int (s : Smear) (k : ℤ) :
    Integrable (fun t : ℝ => s.f t • wave k t) := by
  have hm : Continuous (fun t : ℝ => s.f t • wave k t) := by
    have := s.smooth.continuous
    unfold wave
    fun_prop
  exact s.integrable.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun t => by
    rw [norm_smul, wave_norm, mul_one])

theorem Decay.test (h : Decay c a C) (s : Smear) :
    (∫ t, s.f t • series c t) = ∑' k, conj (s.coeff k) * c k := by
  let F (k : ℤ) (t : ℝ) := (s.f t • wave k t) * c k
  have hi (k) : Integrable (F k) := (s.wave_int k).mul_const _
  have hsum : Summable fun k => ∫ t, ‖F k t‖ := by
    simp only [F, norm_mul, norm_smul, wave_norm, mul_one, integral_mul_const]
    exact h.summable.mul_left _
  have H := integral_tsum_of_summable_integral_norm hi hsum
  simp only [F, smul_mul_assoc, tsum_const_smul''] at H
  simp only [series, Smear.coeff, starRingEnd_self_apply]
  refine H.symm.trans (tsum_congr fun k => ?_)
  rw [← integral_mul_const]
  simp only [smul_mul_assoc]

/-- The first chaos in longitude Fourier coordinates. -/
abbrev First (E : Type) [NormedAddCommGroup E] := lp (fun _ : ℤ => E) 2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Decay and surjectivity on each fixed mode. The massive ring spectrum
below supplies this pair of properties without a uniform inverse bound. -/
structure Propagator (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  T : ℤ → E →L[ℂ] E
  a : ℝ
  pos : 0 < a
  bound : ∀ k x, ‖T k x‖ ≤ Real.exp (-a * |(k:ℝ)|) * ‖x‖
  onto : ∀ k, Function.Surjective (T k)

namespace Propagator

variable (P : Propagator E)

theorem mem (s : Smear) (w : E) : Memℓp (fun k => s.coeff k • P.T k w) 2 := by
  apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
  rw [memℓp_gen_iff (by norm_num : 0 < (1:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one,Real.rpow_one]
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    _ (((geometric P.a P.pos).mul_right ‖w‖).mul_left (∫ t, ‖s.f t‖))
  intro k
  rw [norm_smul]
  exact mul_le_mul (s.coeff_bound k) (P.bound k w) (norm_nonneg _) (integral_nonneg fun _ =>
    norm_nonneg _)

def smear (s : Smear) (w : E) : First E := ⟨_,P.mem s w⟩

def space : Submodule ℂ (First E) :=
  Submodule.span ℂ {v | ∃ (s : Smear) (w : E), v = P.smear s w}

def coefficients (w : E) (v : First E) (k : ℤ) := ⟪P.T k w,v k⟫_ℂ

theorem decay (w : E) (v : First E) :
    Decay (P.coefficients w v) P.a (‖w‖ * ‖v‖) where
  radius := P.pos
  constant := by positivity
  le k := by
    rw [coefficients, ← mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (P.bound k w)
      (lp.norm_apply_le_norm (by norm_num) v k) (norm_nonneg _) (by positivity))

theorem pairing (s : Smear) (w : E) (v : First E) :
    ⟪P.smear s w, v⟫_ℂ = ∫ t, s.f t • series (P.coefficients w v) t := by
  rw [(P.decay w v).test, lp.inner_eq_tsum]
  exact tsum_congr fun k => inner_smul_left _ _ _

theorem separating (v : First E) (hv : ∀ s w, ⟪P.smear s w, v⟫_ℂ = 0) : v = 0 := by
  have h (w) : P.coefficients w v = 0 :=
    (P.decay w v).of_smears fun s => (P.pairing s w v).symm.trans (hv s w)
  ext k
  obtain ⟨w,hw⟩ := P.onto k (v k)
  have he : ⟪P.T k w,v k⟫_ℂ = 0 := congrFun (h w) k
  rw [hw,inner_self_eq_zero] at he
  exact he

theorem dense [CompleteSpace E] : Dense (P.space : Set (First E)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro v hv
  apply P.separating v
  intro s w
  apply (P.space.topologicalClosure.mem_orthogonal v).mp hv
  exact P.space.le_topologicalClosure (Submodule.subset_span ⟨s,w,rfl⟩)

end Propagator

end Ordered.MeridianDensity
end
