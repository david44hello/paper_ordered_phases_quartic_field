-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeExpectation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Convergence in law of fixed-cutoff spatial and time averages

We use probability measure on a common parameter space, absorbing the
total volume into the integrand. A grid field can be extended as a step
function on this space. For bounded integrands, convergence of every
finite list implies convergence of all moments of the integral by Fubini.
Polynomial approximation then tests the integral by continuous functions.
This argument needs no continuity of paths.
-/

open MeasureTheory

namespace Average

variable {T : Type} [MeasurableSpace T] {X : Interaction} {B : ℝ}

structure Bounded (T : Type) [MeasurableSpace T] (X : Interaction) (B : ℝ) where
  f : X.Ω → T → ℝ
  meas : Measurable (Function.uncurry f)
  bound : ∀ z t, ‖f z t‖ ≤ B

namespace Bounded

variable (F : Bounded T X B) (ν : Measure T) [IsProbabilityMeasure ν]

def avg (z : X.Ω) := ∫ t, F.f z t ∂ν

def obs (l : List T) (z : X.Ω) := (l.map (F.f z)).prod

theorem obs_measurable (l : List T) : Measurable (F.obs l) := by
  induction l with
  | nil => exact measurable_const
  | cons t l ih =>
    exact (F.meas.comp (measurable_id.prodMk measurable_const)).mul ih

theorem obs_bound (l : List T) (z : X.Ω) : ‖F.obs l z‖ ≤ B ^ l.length := by
  induction l with
  | nil => simp [obs]
  | cons t l ih =>
    have hb := F.bound z t
    simp only [obs, List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ'] at *
    exact mul_le_mul hb ih (norm_nonneg _) ((norm_nonneg _).trans hb)

theorem avg_measurable : Measurable (F.avg ν) :=
  F.meas.stronglyMeasurable.integral_prod_right'.measurable

theorem avg_bound (z : X.Ω) : ‖F.avg ν z‖ ≤ B := by
  simpa [avg] using norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall (F.bound z))

def moment (l : List T) (p : ℕ) :=
  ∫ z, F.obs l z * F.avg ν z ^ p ∂X.μ

theorem moment_bound (l : List T) (p : ℕ) :
    ‖F.moment ν l p‖ ≤ B ^ l.length * B ^ p := by
  have h (z : X.Ω) : ‖F.obs l z * F.avg ν z ^ p‖ ≤ B ^ l.length * B ^ p := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (F.obs_bound l z)
      (pow_le_pow_left₀ (norm_nonneg _) (F.avg_bound ν z) p)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (F.obs_bound l z))
  simpa [moment] using norm_integral_le_of_norm_le_const (μ := X.μ) (Eventually.of_forall h)

theorem moment_measurable (l : List T) (p : ℕ) :
    Measurable (fun t => F.moment ν (t::l) p) := by
  have h : Measurable (fun q : T × X.Ω =>
      (F.f q.2 q.1 * F.obs l q.2) * F.avg ν q.2 ^ p) :=
    ((F.meas.comp measurable_swap).mul ((F.obs_measurable l).comp measurable_snd)).mul
      (((F.avg_measurable ν).comp measurable_snd).pow_const _)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem moment_succ (l : List T) (p : ℕ) :
    F.moment ν l (p+1) = ∫ t, F.moment ν (t::l) p ∂ν := by
  let g (z : X.Ω) (t : T) := (F.f z t * F.obs l z) * F.avg ν z ^ p
  have hi : Integrable (Function.uncurry g) (X.μ.prod ν) := by
    have h : Measurable (Function.uncurry g) :=
      (F.meas.mul ((F.obs_measurable l).comp measurable_fst)).mul
        (((F.avg_measurable ν).comp measurable_fst).pow_const p)
    refine Integrable.of_bound h.aestronglyMeasurable (B ^ (l.length+1) * B ^ p)
      (Eventually.of_forall fun ⟨z,t⟩ => ?_)
    change ‖F.obs (t::l) z * F.avg ν z ^ p‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_mul (F.obs_bound _ z) (pow_le_pow_left₀ (norm_nonneg _) (F.avg_bound ν z) _)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (F.obs_bound (t::l) z))
  refine Eq.trans ?_ (integral_integral_swap hi)
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change F.obs l z * F.avg ν z ^ (p+1) = ∫ t, (F.f z t * F.obs l z) * F.avg ν z ^ p ∂ν
  rw [integral_mul_const, integral_mul_const, pow_succ]
  unfold avg
  ring

variable {U : ℕ → Interaction} {Y : Interaction} {A : ∀ i, Bounded T (U i) B}
  {D : Bounded T Y B}

def Lists (A : ∀ i, Bounded T (U i) B) (D : Bounded T Y B) : Prop :=
  ∀ l : List T, Tendsto (fun i => ∫ z, (A i).obs l z ∂(U i).μ) atTop
    (𝓝 (∫ z, D.obs l z ∂Y.μ))

theorem Lists.moments (h : Lists A D) (l : List T) (p : ℕ) :
    Tendsto (fun i => (A i).moment ν l p) atTop (𝓝 (D.moment ν l p)) := by
  induction p generalizing l with
  | zero => simpa [moment] using h l
  | succ p ih =>
    simp_rw [moment_succ]
    refine tendsto_integral_of_dominated_convergence (fun _ => B ^ (l.length+1) * B ^ p)
      (fun i => ((A i).moment_measurable ν l p).aestronglyMeasurable)
      (integrable_const _) (fun i => Eventually.of_forall fun t => ?_)
      (Eventually.of_forall fun t => ih (t::l))
    exact (A i).moment_bound ν (t::l) p

theorem integral_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun z => f (F.avg ν z)) X.μ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp (F.avg_measurable ν)).aestronglyMeasurable C
    (Eventually.of_forall fun z => hC _ (abs_le.mp (F.avg_bound ν z)))

theorem Lists.polynomial (h : Lists A D) (p : Polynomial ℝ) :
    Tendsto (fun i => ∫ z, p.eval ((A i).avg ν z) ∂(U i).μ) atTop
      (𝓝 (∫ z, p.eval (D.avg ν z) ∂Y.μ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he {X : Interaction} (G : Bounded T X B) :
        (∫ z, (p+q).eval (G.avg ν z) ∂X.μ) = (∫ z, p.eval (G.avg ν z) ∂X.μ) +
        (∫ z, q.eval (G.avg ν z) ∂X.μ) := by
      simp_rw [Polynomial.eval_add]
      exact integral_add (G.integral_continuous ν _ p.continuous)
        (G.integral_continuous ν _ q.continuous)
    simp_rw [he]
    exact hp.add hq
  | monomial n c =>
    simp_rw [Polynomial.eval_monomial, integral_const_mul]
    simpa [moment, obs] using! (h.moments ν [] n).const_mul c

private theorem approximation {ε : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (p : Polynomial ℝ) (hp : ∀ x ∈ Set.Icc (-B) B, |p.eval x - f x| < ε) :
    |(∫ z, p.eval (F.avg ν z) ∂X.μ) - (∫ z, f (F.avg ν z) ∂X.μ)| ≤ ε := by
  rw [← integral_sub (F.integral_continuous ν _ p.continuous) (F.integral_continuous ν _ hf)]
  have h (z : X.Ω) := (hp _ (abs_le.mp (F.avg_bound ν z))).le
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := X.μ)
    (f := fun z => p.eval (F.avg ν z) - f (F.avg ν z)) (C := ε)
    (Eventually.of_forall fun z => h z)

theorem Lists.continuous (h : Lists A D) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ z, f ((A i).avg ν z) ∂(U i).μ) atTop
      (𝓝 (∫ z, f (D.avg ν z) ∂Y.μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-B) B f hf.continuousOn _ h₃
  filter_upwards [Metric.tendsto_nhds.mp (h.polynomial ν p) _ h₃] with i hi
  have h₁ := abs_le.mp ((A i).approximation ν hf p hp)
  have h₂ := abs_le.mp (D.approximation ν hf p hp)
  rw [Real.dist_eq, abs_lt] at hi ⊢
  constructor <;> linarith

end Bounded
/-! ## Removing the bound on the integrand by a uniform second moment -/

def clamp (b x : ℝ) := max (-b) (min x b)

theorem clamp_continuous (b : ℝ) : Continuous (clamp b) := by unfold clamp; fun_prop

theorem clamp_bound {b : ℝ} (hb : 0 < b) (x : ℝ) : ‖clamp b x‖ ≤ b := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clamp_error {b : ℝ} (hb : 0 < b) (x : ℝ) : ‖x - clamp b x‖ ≤ x ^ 2 / b := by
  rw [Real.norm_eq_abs, le_div_iff₀ hb, clamp]
  rcases le_total x b with hx|hx
  · rw [min_eq_left hx]
    rcases le_total (-b) x with h|h
    · rw [max_eq_right h, sub_self, abs_zero, zero_mul]
      exact sq_nonneg _
    · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith
  · rw [min_eq_right hx, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr hx)]
    nlinarith

structure Process (T : Type) [MeasurableSpace T] (X : Interaction) (B : ℝ) where
  f : X.Ω → T → ℝ
  meas : Measurable (Function.uncurry f)
  sq_int : ∀ t, Integrable (fun z => f z t ^ 2) X.μ
  sq_bound : ∀ t, (∫ z, f z t ^ 2 ∂X.μ) ≤ B

namespace Process

variable (F : Process T X B) (ν : Measure T) [IsProbabilityMeasure ν]

def avg (z : X.Ω) := ∫ t, F.f z t ∂ν

theorem avg_measurable : Measurable (F.avg ν) :=
  F.meas.stronglyMeasurable.integral_prod_right'.measurable

def trunc {b : ℝ} (hb : 0 < b) : Bounded T X b where
  f z t := clamp b (F.f z t)
  meas := (clamp_continuous b).measurable.comp F.meas
  bound _ _ := clamp_bound hb _

theorem joint_sq : Integrable (fun p => F.f p.1 p.2 ^ 2) (X.μ.prod ν) := by
  have h : Measurable (fun p : X.Ω × T => F.f p.1 p.2 ^ 2) := F.meas.pow_const 2
  rw [integrable_prod_iff' h.aestronglyMeasurable]
  refine ⟨Eventually.of_forall F.sq_int, Integrable.of_bound
    h.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable B ?_⟩
  refine Eventually.of_forall fun t => ?_
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  rw [abs_of_nonneg (integral_nonneg fun z => sq_nonneg (F.f z t))]
  exact F.sq_bound t

theorem joint : Integrable (Function.uncurry F.f) (X.μ.prod ν) :=
  ((F.joint_sq ν).add (integrable_const 1)).mono' F.meas.aestronglyMeasurable
    (Eventually.of_forall fun p => by
      change ‖F.f p.1 p.2‖ ≤ F.f p.1 p.2 ^ 2 + 1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (F.f p.1 p.2 - 1), sq_nonneg (F.f p.1 p.2 + 1)])

theorem trunc_error {b : ℝ} (hb : 0 < b) :
    (∫ z, ‖F.avg ν z - (F.trunc hb).avg ν z‖ ∂X.μ) ≤ B / b := by
  have hi := F.joint_sq ν
  have hh : ∀ᵐ z ∂X.μ, ‖F.avg ν z - (F.trunc hb).avg ν z‖ ≤
      (∫ t, F.f z t ^ 2 ∂ν) / b := by
    filter_upwards [hi.prod_right_ae] with z hz
    have hm : Measurable (F.f z) := F.meas.comp (measurable_const.prodMk measurable_id)
    have hu : Integrable (F.f z) ν :=
      (hz.add (integrable_const 1)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun t => by
          change ‖F.f z t‖ ≤ F.f z t ^ 2 + 1
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> nlinarith [sq_nonneg (F.f z t - 1), sq_nonneg (F.f z t + 1)])
    have hv : Integrable ((F.trunc hb).f z) ν := Integrable.of_bound
      ((clamp_continuous b).measurable.comp hm).aestronglyMeasurable b
        (Eventually.of_forall ((F.trunc hb).bound z))
    rw [avg, Bounded.avg, ← integral_sub hu hv, ← integral_div]
    exact norm_integral_le_of_norm_le (hz.div_const b)
      (Eventually.of_forall fun t => clamp_error hb (F.f z t))
  have hk := hi.integral_prod_left.div_const b
  have hmeas := (F.avg_measurable ν).sub ((F.trunc hb).avg_measurable ν)
  refine (integral_mono_ae ((hk.mono' hmeas.aestronglyMeasurable hh).norm) hk hh).trans ?_
  change (∫ z, (∫ t, F.f z t ^ 2 ∂ν) / b ∂X.μ) ≤ _
  rw [integral_div, integral_integral_swap (f := fun z t => F.f z t ^ 2) hi]
  exact div_le_div_of_nonneg_right (by
    simpa using integral_mono hi.integral_prod_right (integrable_const B) F.sq_bound) hb.le

theorem test_error {b : ℝ} (hb : 0 < b) {L : NNReal} {φ : ℝ → ℝ}
    (hl : LipschitzWith L φ) {C : ℝ} (hc : ∀ x y, dist (φ x) (φ y) ≤ C) :
    |(∫ z, φ (F.avg ν z) ∂X.μ) - (∫ z, φ ((F.trunc hb).avg ν z) ∂X.μ)| ≤
      L * (B / b) := by
  have int {u : X.Ω → ℝ} (hu : Measurable u) : Integrable (fun z => φ (u z)) X.μ := by
    refine Integrable.of_bound (hl.continuous.measurable.comp hu).aestronglyMeasurable
      (‖φ 0‖ + C) (Eventually.of_forall fun z => ?_)
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (φ (u z)) (φ 0)).trans (hc (u z) 0)
  have hfi := F.joint ν
  have hti : Integrable (Function.uncurry (F.trunc hb).f) (X.μ.prod ν) :=
    Integrable.of_bound (F.trunc hb).meas.aestronglyMeasurable b
      (Eventually.of_forall fun p => (F.trunc hb).bound p.1 p.2)
  rw [← integral_sub (int (F.avg_measurable ν)) (int ((F.trunc hb).avg_measurable ν))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (F.trunc_error ν hb) L.coe_nonneg)
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((hfi.integral_prod_left.sub hti.integral_prod_left).norm.const_mul (L : ℝ))
    (Eventually.of_forall fun z => ?_)
  exact hl.norm_sub_le _ _

variable {U : ℕ → Interaction} {Y : Interaction} {A : ∀ i, Process T (U i) B}
  {D : Process T Y B}

/-- At every fixed clipping level, finite-list product tests suffice. -/
theorem tendsto_avg
    (h : ∀ b : ℝ, ∀ hb : 0 < b, Bounded.Lists (fun i => (A i).trunc hb) (D.trunc hb)) :
    TendstoInDistribution (fun i => (A i).avg ν) atTop (D.avg ν) (fun i => (U i).μ) Y.μ := by
  have hx (i : ℕ) : AEMeasurable ((A i).avg ν) (U i).μ := ((A i).avg_measurable ν).aemeasurable
  have hy : AEMeasurable (D.avg ν) Y.μ := (D.avg_measurable ν).aemeasurable
  refine ⟨hx, hy, ?_⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro φ ⟨C,hc⟩ ⟨L,hl⟩
  simp only [Measure.coe_toProbabilityMeasure]
  simp_rw [integral_map (hx _) hl.continuous.aestronglyMeasurable,
    integral_map hy hl.continuous.aestronglyMeasurable]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₃ : 0 < ε/3 := by positivity
  have ht : Tendsto (fun b : ℝ => L * (B / b)) atTop (𝓝 0) := by
    simpa using! (tendsto_const_nhds.div_atTop (a := B)
      (tendsto_id : Tendsto (fun b : ℝ => b) atTop atTop)).const_mul (L : ℝ)
  obtain ⟨b,hb,he⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds h₃))).exists
  have hw := (h b hb).continuous ν hl.continuous
  filter_upwards [Metric.tendsto_nhds.mp hw _ h₃] with i hi
  have h₁ := abs_le.mp ((A i).test_error ν hb hl hc)
  have h₂ := abs_le.mp (D.test_error ν hb hl hc)
  rw [Real.dist_eq, abs_lt] at hi ⊢
  constructor <;> linarith

theorem tendsto_avg_test
    (h : ∀ b : ℝ, ∀ hb : 0 < b, Bounded.Lists (fun i => (A i).trunc hb) (D.trunc hb))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hb : ∃ C, ∀ x, |φ x| ≤ C) :
    Tendsto (fun i => ∫ z, φ ((A i).avg ν z) ∂(U i).μ) atTop
      (𝓝 (∫ z, φ (D.avg ν z) ∂Y.μ)) := by
  obtain ⟨C,hC⟩ := hb
  let f : BoundedContinuousFunction ℝ ℝ := ⟨⟨φ,hφ⟩, 2*C, fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hC x,hC y])⟩
  have hd := tendsto_avg ν h
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hd.forall_aemeasurable
    hd.aemeasurable_limit).mp hd f

end Process

end Average

end Ordered.Longitude
