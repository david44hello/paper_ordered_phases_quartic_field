-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlowCond

/-! The velocity C²g along the path and the corrected path. The corrected
path has conditionally centered increments. All times are 1+s with s ≥ 0. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.Profile.Built.FlowPath
open ScaleEvolution

variable {I : Type} [Fintype I] {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {M : Modes (I → ℝ) I} (B : Input M μ) (V : (I → ℝ) → ℝ)

/-- Position and standard deviations at time s, constant for s ≤ 0. -/
def place (s : ℝ) (x : Ω) : Pt I := (B.coord (max 0 s) x,M.amp (max 0 s))
def slope (k : I) (s : ℝ) (x : Ω) := meanV V (D (e k) V) (place B s x)
def vel (k : I) (s : ℝ) (x : Ω) := M.r (max 0 s) k ^ 2 * slope B V k s x
def inn (t : ℝ) (x : Ω) (k : I) := B.coord (max 0 t) x k + ∫ s in Ioc 0 t, vel B V k s x

omit [IsProbabilityMeasure μ] in
lemma place_cont (x : Ω) : Continuous (fun s => place B s x) := by
  have hm : Continuous (fun s : ℝ => max 0 s) := continuous_const.max continuous_id
  have hi (s : ℝ) : max 0 s ∈ Ici (0:ℝ) := le_max_left _ _
  refine ((B.coord_cont x le_rfl).comp_continuous hm hi).prodMk ?_
  have ha : ContinuousOn M.amp (Ici 0) := fun s hs =>
    (M.amp_deriv hs).continuousAt.continuousWithinAt
  exact ha.comp_continuous hm hi

omit [Fintype I] in
lemma rate_cont (M : Modes (I → ℝ) I) (k : I) : Continuous (fun s : ℝ => M.r (max 0 s) k) := by
  have hr : ContinuousOn (fun s => M.r s k) (Ici 0) := fun s hs =>
    (M.r_deriv hs k).continuousAt.continuousWithinAt
  exact hr.comp_continuous (continuous_const.max continuous_id) fun s => le_max_left _ _

omit [Fintype I] in
lemma rate_le (M : Modes (I → ℝ) I) {s : ℝ} (hs : 0 ≤ s) (k : I) : M.r s k ≤ M.r 0 k := by
  unfold Modes.r
  rw [add_zero]
  exact inv_anti₀ (M.pos k) (by linarith)

lemma integral_meas {Z : Type} [MeasurableSpace Z] {v : ℝ → Z → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ x, Continuous (fun s => v s x)) (hm : ∀ s ∈ Icc a b, Measurable (v s)) :
    StronglyMeasurable (fun x => ∫ s in Ioc a b, v s x) := by
  let v' := fun s x => v (max a (min b s)) x
  have he : (fun x => ∫ s in Ioc a b, v s x) = fun x => ∫ s in Ioc a b, v' s x := by
    funext x
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [v',min_eq_right hs.2,max_eq_right hs.1.le]
  have h : Measurable (fun p : ℝ × Z => v' p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable (u := v')
      (fun x => (hc x).comp (continuous_const.max (continuous_const.min continuous_id)))
      (fun s => hm _ ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩)
  rw [he]
  exact (h.comp measurable_swap).stronglyMeasurable.integral_prod_right'

/-- Integrals in time of continuous adapted paths are adapted. -/
lemma integral_adapted {m' : MeasurableSpace Ω} {v : ℝ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ x, Continuous (fun s => v s x)) (hm : ∀ s ∈ Icc a b, Measurable[m'] (v s)) :
    StronglyMeasurable[m'] (fun x => ∫ s in Ioc a b, v s x) :=
  @integral_meas Ω m' v a b hab hc hm

variable {B V} (hV : Well V)
include hV

omit [IsProbabilityMeasure μ] in
lemma slope_cont (k : I) (x : Ω) : Continuous (fun s => slope B V k s x) :=
  (mean_continuous hV (hV.test.dir _)).comp (place_cont B x)

omit [IsProbabilityMeasure μ] in
lemma vel_cont (k : I) (x : Ω) : Continuous (fun s => vel B V k s x) :=
  ((rate_cont M k).pow 2).mul (slope_cont hV k x)

omit [IsProbabilityMeasure μ] in
lemma slope_past (k : I) {s : ℝ} (hs : 0 ≤ s) : StronglyMeasurable[past B s] (slope B V k s) := by
  have h := mean_adapted (B := B) hV (hV.test.dir (e k)) hs
  unfold slope place
  rwa [max_eq_right hs]

omit [IsProbabilityMeasure μ] in
lemma vel_past (k : I) {s : ℝ} (hs : 0 ≤ s) : StronglyMeasurable[past B s] (vel B V k s) :=
  (slope_past hV k hs).const_mul _

omit [IsProbabilityMeasure μ] in
lemma vel_meas (k : I) (s : ℝ) : Measurable (vel B V k s) := by
  have h : vel B V k s = vel B V k (max 0 s) := by
    unfold vel slope place
    rw [max_eq_right (le_max_left 0 s)]
  rw [h]
  exact ((vel_past hV k (le_max_left 0 s)).mono (past_le B _)).measurable

omit [IsProbabilityMeasure μ] in
lemma vel_joint (k : I) : Measurable (fun p : ℝ × Ω => vel B V k p.1 p.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := vel B V k) (vel_cont hV k) (vel_meas hV k)

omit [IsProbabilityMeasure μ] in
lemma inn_past {t : ℝ} (ht : 0 ≤ t) (k : I) :
    StronglyMeasurable[past B t] (fun x => inn B V t x k) := by
  unfold inn
  rw [max_eq_right ht]
  have h : Measurable[past B t] (B.coord t) := coord_past B ht le_rfl
  refine ((measurable_pi_apply k).comp h).stronglyMeasurable.add
    (integral_adapted ht (vel_cont hV k) fun s hs => ?_)
  exact ((vel_past hV k hs.1).mono (past_mono B hs.2)).measurable

omit [IsProbabilityMeasure μ] in
lemma inn_cont (x : Ω) (k : I) : Continuous (fun t => inn B V t x k) := by
  have h₁ : Continuous (fun t => B.coord (max 0 t) x k) :=
    (continuous_apply k).comp (continuous_fst.comp (place_cont B x))
  have hc := vel_cont (B := B) hV k x
  have h₂ : Continuous (fun t => ∫ s in (0:ℝ)..max 0 t, vel B V k s x) :=
    (intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) 0).comp
      (continuous_const.max continuous_id)
  refine (h₁.add h₂).congr fun t => ?_
  unfold inn
  change B.coord (max 0 t) x k + (∫ s in (0:ℝ)..max 0 t, vel B V k s x) = _
  rw [intervalIntegral.integral_of_le (le_max_left _ _)]
  rcases le_total 0 t with ht | ht
  · simp only [max_eq_right ht]
  · simp [max_eq_left ht,Ioc_eq_empty_of_le ht]

/-- Bounds of all orders on the velocity, uniform in time. -/
theorem vel_moments (k : I) (q : ℕ) : ∃ m, ∀ s, Integrable (fun x => |vel B V k s x|^q) (law B V) ∧
    (∫ x, |vel B V k s x|^q ∂law B V) ≤ m := by
  obtain ⟨m,hm⟩ := mean_moments (B := B) hV (hV.test.dir (e k)) q
  refine ⟨(M.r 0 k ^ 2)^q * m,fun s => ?_⟩
  obtain ⟨h₁,h₂⟩ := hm (max 0 s) (le_max_left _ _)
  have he (x) : |vel B V k s x|^q = (M.r (max 0 s) k ^ 2)^q *
      |meanV V (D (e k) V) (B.coord (max 0 s) x,M.amp (max 0 s))|^q := by
    unfold vel slope place
    rw [abs_mul,mul_pow,abs_of_nonneg (sq_nonneg (M.r (max 0 s) k))]
  simp_rw [he]
  refine ⟨h₁.const_mul _,?_⟩
  rw [integral_const_mul]
  have h0 : 0 ≤ ∫ x, |meanV V (D (e k) V) (B.coord (max 0 s) x,M.amp (max 0 s))|^q ∂law B V :=
    integral_nonneg fun _ => by positivity
  have hr := (M.r_pos (le_max_left 0 s) k).le
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _)
    (pow_le_pow_left₀ hr (rate_le M (le_max_left 0 s) k) 2) q) h₂ h0 (by positivity)

lemma vel_int (k : I) (s : ℝ) : Integrable (vel B V k s) (law B V) := by
  obtain ⟨m,hm⟩ := vel_moments (B := B) hV k 1
  have h := (hm s).1
  simp only [pow_one] at h
  exact (integrable_norm_iff (vel_meas hV k s).aestronglyMeasurable).mp h

lemma vel_prod (k : I) (a b : ℝ) :
    Integrable (fun p : ℝ × Ω => vel B V k p.1 p.2) ((volume.restrict (Ioc a b)).prod (law B V)) := by
  have hp := probability (B := B) hV
  obtain ⟨m,hm⟩ := vel_moments (B := B) hV k 1
  simp only [pow_one] at hm
  have hj := (vel_joint (B := B) hV k).stronglyMeasurable
  refine (integrable_prod_iff hj.aestronglyMeasurable).mpr ⟨ae_of_all _ fun s => vel_int hV k s,?_⟩
  refine (integrable_const m).mono' hj.norm.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hm s).2

omit [IsProbabilityMeasure μ] hV in
lemma coord_test {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (k : I) :
    Test (fun z : State I Θ => z.2.1 k) := test_of
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).comp
    ((ContinuousLinearMap.fst ℝ (I → ℝ) Θ).comp (ContinuousLinearMap.snd ℝ (I → ℝ) ((I → ℝ) × Θ))))
  (fun _ => rfl)

omit [IsProbabilityMeasure μ] hV in
lemma field_test {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (k : I) :
    Test (fun z : State I Θ => z.1 k) := test_of
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).comp
    (ContinuousLinearMap.fst ℝ (I → ℝ) ((I → ℝ) × Θ))) (fun _ => rfl)

lemma coord_int {s : ℝ} (hs : 0 ≤ s) (k : I) : Integrable (fun x => B.coord s x k) (law B V) :=
  int_of_free hV ((B.coord_L2 hs k).integrable one_le_two)

/-- Conditioning on the past turns the pull towards the terminal field into the velocity. -/
theorem pull {s : ℝ} (hs : 0 ≤ s) {A : Set Ω} (hA : MeasurableSet[past B s] A) (k : I) :
    (∫ x in A, M.r s k * (B.Y x k - B.coord s x k) ∂law B V) = -∫ x in A, vel B V k s x ∂law B V := by
  have hx : Test (fun x : I → ℝ => x k) :=
    test_of (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k) fun _ => rfl
  have h := mean_event (B := B) hV hx hs hA
  have hc := (coord_int (B := B) hV hs k).integrableOn (s := A)
  have hy := (terminal_int (B := B) hV hx).integrableOn (s := A)
  rw [integral_const_mul,integral_sub hy hc,← h.2,← integral_sub h.1 hc,← integral_const_mul,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hg := mean_gradient hV (B.coord s x,M.amp s) k
  have ha : M.amp s k ^ 2 = M.r s k := Real.sq_sqrt (M.r_pos hs k).le
  dsimp only at hg ⊢
  rw [ha] at hg
  unfold vel slope place
  rw [max_eq_right hs]
  linear_combination (-M.r s k) * hg

/-- Increments of the corrected path are centered on every past event. -/
theorem inn_event {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) {A : Set Ω}
    (hA : MeasurableSet[past B t] A) (k : I) :
    (∫ x in A, (inn B V s x k - inn B V t x k) ∂law B V) = 0 := by
  have hp := probability (B := B) hV
  have hs' := ht.trans hs
  let f : State I ℝ → ℝ := fun z => z.2.1 k
  have hf : Test f := coord_test k
  have hAf := past_le_full B t A hA
  let F := fun s => ∫ x in A, B.coord s x k ∂law B V
  have hcF : ContinuousOn F (Ici t) := evolve_cont (θ := fun _ => (0:ℝ)) hV ht hAf hf continuousOn_const
  have hdF (u : ℝ) (hu : t < u) : HasDerivAt F (-∫ x in A, vel B V k u x ∂law B V) u := by
    have h := evolve_deriv (θ := fun _ => (0:ℝ)) hV ht hu hAf hf (hasDerivAt_const u (0:ℝ))
    rw [← pull hV (ht.trans hu.le) (past_mono B hu.le A hA) k]
    convert h using 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h₁ (j : I) (z : State I ℝ) : D (axis j) f z = e j k := by
      change D _ (fun z => _) z = _
      have := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).comp
        ((ContinuousLinearMap.fst ℝ (I → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (I → ℝ) ((I → ℝ) × ℝ)))).hasFDerivAt (x := z)).fderiv
      unfold D
      exact congrArg (fun L : State I ℝ →L[ℝ] ℝ => L (axis j)) this
    have h₂ (j : I) (z : State I ℝ) : D (axis j) (D (axis j) f) z = 0 := by
      have : D (axis j) f = fun _ => e j k := funext (h₁ j)
      rw [this,Test.D_const]
    have h₃ (z : State I ℝ) : D (0,0,(0:ℝ)) f z = 0 := by
      unfold D
      exact map_zero _
    simp only [gen,h₁,h₂,h₃,e,Pi.single_apply]
    simp
  have hvi := (vel_prod (B := B) hV k t s).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A)))
  have hint : IntervalIntegrable (fun u => -∫ x in A, vel B V k u x ∂law B V) volume t s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
    exact hvi.integral_prod_left.neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (hcF.mono Icc_subset_Ici_self) (fun u hu => hdF u hu.1) hint
  rw [intervalIntegral.integral_of_le hs,integral_neg,integral_integral_swap hvi] at hFTC
  have he (x : Ω) : inn B V s x k - inn B V t x k =
      (B.coord s x k - B.coord t x k) + ∫ u in Ioc t s, vel B V k u x := by
    have hc := vel_cont (B := B) hV k x
    unfold inn
    rw [max_eq_right hs',max_eq_right ht,← intervalIntegral.integral_of_le hs',
      ← intervalIntegral.integral_of_le ht,← intervalIntegral.integral_of_le hs,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
        (hc.intervalIntegrable t s)]
    ring
  simp_rw [he]
  have c₁ := (coord_int (B := B) hV hs' k).integrableOn (s := A)
  have c₂ := (coord_int (B := B) hV ht k).integrableOn (s := A)
  have hv : Integrable (fun x => ∫ u in Ioc t s, vel B V k u x) ((law B V).restrict A) :=
    hvi.swap.integral_prod_left
  have c₃ : Integrable (fun x => B.coord s x k - B.coord t x k) ((law B V).restrict A) := c₁.sub c₂
  rw [integral_add c₃ hv,integral_sub c₁ c₂]
  change F s - F t + _ = 0
  rw [← hFTC]
  exact neg_add_cancel _

end Ordered.Profile.Built.FlowPath
end
