-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionAction
public import Mathlib.Algebra.Order.Star.Real

/-! Propagation for a second, independent Gaussian increment. The increment
standard deviation need only be continuous at its zero at the lower limit. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace ContDiff

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

omit [NormedSpace ℝ E] in
lemma bounded_of_limit {q : ℝ} {X : ℝ → E} {x : E} (hc : ContinuousOn X (Ici q))
    (hl : Tendsto X atTop (𝓝 x)) : ∃ B : ℝ, ∀ t ≥ q, ‖X t‖ ≤ B := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 (hl.norm.eventually_le_const
    (show ‖x‖ < ‖x‖ + 1 by linarith))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := q) (b := t)).exists_bound_of_continuousOn
    (hc.mono Icc_subset_Ici_self)
  refine ⟨max B (‖x‖ + 1), fun s hs => ?_⟩
  rcases le_total s t with h|h
  · exact le_max_of_le_left (hB _ ⟨hs,h⟩)
  · exact le_max_of_le_right (ht s h)

lemma decay_int {q : ℝ} (hq : 0 < q) : IntegrableOn (fun s : ℝ => (s⁻¹)^2) (Ioi q) := by
  have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hq
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [Real.rpow_neg (hq.trans ht).le, inv_pow]

namespace Modes

variable (M : Modes E I) {q : ℝ}
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] in
lemma r_le {t : ℝ} (ht : 0 < t) (i : I) : M.r t i ≤ t⁻¹ :=
  one_div_le_one_div_of_le ht (le_add_of_nonneg_left (M.pos i).le) |>
    fun h => by simpa only [one_div, r] using h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] in
lemma r2_int (hq : 0 < q) (i : I) {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn f (Ici q)) (hl : Tendsto f atTop (𝓝 a)) :
    IntegrableOn (fun t => M.r t i ^ 2 * f t) (Ioi q) := by
  obtain ⟨B,hB⟩ := bounded_of_limit hc hl
  have hr : ContinuousOn (fun t => M.r t i) (Ioi q) := fun t ht =>
    (M.r_deriv (hq.trans ht).le i).continuousAt.continuousWithinAt
  refine ((decay_int hq).mul_const B).mono'
    (((hr.pow 2).mul (hc.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (pow_le_pow_left₀ (M.r_pos (hq.trans ht).le i).le (M.r_le (hq.trans ht) i) 2)
    (hB t ht.le) (norm_nonneg _) (sq_nonneg _)

def inc (q t : ℝ) (i : I) := Real.sqrt (M.r q i - M.r t i)
def dinc (q t : ℝ) (i : I) := M.r t i ^ 2 / (2 * M.inc q t i)
def point (q : ℝ) (x : E) (t : ℝ) : Params (Params E I) I :=
  ((x, M.amp t), M.inc q t)
def translate (q : ℝ) (x : E) (t : ℝ) (y : I → ℝ) := shift M.b (x, M.inc q t) y

lemma shifted (q : ℝ) (x : E) (t : ℝ) (y : I → ℝ) :
    shift M.v (M.point q x t) y = (M.translate q x t y, M.amp t) := by
  ext <;> simp [shift, point, v, translate, Prod.fst_sum, Prod.snd_sum]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] in
lemma inc_pos (hq : 0 < q) {t : ℝ} (ht : q < t) (i : I) :
    0 < M.inc q t i := by
  apply Real.sqrt_pos.mpr
  exact sub_pos.mpr (inv_strictAnti₀ (add_pos (M.pos i) hq) (by linarith))

omit [NormedSpace ℝ E] in
lemma point_cont (hq : 0 < q) (x : E) : ContinuousOn (M.point q x) (Ici q) := by
  intro t ht
  have ht' := (hq.trans_le ht).le
  exact (continuousWithinAt_const.prodMk (M.amp_deriv ht').continuousAt.continuousWithinAt).prodMk
    (continuousWithinAt_pi.mpr fun i =>
      (continuousWithinAt_const.sub (M.r_deriv ht' i).continuousAt.continuousWithinAt).sqrt)

omit [NormedSpace ℝ E] [Fintype I] in
lemma point_limit (q : ℝ) (x : E) :
    Tendsto (M.point q x) atTop (𝓝 ((x, 0), M.amp q)) := by
  refine (tendsto_const_nhds.prodMk_nhds M.amp_zero).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => ?_)
  have h := ((tendsto_const_nhds (x := M.mass i)).add_atTop tendsto_id).inv_tendsto_atTop
  simpa [inc, r, amp] using ((tendsto_const_nhds (x := M.r q i)).sub h).sqrt

lemma point_deriv (hq : 0 < q) (x : E) {t : ℝ} (ht : q < t) :
    HasDerivAt (M.point q x) ((0, M.speed t), M.dinc q t) t := by
  have ht' := (hq.trans ht).le
  refine ((hasDerivAt_const _ _).prodMk (M.amp_deriv ht')).prodMk
    (hasDerivAt_pi.mpr fun i => ?_)
  have h := (Real.sqrt_pos.mp (M.inc_pos hq ht i)).ne'
  simpa only [dinc, inc, neg_neg] using
    ((M.r_deriv ht' i).const_sub (M.r q i)).sqrt h

variable [FiniteDimensional ℝ E] {μ : Measure (I → ℝ)} (h : Standard μ)
  {f : Params E I → ℝ}
include h

theorem propagate (hf : Test f) (hq : 0 < q) (x : E) {t : ℝ} (ht : q < t) :
    HasDerivAt (fun s => avg M.v μ f (M.point q x s))
      (∫ y, M.L f t (M.translate q x t y) ∂μ) t := by
  let a := M.point q x t
  let u : Params E I := (0, M.speed t)
  have hd := ((hf.avg M.v h).diff a).hasFDerivAt.comp_hasDerivAt t (M.point_deriv hq x ht)
  suffices D (u, M.dinc q t) (avg M.v μ f) a =
      ∫ y, M.L f t (M.translate q x t y) ∂μ by
    rw [← this]
    exact hd
  have hsplit (w : I → ℝ) :
      D (u, w) (avg M.v μ f) a =
        D (u, 0) (avg M.v μ f) a + D (0, w) (avg M.v μ f) a := by
    unfold D
    rw [← map_add]
    simp
  have hdinc (i) : M.dinc q t i * M.inc q t i = M.r t i ^ 2 / 2 := by
    have hp := M.inc_pos hq ht i
    unfold dinc
    field_simp
  have hi {g : Params E I → ℝ} (hg : Test g) :
      Integrable (fun y => M.atScale g t (M.translate q x t y)) μ := by
    simpa only [a, M.shifted, atScale] using h.moment _ ((hg.translate M.v).right a)
  have hi' (i : I) (_ : i ∈ Finset.univ) :=
    (hi ((hf.dir (M.v i)).dir (M.v i))).const_mul (M.r t i ^ 2)
  rw [hsplit, avg_spatial M.v h hf, avg_amplitude M.v h hf]
  change _ = ∫ y, M.atScale (D u f) t (M.translate q x t y) +
    (∑ i, M.r t i ^ 2 * M.atScale (D (M.v i) (D (M.v i) f)) t (M.translate q x t y)) / 2 ∂μ
  rw [integral_add (hi (hf.dir u)) ((integrable_finsetSum _ hi').div_const 2),
    integral_div, integral_finsetSum _ hi', Finset.sum_div]
  simp only [a, avg, Split.mean, M.shifted, atScale, integral_const_mul]
  simp only [point, hdinc, div_mul_eq_mul_div]

omit h [FiniteDimensional ℝ E] in
lemma inner_sum (f g : Params E I → ℝ) (t : ℝ) (x : E) :
    ⟪M.G f t x, M.G g t x⟫_ℝ =
      ∑ i, M.r t i ^ 2 * (D (M.v i) f (x,M.amp t) * D (M.v i) g (x,M.amp t)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [G, atScale, Real.inner_apply]
  ring

omit [FiniteDimensional ℝ E] in
lemma propagate_int {g : Params E I → ℝ} (hf : Test f) (hg : Test g)
    (hq : 0 < q) (x : E) :
    IntegrableOn (fun t => ∫ y, ⟪M.G f t (M.translate q x t y),
      M.G g t (M.translate q x t y)⟫_ℝ ∂μ) (Ioi q) := by
  let w := fun i a => D (M.v i) f a * D (M.v i) g a
  have hw (i) : Test (w i) := (hf.dir _).mul (hg.dir _)
  have hi (i) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun t => M.r t i ^ 2 * avg M.v μ (w i) (M.point q x t)) (Ioi q) := by
    have hc := ((hw i).avg M.v h).smooth.continuous
    exact M.r2_int hq i (hc.comp_continuousOn (M.point_cont hq x))
      ((hc.tendsto _).comp (M.point_limit q x))
  refine (integrable_finsetSum _ hi).congr (ae_of_all _ fun t => ?_)
  have hj (i) (_ : i ∈ Finset.univ) := (h.moment _
    (((hw i).translate M.v).right (M.point q x t))).const_mul (M.r t i ^ 2)
  have hsum := integral_finsetSum _ hj
  simp only [M.inner_sum, avg, Split.mean, M.shifted, w, integral_const_mul] at hsum ⊢
  exact hsum.symm

/-- The integral definition of S, including integrability at the fixed graph. -/
theorem third_integral [IsProbabilityMeasure μ] (A : Action E) (hq : 0 < q) (x : E) :
    let k := fun t => ∫ y, ⟪M.G (A.P M μ) t (M.translate q x t y),
      M.G (A.R M μ) t (M.translate q x t y)⟫_ℝ ∂μ
    IntegrableOn k (Ioi q) ∧ M.atScale (A.S M μ) q x = -(∫ t in Ioi q, k t) := by
  intro k
  have hi := M.propagate_int h (A.testP M h) (A.testR M h) hq x
  let F := fun t => avg M.v μ (A.S M μ) (M.point q x t)
  have hc := ((A.testS M h).avg M.v h).smooth.continuous
  have hd (t) (ht : t ∈ Ioi q) : HasDerivAt F (k t) t := by
    have d := M.propagate h (A.testS M h) hq x ht
    simp_rw [A.LS M h (hq.trans ht).le] at d
    exact d
  have he : F q = M.atScale (A.S M μ) q x := by
    have ez (y : I → ℝ) : M.translate q x q y = x := by simp [translate, shift, inc]
    simp [F, avg, Split.mean, M.shifted, ez, atScale]
  have hl : Tendsto F atTop (𝓝 0) := by
    have hz (y : I → ℝ) : A.S M μ (shift M.v ((x, 0), M.amp q) y) = 0 := by
      have ha : shift M.v ((x, 0), M.amp q) y = (shift M.b (x, M.amp q) y, 0) := by
        ext <;> simp [shift, v, Prod.fst_sum, Prod.snd_sum]
      rw [ha]
      exact (A.endpoint M _).2.2.1
    have lim := (hc.tendsto _).comp (M.point_limit q x)
    have hz' : avg M.v μ (A.S M μ) ((x,0),M.amp q) = 0 := by simp [avg, Split.mean, hz]
    rw [hz'] at lim
    exact lim
  have hc' : ContinuousOn F (Ici q) := hc.comp_continuousOn (M.point_cont hq x)
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto (hc' q self_mem_Ici) hd hi hl
  exact ⟨hi, by rw [eq, he, zero_sub, neg_neg]⟩

end Modes
end Ordered.ScaleEvolution
end
