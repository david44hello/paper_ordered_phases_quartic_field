-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionGirsanov

/-! Fixed graph bounds. Compactness controls all polynomial derivatives on
each coordinate ball up to infinite time. No moment or gradient-rate inputs
are used to obtain the local deterministic bracket bounds. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Modes
variable (M : Modes E I) {q : ℝ} {f g : Params E I → ℝ}

lemma scale_smooth (hf : Test f) (hq : 0 < q) :
    ContDiffOn ℝ 2 (fun p : ℝ × E => M.atScale f p.1 p.2) (Ici q ×ˢ univ) := by
  intro p hp
  have ht := (hq.trans_le hp.1).le
  have ha : ContDiffAt ℝ 2 (fun z : ℝ × E => M.amp z.1) p := by
    refine contDiffAt_pi.mpr fun i => ?_
    exact ((contDiffAt_const.add contDiffAt_fst).inv
      (add_pos_of_pos_of_nonneg (M.pos i) ht).ne').sqrt (M.r_pos ht i).ne'
  have hf' : ContDiff ℝ 2 f := hf.smooth.of_le (by simp)
  exact (hf'.contDiffAt.comp p
    (contDiffAt_snd.prodMk ha)).contDiffWithinAt

lemma G_cont (hf : Test f) (hq : 0 < q) :
    ContinuousOn (fun p : ℝ × E => M.G f p.1 p.2) (Ici q ×ˢ univ) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).comp_continuousOn
  intro p hp
  refine continuousWithinAt_pi.mpr fun i => ?_
  exact ((M.r_deriv (hq.trans_le hp.1).le i).continuousAt.comp continuousAt_fst).continuousWithinAt.mul
      ((M.scale_smooth (hf.dir (M.v i)) hq).continuousOn p hp)

/-- Actual gradient in mode coordinates, before applying the resolvent. -/
def grad (f : Params E I → ℝ) (a : Params E I) : Noise I :=
  WithLp.toLp 2 (fun i => D (M.v i) f a)

lemma grad_cont (hf : Test f) : Continuous (M.grad f) :=
  (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).comp (continuous_pi fun i => (hf.dir (M.v i)).smooth.continuous)

lemma G_le {t : ℝ} (ht : 0 < t) (x : E) :
    ‖M.G f t x‖ ^ 2 ≤ ‖M.grad f (x, M.amp t)‖ ^ 2 * (t⁻¹)^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, M.inner_sum,
    PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [grad, Real.inner_apply]
  rw [mul_comm (M.r t i ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (M.r_pos ht.le i).le (M.r_le ht i) 2) (mul_self_nonneg _)

lemma local_energy [FiniteDimensional ℝ E] (hf : Test f) (hq : 0 < q) (n : ℕ) :
    ∃ C : ℝ, ∀ t ≥ q, ∀ x : E, ‖x‖ < n → ‖M.G f t x‖ ^ 2 ≤ C * (t⁻¹)^2 := by
  have hc : ContinuousOn M.amp (Ici q) := fun t ht =>
    (M.amp_deriv (hq.trans_le ht).le).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := bounded_of_limit hc M.amp_zero
  obtain ⟨K,hK⟩ := ((isCompact_closedBall (0:E) (n:ℝ)).prod
    (isCompact_closedBall (0:I → ℝ) B)).exists_bound_of_continuousOn
    (M.grad_cont hf).continuousOn
  refine ⟨K ^ 2, fun t ht x hx => (M.G_le (hq.trans_le ht) x).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (hK (x,M.amp t) ?_) _) (sq_nonneg _)
  exact ⟨by simpa [Metric.mem_closedBall] using hx.le,
    by simpa [Metric.mem_closedBall] using hB t ht⟩

theorem inner_integrable (hf : Test f) (hg : Test g) {X : ℝ → E} {x : E}
    (hc : ContinuousOn X (Ici q)) (hl : Tendsto X atTop (𝓝 x)) (hq : 0 < q) :
    IntegrableOn (fun t => ⟪M.G f t (X t), M.G g t (X t)⟫_ℝ) (Ioi q) := by
  simp_rw [M.inner_sum]
  have ha : ContinuousOn M.amp (Ici q) := fun t ht =>
    (M.amp_deriv (hq.trans_le ht).le).continuousAt.continuousWithinAt
  refine integrable_finsetSum _ fun i _ => ?_
  have h := ((hf.dir (M.v i)).mul (hg.dir (M.v i))).smooth.continuous
  exact M.r2_int hq i (h.comp_continuousOn (hc.prodMk ha))
    ((h.tendsto _).comp (hl.prodMk_nhds M.amp_zero))

theorem bracket (hf : Test f) {X : ℝ → E} {x : E}
    (hc : ContinuousOn X (Ici q)) (hl : Tendsto X atTop (𝓝 x)) (hq : 0 < q) :
    IntegrableOn (fun t => ‖M.G f t (X t)‖ ^ 2) (Ioi q) := by
  simpa only [real_inner_self_eq_norm_sq] using M.inner_integrable hf hf hc hl hq

theorem action_int [FiniteDimensional ℝ E] {μ : Measure (I → ℝ)}
    (h : Standard μ) (A : Action E) {X : ℝ → E} {x : E}
    (hc : ContinuousOn X (Ici q)) (hl : Tendsto X atTop (𝓝 x)) (hq : 0 < q) :
    IntegrableOn (fun t => M.L (A.V M μ) t (X t)) (Ioi q) := by
  have hp := A.testP M h
  refine (((M.bracket hp hc hl hq).div_const 2).add
    (M.inner_integrable hp (A.testR M h) hc hl hq)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (A.evolution M h (hq.trans ht).le _).1.symm

end Modes

end Ordered.ScaleEvolution
end
