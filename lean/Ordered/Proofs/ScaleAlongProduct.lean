-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAlongWeighted

/-! Multiply an L¹-convergent spatial kernel by a random quantity with uniformly bounded second moments at each point. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts
namespace Along
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f g : ℕ → X → ℝ}

theorem Mean.bound (hf : Mean μ f) :
    ∃ C : ℝ, ∀ n, (∫ x, ‖f n x‖ ∂μ) ≤ C := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨c,hc⟩ := hf.one_integral.bddAbove_range
  have hi := memLp_one_iff_integrable.mp hf.limit
  refine ⟨c + ∫ x, ‖a x‖ ∂μ,fun n => ?_⟩
  have hn := memLp_one_iff_integrable.mp (hf.mem n)
  have hb := hc (Set.mem_range_self n)
  refine le_trans ?_ (add_le_add hb le_rfl)
  erw [← integral_add (hn.sub hi).norm hi.norm]
  exact integral_mono hn.norm ((hn.sub hi).norm.add hi.norm) fun x => norm_le_norm_sub_add _ _

lemma one_norm {u : X → ℝ} (hi : Integrable u μ) :
    eLpNorm u 1 μ = ENNReal.ofReal (∫ x, ‖u x‖ ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,ENNReal.ofReal_toReal]
  exact hi.hasFiniteIntegral.ne

theorem mixed_bound (hf : Mean μ f) {g : ℕ → Ω × X → ℝ}
    (hg : ∀ n, Measurable (g n)) {C : ℝ} (hc : 0 ≤ C)
    (h2 : ∀ n x, Integrable (fun z => g n (z,x)^2) γ ∧
      (∫ z, g n (z,x)^2 ∂γ) ≤ C) [IsFiniteMeasure γ] :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ n, eLpNorm (fun p => f n p.2 * g n p^2) 1 (γ.prod μ) ≤ K := by
  obtain ⟨c,hc'⟩ := hf.bound
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨ENNReal.ofReal (c*C),ENNReal.ofReal_ne_top,fun n => ?_⟩
  have hi := memLp_one_iff_integrable.mp (hf.mem n)
  let u (p : Ω × X) := f n p.2 * g n p^2
  have hu : Measurable u := ((hf.meas n).comp measurable_snd).mul ((hg n).pow_const 2)
  have hj (x : X) : Integrable (fun z => u (z,x)) γ := (h2 n x).1.const_mul (f n x)
  have hh (x : X) : 0 ≤ ∫ z, ‖u (z,x)‖ ∂γ := integral_nonneg fun _ => norm_nonneg _
  have hb (x : X) : (∫ z, ‖u (z,x)‖ ∂γ) ≤ ‖f n x‖*C := by
    simp only [u,norm_mul,Real.norm_of_nonneg (sq_nonneg _),integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h2 n x).2 (norm_nonneg _)
  have hv : Integrable (fun x => ∫ z, ‖u (z,x)‖ ∂γ) μ := by
    refine (hi.norm.mul_const C).mono' hu.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hh x)]
    exact hb x
  have hI := (integrable_prod_iff' (μ := γ) (ν := μ) hu.aestronglyMeasurable).mpr
    ⟨ae_of_all _ hj,hv⟩
  rw [one_norm hI,integral_prod_symm _ hI.norm]
  refine ENNReal.ofReal_le_ofReal ((integral_mono hv (hi.norm.mul_const C) hb).trans ?_)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hc' n) hc

end Along

end Ordered.ScaleEvolution
end
