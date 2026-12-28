-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsFamilies
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Normalization and choice of the two fine meshes
Last paragraph of
(match:theorem), conditional on convergence of the interacting tests.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set

namespace Ordered.Charts

namespace Strong

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : ℕ → Ω → ℝ} {v : Ω → ℝ}

theorem integral_limit (h : Strong μ 1 u v) :
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) :=
  tendsto_integral_of_L1' v (Eventually.of_forall fun n =>
    memLp_one_iff_integrable.mp (h.mem n)) h.norm

end Strong

/-- Normalization on a coupling of the fixed-ring free theories. The
weights are uniformly integrable. The test may depend on a finite
list of smears, and is only required to be bounded and converge in measure. -/
theorem normalized {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {W F : ℕ → Ω → ℝ} {w f : Ω → ℝ} {B : ℝ}
    (hw : Converges μ W w) (hf : Converges μ F f)
    (hn : ∀ n, Integrable (W n) μ) (hi : Integrable w μ)
    (hui : UnifIntegrable W 1 μ) (hp : 0 < ∫ ω, w ω ∂μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |F n ω| ≤ B) :
    Tendsto (fun n => (∫ ω, F n ω * W n ω ∂μ) / (∫ ω, W n ω ∂μ))
      atTop (𝓝 ((∫ ω, f ω * w ω ∂μ) / (∫ ω, w ω ∂μ))) := by
  have hs : Strong μ 1 W w :=
    ⟨hw.meas, fun n => memLp_one_iff_integrable.mpr (hn n), memLp_one_iff_integrable.mpr hi,
      tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num)
        (fun n => (hw.meas n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hi) hui hw.lim⟩
  exact (hs.weight hf hb).integral_limit.div hs.integral_limit hp.ne'

namespace Physical

/-- With twice as many time as longitude steps we have ε ≤ Rδ. -/
theorem step_condition (P : Physical) {m : ℕ} (hm : 0 < m) :
    P.period / (2 * m : ℕ) ≤ P.R * Latitude.longitude m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp := P.radius_pos
  have h : Real.log 5 ≤ 2 * Real.pi := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5), Real.pi_gt_three]
  unfold period Latitude.longitude
  push_cast
  field_simp
  linarith

/-- Finite lists of normalized test expectations use one common fine mesh.
The longitude and time counts are count(k) and 2 count(k). The chosen
indices k(n) go to infinity and are at least n. -/
theorem diagonal_choice {D : Type*} [Fintype D]
    (T : ℕ → ℕ → ℕ → D → ℝ) (S : ℕ → D → ℝ)
    (hfixed : ∀ n, Tendsto (fun k => T n (count k) (2 * count k)) atTop (𝓝 (S n))) :
    ∃ k : ℕ → ℕ, (∀ n, n ≤ k n) ∧ Tendsto k atTop atTop ∧
      Tendsto (fun n => dist (T n (count (k n)) (2 * count (k n))) (S n)) atTop (𝓝 0) := by
  have hex : ∀ n, ∃ k, n ≤ k ∧
      dist (T n (count k) (2 * count k)) (S n) < 1 / ((n:ℝ)+1) :=
    fun n => ((eventually_ge_atTop n).and
      (Metric.tendsto_nhds.mp (hfixed n) _ (by positivity : 0 < 1 / ((n:ℝ)+1)))).exists
  choose k hk hd using hex
  refine ⟨k,hk,tendsto_atTop_mono hk tendsto_id,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun n => (hd n).le)

/-- Transfer the common simultaneous-mesh limit to the limit obtained
after passing to continuous longitude and time at each fixed ring count. -/
theorem iterated {D : Type*} [Fintype D]
    (T : ℕ → ℕ → ℕ → D → ℝ) (S : ℕ → D → ℝ) (B : D → ℝ)
    (hfixed : ∀ n, Tendsto (fun k => T n (count k) (2 * count k)) atTop (𝓝 (S n)))
    (hcommon : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun n => T n (count (k n)) (2 * count (k n))) atTop (𝓝 B)) :
    Tendsto S atTop (𝓝 B) := by
  obtain ⟨k, -, hk, hd⟩ := diagonal_choice T S hfixed
  exact (hcommon k hk).congr_dist hd

end Physical

end Ordered.Charts
