-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleAlongProduct

/-! A singular spatial kernel may multiply a convergent random factor. The required second moment bound is uniform in the spatial point. -/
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

theorem Mean.second [IsProbabilityMeasure γ] (hf : Mean μ f) :
    Mean (γ.prod μ) (fun n z => f n z.2) := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨a ∘ Prod.snd,ha.comp measurable_snd,fun n => (hf.meas n).comp measurable_snd,
    fun n => (hf.mem n).comp_measurePreserving measurePreserving_snd,
      hf.limit.comp_measurePreserving measurePreserving_snd,?_⟩
  exact hf.norm.congr' (Eventually.of_forall fun n =>
    (eLpNorm_comp_measurePreserving ((hf.mem n).sub hf.limit).aestronglyMeasurable
      (measurePreserving_snd (μ := γ))).symm)

theorem weighted {F G : ℕ → X → ℝ} (hF : Mean μ F) {y : X → ℝ}
    (hG : Converges μ G y) (hy : Measurable y) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hb : ∀ n, eLpNorm (fun x => F n x * G n x^2) 1 μ ≤ K) :
    Mean μ (fun n x => F n x * G n x) := by
  obtain ⟨c,hc⟩ := hF.bound
  obtain ⟨f,hf,hF⟩ := hF
  have hM := (hF.conv one_ne_zero).mul hG
  have hN : UniformIntegrable (fun n x => F n x * G n x) 1 μ := by
    refine ⟨weighted_ui hF.meas hG.meas (hF.ui le_rfl (by norm_num)) hK hb,?_⟩
    have he : ∀ n, eLpNorm (F n) 1 μ ≤ ENNReal.ofReal c := by
      intro n
      rw [one_norm (memLp_one_iff_integrable.mp (hF.mem n))]
      exact ENNReal.ofReal_le_ofReal (hc n)
    have hp : 0 ≤ (1:ℝ)/2 := by norm_num
    refine lt_of_le_of_lt (iSup_le fun n => (mixed (hF.meas n) (hG.meas n)).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow (he n) hp) (ENNReal.rpow_le_rpow (hb n) hp))) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg hp hK)
  have hv := hN.memLp_of_tendstoInMeasure hM.lim one_ne_zero
  exact ⟨_,hf.mul hy,hM.meas,fun n => hN.memLp one_ne_zero n,hv,
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num)
      (fun n => (hM.meas n).aestronglyMeasurable) hv hN.unifIntegrable hM.lim⟩

theorem Mean.product [IsProbabilityMeasure γ] (hf : Mean μ f)
    {G : ℕ → Ω × X → ℝ} {y : Ω × X → ℝ}
    (hg : Converges (γ.prod μ) G y) (hy : Measurable y) {C : ℝ} (hc : 0 ≤ C)
    (h2 : ∀ n x, Integrable (fun z => G n (z,x)^2) γ ∧
      (∫ z, G n (z,x)^2 ∂γ) ≤ C) :
    Mean (γ.prod μ) (fun n p => f n p.2 * G n p) := by
  obtain ⟨K,hK,hb⟩ := mixed_bound hf hg.meas hc h2
  exact weighted hf.second hg hy hK hb

end Along

end Ordered.ScaleEvolution
end
