-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsProducts
public import Ordered.Proofs.FreeIntervalsContinuity

/-! §22. The path weight tends to one in L¹ at the origin. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

namespace Profile
variable {V : ℝ → Λ → ℝ} (D : Profile ν V)

theorem near_bound : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ t ∈ Ioc (0:ℝ) 1, eLpNorm (D.weight 0 t) 2 ν ≤ C := by
  obtain ⟨C,hC,hb⟩ := D.tail 0 1 zero_lt_one 2 one_le_two (by norm_num)
  let K := eLpNorm (fun _ => (1:ℝ)) 2 ν
  have hK : K ≠ ∞ := (memLp_const (1:ℝ)).eLpNorm_lt_top.ne
  refine ⟨K+C,by finiteness,?_⟩
  intro t ht
  refine eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun m =>
    jensen ht.1 m one_le_two D.measurable ?_) (D.inMeasure ht.1)
    (fun i => (action_meas D.measurable _ _ _).neg.exp.aestronglyMeasurable)
  intro s hs
  have hms := D.measurable s
  have he := hb s ⟨hs.1,hs.2.trans ht.2⟩
  refine le_trans ?_ ((eLpNorm_add_le one_le_two).trans (add_le_add (le_refl K) he))
  apply eLpNorm_mono_real (measurable_const.mul hms).exp.aestronglyMeasurable
  intro x
  change ‖Real.exp (-(t-0) * V s x)‖ ≤ 1 + Real.exp (-(1-0) * V s x)
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 (V s x) with h|h
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [ht.1]) h)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith [ht.2]) h)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem origin :
    Tendsto (fun t => ∫ x, |D.weight 0 t x - 1| ∂ν) (𝓝[>] 0) (𝓝 0) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro t ht
  have he : ∀ᶠ i in atTop, t i ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [ht.eventually self_mem_nhdsWithin,
      (ht.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)]
      with i h h' using ⟨h,h'.le⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 he
  let s := fun i => t (i+n)
  have hs : Tendsto s atTop (𝓝 0) :=
    (ht.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat n)
  have hc : Continuous (D.integral 0) :=
    intervalIntegral.continuous_primitive (fun a b => D.continuous.intervalIntegrable a b) 0
  have h₀ : D.integral 0 0 = 0 := by simp [integral]
  have hm : TendstoInMeasure ν (fun i => ⇑(D.integral 0 (s i))) atTop (fun _ => 0) := by
    have hh := tendstoInMeasure_of_tendsto_Lp ((hc.tendsto 0).comp hs)
    rw [h₀] at hh
    exact hh.congr_right (Lp.coeFn_zero _ _ _)
  have hw : TendstoInMeasure ν (fun i => D.weight 0 (s i)) atTop (fun _ => 1) := by
    simpa only [neg_zero,Real.exp_zero] using!
      (exp_neg_tendsto (fun i => (Lp.stronglyMeasurable _).measurable) hm)
  obtain ⟨C,hC,hb⟩ := D.near_bound
  have ha (i) : AEStronglyMeasurable (D.weight 0 (s i)) ν :=
    (Lp.stronglyMeasurable _).measurable.neg.exp.aestronglyMeasurable
  have hh := uniform_of_bound (p := 1) (q := 2) le_rfl (by norm_num) (by norm_num)
    hC ha (fun i => hb _ (hn (i+n) (Nat.le_add_left _ _)))
  have hx := tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num) ha
    (memLp_const (1:ℝ)) hh.unifIntegrable hw
  apply (tendsto_add_atTop_iff_nat n).mp
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  rw [ENNReal.toReal_zero] at ht'
  refine ht'.congr fun i => ?_
  change (eLpNorm (D.weight 0 (s i) - fun _ => (1:ℝ)) 1 ν).toReal =
    ∫ x, |D.weight 0 (s i) x - 1| ∂ν
  have hf := (ha i).sub (aestronglyMeasurable_const (b := (1:ℝ)))
  rw [eLpNorm_one_eq_lintegral_eNorm hf,← integral_norm_eq_lintegral_eNorm hf]
  simp only [Pi.sub_apply,Real.norm_eq_abs]

end Profile

namespace Flow
variable (F : Flow S ν) {V : ℝ → Energy S} (D : Profile ν (F.density V))

theorem free_corr (u : H μ) :
    Tendsto (fun t => ∫ ω, Strong.corr (F.pair 0 t) u ω ∂ν) (𝓝[>] 0)
      (𝓝 ((‖u‖^2 : ℝ) : ℂ)) := by
  have ht := ((continuous_const : Continuous (fun _ : ℝ => F.pull 0 u)).inner
    (𝕜 := ℂ) (F.continuous_pull u)).tendsto 0
  rw [(F.pull 0).inner_map_map,inner_self_eq_norm_sq_to_K] at ht
  rw [Complex.ofReal_pow]
  refine (ht.mono_left nhdsWithin_le_nhds).congr fun t => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.pull_ae 0 u,F.pull_ae t u] with x hx hy
  rw [hx,hy,RCLike.inner_apply']
  rfl

theorem weak (u : H μ) (hu : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖u x‖ ≤ C) :
    Tendsto (fun t => (⟪u,F.U D 0 t u⟫_ℂ).re) (𝓝[>] 0) (𝓝 (‖u‖^2)) := by
  obtain ⟨C,hC⟩ := hu
  have he : Tendsto (fun t => ⟪u,F.U D 0 t u⟫_ℂ - ∫ ω, Strong.corr (F.pair 0 t) u ω ∂ν)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := D.origin.mul_const (C^2)
    rw [zero_mul] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : 0 < t := ht
    rw [F.matrix D h]
    exact Strong.weak_error (F.law h) (D.exactWeight h) hC
  simpa only [sub_add_cancel,zero_add,RCLike.ofReal_re] using! (he.add (F.free_corr u)).re

end Flow

end Ordered.MeridianApprox.FreeIntervals
end
