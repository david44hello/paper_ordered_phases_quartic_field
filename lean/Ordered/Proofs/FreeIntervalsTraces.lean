-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsVersions

/-! §23. Positive, continuous reference traces defined on the ordinary
reflected bridges. Identification with a separately constructed periodic
model is not required to form this instance of the pressure input. -/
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

namespace Flow
variable {F : Flow S ν} {V : ℝ → Energy S} {a b : ℝ}

theorem reflected_pos (F : Flow S ν) (D : Profile ν (F.density V)) (h : a < b) :
    0 < F.reflectedPartition D h := by
  rw [F.reflected_eq]
  by_contra! hn
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (F.kernel_mem D h).integrable_sq).mp
    (le_antisymm hn (integral_nonneg fun _ => sq_nonneg _))
  have hz : (fun p => ENNReal.ofReal ((F.law h).kernel (D.exactWeight h) p)) =ᵐ[μ.prod μ] 0 := by
    filter_upwards [he] with p hp
    have hp' : (F.law h).kernel (D.exactWeight h) p = 0 := by
      change (F.law h).kernel (D.exactWeight h) p ^ 2 = 0 at hp
      simpa using hp
    simp [hp']
  have hzero : (F.law h).endpoints (D.exactWeight h) univ = 0 := by
    rw [(F.law h).law,SlabTransfer.density,withDensity_congr_ae hz]
    simp
  have hp : 0 < ∫ ω, (D.exactWeight h).W ω ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (f := (D.exactWeight h).W)
      (fun _ => (Real.exp_pos _).le) (D.exactWeight h).int).mpr
    have hall : Function.support (D.exactWeight h).W = univ :=
      eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
    rw [hall,measure_univ]
    exact zero_lt_one
  rw [Law.endpoints,Measure.map_apply (F.law h).meas MeasurableSet.univ,
    preimage_univ,Weight.weighted,withDensity_apply _ .univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (D.exactWeight h).int (D.exactWeight h).nonneg] at hzero
  exact (ENNReal.ofReal_pos.mpr hp).ne' hzero

section
variable {X : Type} [MeasurableSpace X] {ρ : Measure X}

theorem norm_sq {f : X → ℝ} (hf : MemLp f 2 ρ) :
    ‖hf.toLp f‖^2 = ∫ x, f x ^ 2 ∂ρ := by
  have he := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (hf.toLp f)
  rw [L2.inner_def] at he
  refine he.symm.trans (integral_congr_ae ?_)
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx,pow_two]

theorem dist_size {f g : X × X → ℝ} {ρ : Measure X} [IsProbabilityMeasure ρ]
    (hf : MemLp f 2 (ρ.prod ρ)) (hg : MemLp g 2 (ρ.prod ρ)) :
    dist (hf.toLp f) (hg.toLp g) = HS.size ρ (f-g) := by
  rw [dist_eq_norm,← MemLp.toLp_sub,HS.size,← norm_sq (hf.sub hg),Real.sqrt_sq (norm_nonneg _)]

end

namespace Regular
variable (G : F.Regular V)

omit [IsProbabilityMeasure μ] in
theorem frozen_limits (h : a < b) {t : ℕ → ℝ} {s : ℝ} (ht : Tendsto t atTop (𝓝 s))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : p ≠ ∞) :
    Tendsto (fun n => eLpNorm ((G.frozen (t n)).weight a b - (G.frozen s).weight a b) p ν)
      atTop (𝓝 0) := by
  have hc : Continuous (fun u => (G.frozen u).integral a b) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' G.continuous a b
  have hm := tendstoInMeasure_of_tendsto_Lp ((hc.tendsto s).comp ht)
  have hi : TendstoInMeasure ν (fun n => (G.frozen (t n)).weight a b) atTop
      ((G.frozen s).weight a b) :=
    exp_neg_tendsto (fun _ => (Lp.stronglyMeasurable _).measurable) hm
  obtain ⟨x,hx⟩ := ht.bddBelow_range
  obtain ⟨y,hy⟩ := ht.bddAbove_range
  have hq : p < p+1 := ENNReal.lt_add_right hf one_ne_zero
  obtain ⟨C,hC,hb⟩ := G.tail x y (b-a) (sub_pos.mpr h) _ (hp.trans hq.le) (by finiteness)
  have hu (n) : eLpNorm ((G.frozen (t n)).weight a b) (p+1) ν ≤ C := by
    have htn : t n ∈ Icc x y := ⟨hx (mem_range_self n),hy (mem_range_self n)⟩
    exact eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun m =>
      jensen h m (hp.trans hq.le) (G.frozen (t n)).measurable
        (fun u _ => hb (t n) htn u)) ((G.frozen (t n)).inMeasure h)
      (fun m => ((G.frozen (t n)).approxWeight h m).meas.aestronglyMeasurable)
  have hm' (n) : AEStronglyMeasurable ((G.frozen (t n)).weight a b) ν :=
    ((G.frozen (t n)).exactWeight h).meas.aestronglyMeasurable
  exact tendsto_Lp_finite_of_tendstoInMeasure hp hf hm' ((G.frozen s).mem_weight h hp hf)
    (uniform_of_bound hp hq (by finiteness) hC hm' hu).unifIntegrable hi

theorem continuous_partition (h : a < b) :
    Continuous (fun t => F.reflectedPartition (G.frozen t) h) := by
  let f (s : ℝ) := (F.kernel_mem (G.frozen s) h).toLp _
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro s
    apply tendsto_nhds_iff_seq_tendsto.mpr
    intro t ht
    have hs := (F.law h).convergence ((G.frozen s).exactWeight h) (conjugate h)
      (F.free_moment h) ((G.frozen s).mem_weight h (one_le h) ENNReal.ofReal_ne_top)
      (fun i => (G.frozen (t i)).exactWeight h)
      (fun i => (G.frozen (t i)).mem_weight h (one_le h) ENNReal.ofReal_ne_top)
      (G.frozen_limits h ht (one_le h) ENNReal.ofReal_ne_top)
    rw [tendsto_iff_dist_tendsto_zero]
    exact hs.1.congr fun i => (dist_size (F.kernel_mem (G.frozen (t i)) h)
      (F.kernel_mem (G.frozen s) h)).symm
  have he (t : ℝ) : F.reflectedPartition (G.frozen t) h = ‖f t‖^2 :=
    (F.reflected_eq _ _).trans (norm_sq (F.kernel_mem (G.frozen t) h)).symm
  simp_rw [he]
  exact hc.norm.pow 2

variable {R : ℝ}

def frozenTrace (h : a < b) (R α : ℝ) :=
  F.reflectedPartition (G.frozen (R * Real.log α)) h

theorem continuous_trace (h : a < b) (R : ℝ) : ContinuousOn (G.frozenTrace h R) (Icc 1 5) := by
  apply (G.continuous_partition h).comp_continuousOn
  exact continuousOn_const.mul (Real.continuousOn_log.mono fun x hx =>
    (zero_lt_one.trans_le hx.1).ne')

def traces (hR : 0 < R) : Traces where
  short := G.frozenTrace (half_pos (halfTime_pos hR)) R
  full := G.frozenTrace (halfTime_pos hR) R
  loop := F.reflectedPartition G.profile (halfTime_pos hR)
  short_pos _ _ := F.reflected_pos _ _
  full_pos _ _ := F.reflected_pos _ _
  loop_pos := F.reflected_pos _ _
  short_cont := G.continuous_trace _ _
  full_cont := G.continuous_trace _ _

theorem scalars (hR : 0 < R) : G.Scalars (G.traces hR) hR := by
  apply G.of_partitions hR rfl
  intro a _
  change _ = G.frozenTrace _ R (rise R a)
  rw [frozenTrace,rise,Real.log_exp,mul_div_cancel₀ _ hR.ne']

end Regular
end Flow

namespace OU.Transform
variable [NeZero (Module.finrank ℂ E)] {e : OrthonormalBasis (Index E) ℂ E}
  (T : Transform P e) {R : ℝ} {C : Couplings R} (Y : C.Data T.S)

def traceInput (hR : P.radius = R) (svd : RealSVD OU.μ) :
    LoopInput (H OU.μ) R ((Y.mixture.regular T.F).traces (hR ▸ P.positive)) (rotateOp T.J) :=
  T.physical Y hR svd ((Y.mixture.regular T.F).scalars _)

end OU.Transform

end Ordered.MeridianApprox.FreeIntervals
end
