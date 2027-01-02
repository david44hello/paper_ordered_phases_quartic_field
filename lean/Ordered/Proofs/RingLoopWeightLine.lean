-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWeightSlice

/-! Section 22. The interaction of one half as a single measurable function
of the skeleton of a path. On the line it is the time integral of the
constructed potential, and the limit of the sharp cutoffs in L¹. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.MeridianApprox.FreeIntervals.Flow.Regular
open MeridianDensity MeridianDensity.Rings SlabTransfer Pressure

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Λ} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {P : Rings E} {S : Slice P μ ι} {F : Flow S ν} {V : ℝ → Energy S}

/-- The diagonal profile after a continuous change of the parameter. -/
def along (G : F.Regular V) {s : ℝ → ℝ} (hs : Continuous s) :
    Profile ν (F.density (fun t => V (s t))) where
  measurable := F.density_meas _
  f t := G.f (s t) t
  version t := G.version (s t) t
  continuous := G.continuous.comp (hs.prodMk continuous_id)
  tail a c h p hp ht := by
    have hk := isCompact_Icc (a := a) (b := c) |>.image hs
    obtain ⟨A,hA⟩ := hk.bddBelow
    obtain ⟨B,hB⟩ := hk.bddAbove
    obtain ⟨K,hK,hb⟩ := G.tail A B (c-a) (sub_pos.mpr h) p hp ht
    exact ⟨K,hK,fun t h => hb (s t) ⟨hA (mem_image_of_mem s h),hB (mem_image_of_mem s h)⟩ t⟩

end Ordered.MeridianApprox.FreeIntervals.Flow.Regular
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

variable {n : ℕ} {R b : ℝ}

/-- The cutoff interaction of one half, with the dilation at s t. -/
def halfCut (P : Model n R b) (C : Couplings R) (s : ℝ → ℝ) (l : ℕ) (y : Skeleton) : ℝ :=
  ∫ t in (0:ℝ)..b/2, slice P C l (Couplings.dilation R (s t)) (value y t)

theorem path_measurable {G : ℝ × OU.State → ℝ} (hG : Measurable G) :
    Measurable (fun p : Skeleton × ℝ => G (p.2,value p.1 p.2)) :=
  hG.comp (measurable_snd.prodMk value_measurable)

theorem halfCut_measurable (P : Model n R b) (C : Couplings R) {s : ℝ → ℝ} (hs : Continuous s)
    (h : 0 ≤ b/2) (l : ℕ) : Measurable (halfCut P C s l) :=
  integral_measurable (path_measurable (slice_measurable P C l hs)) h

variable {P : Model n R b} {T : Transform P} {C : Couplings R}
  (Y : letI := rank_ne P.rings; C.Data T.S)

/-- The full interaction of one half. -/
def half (s : ℝ → ℝ) (y : Skeleton) : ℝ :=
  letI := rank_ne P.rings
  ∫ t in (0:ℝ)..b/2, potential (Y.V (s t)) (value y t)

/-- The weight of one half. -/
def halfWeight (s : ℝ → ℝ) (y : Skeleton) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-half Y s y))

variable {s : ℝ → ℝ} (hs : Continuous s)
include hs

theorem half_measurable (h : 0 ≤ b/2) : Measurable (half Y s) := by
  let := rank_ne P.rings
  exact integral_measurable (path_measurable (potential_measurable Y hs)) h

theorem halfWeight_measurable (h : 0 ≤ b/2) : Measurable (halfWeight Y s) :=
  (half_measurable Y hs h).neg.exp.ennreal_ofReal

omit hs in
theorem line_measurable (P : Model n R b) {G : ℝ × OU.State → ℝ} (hG : Measurable G) :
    Measurable (fun p : Ordered.RingModes.Noise.Path × ℝ =>
      G (p.2,value (lineRead P 0 (b/2) p.1) p.2)) :=
  (path_measurable hG).comp (((lineRead_measurable P 0 (b/2)).comp measurable_fst).prodMk
    measurable_snd)

omit hs in
/-- Fubini on the line, which is stationary for the slice law. -/
theorem line_lintegral (P : Model n R b) (h : 0 ≤ b/2) {G : ℝ × OU.State → ℝ} (hG : Measurable G)
    {K : ℝ≥0∞} (hK : ∀ t, ∫⁻ x, ‖G (t,x)‖ₑ ∂OU.μ ≤ K) :
    ∫⁻ ω, (∫⁻ t in Ioc 0 (b/2), ‖G (t,value (lineRead P 0 (b/2) ω) t)‖ₑ)
      ∂Ordered.RingModes.Noise.law ≤ K * ENNReal.ofReal (b/2) := by
  have hm : Measurable (fun p : Ordered.RingModes.Noise.Path × ℝ =>
      ‖G (p.2,value (lineRead P 0 (b/2) p.1) p.2)‖ₑ) := (line_measurable P hG).eNorm
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hb (t : ℝ) (ht : t ∈ Ioc 0 (b/2)) :
      ∫⁻ ω, ‖G (t,value (lineRead P 0 (b/2) ω) t)‖ₑ ∂Ordered.RingModes.Noise.law ≤ K := by
    have hc : clamp 0 (b/2) t = t := by
      rw [clamp,min_eq_right ht.2,max_eq_right ht.1.le]
    have he : (fun ω => ‖G (t,value (lineRead P 0 (b/2) ω) t)‖ₑ)
        =ᵐ[Ordered.RingModes.Noise.law] fun ω => ‖G (t,OU.x (rate P) t ω)‖ₑ := by
      filter_upwards [line_value P h t] with ω hω
      rw [hω,hc]
    rw [lintegral_congr_ae he]
    have hg : Measurable (fun x : OU.State => ‖G (t,x)‖ₑ) :=
      (hG.comp (measurable_const.prodMk measurable_id)).eNorm
    rw [(OU.stationary (rate P) t).lintegral_comp hg]
    exact hK t
  refine (setLIntegral_mono measurable_const hb).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero]

theorem half_bound (h : 0 ≤ b/2) (l : ℕ) {ε : ℝ≥0∞} (hε : ε ≠ ∞)
    (hl : letI := rank_ne P.rings; ∀ t, eLpNorm (fun x => potential (Y.V t) x -
      slice P C l (Couplings.dilation R t) x) 2 OU.μ ≤ ε) :
    eLpNorm (fun ω => halfCut P C s l (lineRead P 0 (b/2) ω) - half Y s (lineRead P 0 (b/2) ω))
      1 Ordered.RingModes.Noise.law ≤ ε * ENNReal.ofReal (b/2) := by
  let := rank_ne P.rings
  obtain ⟨K,hK,hk⟩ := potential_bound Y
  let U := fun p : ℝ × OU.State => potential (Y.V (s p.1)) p.2
  let H := fun p : ℝ × OU.State => potential (Y.V (s p.1)) p.2 -
    slice P C l (Couplings.dilation R (s p.1)) p.2
  have hU : Measurable U := potential_measurable Y hs
  have hH : Measurable H := hU.sub (slice_measurable P C l hs)
  have fibre {G : ℝ × OU.State → ℝ} (hG : Measurable G) (t : ℝ) :
      Measurable (fun x => G (t,x)) := hG.comp (measurable_const.prodMk measurable_id)
  have h₁ := line_lintegral P h hU (K := K) fun t => by
    have he := eLpNorm_le_eLpNorm_of_exponent_le (μ := OU.μ) one_le_two (f := fun x => U (t,x))
    rw [eLpNorm_one_eq_lintegral_enorm (fibre hU t).aestronglyMeasurable] at he
    exact he.trans (hk (s t))
  have h₂ := line_lintegral P h hH (K := ε) fun t => by
    have he := eLpNorm_le_eLpNorm_of_exponent_le (μ := OU.μ) one_le_two (f := fun x => H (t,x))
    rw [eLpNorm_one_eq_lintegral_enorm (fibre hH t).aestronglyMeasurable] at he
    exact he.trans (hl (s t))
  have hL := lineRead_measurable P 0 (b/2)
  have hq : Measurable (fun ω => halfCut P C s l (lineRead P 0 (b/2) ω) -
      half Y s (lineRead P 0 (b/2) ω)) :=
    ((halfCut_measurable P C hs h l).comp hL).sub ((half_measurable Y hs h).comp hL)
  rw [eLpNorm_one_eq_lintegral_enorm hq.aestronglyMeasurable]
  refine le_trans (lintegral_mono_ae ?_) h₂
  have finite {G : ℝ × OU.State → ℝ} (hG : Measurable G) {A : ℝ≥0∞} (hA : A ≠ ∞)
      (hb : ∫⁻ ω, (∫⁻ t in Ioc 0 (b/2), ‖G (t,value (lineRead P 0 (b/2) ω) t)‖ₑ)
        ∂Ordered.RingModes.Noise.law ≤ A * ENNReal.ofReal (b/2)) :
      ∀ᵐ ω ∂Ordered.RingModes.Noise.law,
        IntegrableOn (fun t => G (t,value (lineRead P 0 (b/2) ω) t)) (Ioc 0 (b/2)) := by
    have hm : Measurable (fun ω => ∫⁻ t in Ioc 0 (b/2),
        ‖G (t,value (lineRead P 0 (b/2) ω) t)‖ₑ) := (line_measurable P hG).eNorm.lintegral_prod_right'
    filter_upwards [ae_lt_top hm (ne_top_of_le_ne_top (by finiteness) hb)] with ω hω
    exact ⟨((line_measurable P hG).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,hω⟩
  filter_upwards [finite hU hK h₁,finite hH hε h₂] with ω hu hh
  have he : halfCut P C s l (lineRead P 0 (b/2) ω) - half Y s (lineRead P 0 (b/2) ω) =
      -∫ t in Ioc 0 (b/2), H (t,value (lineRead P 0 (b/2) ω) t) := by
    have hq : IntegrableOn (fun t => slice P C l (Couplings.dilation R (s t))
        (value (lineRead P 0 (b/2) ω) t)) (Ioc 0 (b/2)) := by
      refine (hu.sub hh).congr (ae_of_all _ fun t => ?_)
      exact sub_sub_cancel _ _
    rw [halfCut,half,intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
      integral_sub hu hq,neg_sub]
  rw [he,enorm_neg]
  exact enorm_integral_le_lintegral_enorm _

/-- Along one subsequence the cutoffs of a half converge for almost every
skeleton of the line. -/
theorem half_subsequence (hY : Sharp P Y) (h : 0 < b/2) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ y ∂Ordered.RingModes.Noise.law.map (lineRead P 0 (b/2)),
        Tendsto (fun j => halfCut P C s (k j) y) atTop (𝓝 (half Y s y)) := by
  let := rank_ne P.rings
  have hL := lineRead_measurable P 0 (b/2)
  have hc := halfCut_measurable P C hs h.le
  have hf := half_measurable Y hs h.le
  suffices hm : TendstoInMeasure (Ordered.RingModes.Noise.law.map (lineRead P 0 (b/2)))
      (halfCut P C s) atTop (half Y s) from hm.exists_seq_tendsto_ae
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hb : ENNReal.ofReal (b/2) ≠ 0 := (ENNReal.ofReal_pos.mpr h).ne'
  let δ := min 1 (ε / ENNReal.ofReal (b/2))
  have hd : 0 < δ := lt_min one_pos (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)
  filter_upwards [sharp_uniform Y hY hd] with l hl
  rw [eLpNorm_map_measure ((hc l).sub hf).aestronglyMeasurable hL.aemeasurable]
  refine (half_bound Y hs h.le l (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)) hl).trans ?_
  exact (mul_le_mul' (min_le_right _ _) le_rfl).trans_eq
    (ENNReal.div_mul_cancel hb ENNReal.ofReal_ne_top)

omit hs in
theorem density_eq (T : Transform P) (V : letI := rank_ne P.rings; ℝ → Energy T.S) (t : ℝ)
    (ω : Ordered.RingModes.Noise.Path) : letI := rank_ne P.rings
    T.F.density V t ω = potential (V t) (OU.x (rate P) t ω) := rfl

/-- On the line the half interaction is the integral in L¹. -/
theorem half_line (h : 0 < b/2) (D : letI := rank_ne P.rings
      FreeIntervals.Profile Ordered.RingModes.Noise.law (T.F.density (fun t => Y.V (s t)))) :
    half Y s ∘ lineRead P 0 (b/2) =ᵐ[Ordered.RingModes.Noise.law] D.integral 0 (b/2) := by
  let := rank_ne P.rings
  let G := fun p : ℝ × OU.State => potential (Y.V (s p.1)) p.2
  have hF : Measurable (fun p : Ordered.RingModes.Noise.Path × ℝ =>
      G (p.2,value (lineRead P 0 (b/2) p.1) p.2)) :=
    line_measurable P (potential_measurable Y hs)
  refine (integral_version D.continuous hF h.le fun t ht => ?_).symm
  have hc : clamp 0 (b/2) t = t := by
    rw [clamp,min_eq_right ht.2,max_eq_right ht.1]
  filter_upwards [D.version t,line_value P h.le t] with ω hω hv
  rw [hω,density_eq]
  change _ = potential (Y.V (s t)) (value (lineRead P 0 (b/2) ω) t)
  rw [hv,hc]

theorem halfWeight_line (h : 0 < b/2) (D : letI := rank_ne P.rings
      FreeIntervals.Profile Ordered.RingModes.Noise.law (T.F.density (fun t => Y.V (s t)))) :
    halfWeight Y s ∘ lineRead P 0 (b/2) =ᵐ[Ordered.RingModes.Noise.law]
      fun ω => ENNReal.ofReal (D.weight 0 (b/2) ω) := by
  filter_upwards [half_line Y hs h D] with ω hω
  exact congrArg (fun r => ENNReal.ofReal (Real.exp (-r))) hω

/-- The regular profile of the potentials after a change of the parameter. -/
def along : letI := rank_ne P.rings
    FreeIntervals.Profile Ordered.RingModes.Noise.law (T.F.density (fun t => Y.V (s t))) :=
  letI := rank_ne P.rings
  (Y.mixture.regular T.F).along hs

theorem halfWeight_finite (h : 0 < b/2) :
    ∫⁻ ω, halfWeight Y s (lineRead P 0 (b/2) ω) ∂Ordered.RingModes.Noise.law ≠ ∞ := by
  let := rank_ne P.rings
  let D := along Y hs
  have hi := (D.mem_weight h le_rfl (by norm_num)).integrable le_rfl
  have he : ∫⁻ ω, halfWeight Y s (lineRead P 0 (b/2) ω) ∂Ordered.RingModes.Noise.law =
      ∫⁻ ω, ENNReal.ofReal (D.weight 0 (b/2) ω) ∂Ordered.RingModes.Noise.law :=
    lintegral_congr_ae (halfWeight_line Y hs h D)
  rw [he,← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

end Ordered.RingLoop
end
