-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopFrame
public import Ordered.Proofs.RingLoopGlueEnds
public import Ordered.Proofs.RingLoopGlueSew

/-! Section 22, sewing. Given its values at times 0 and b/2, the two halves
of the free loop are independent copies of the line on that interval. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

variable {n : ℕ} {R b : ℝ} {P : Model n R b}

/-- A density for the two end slices of the line on [0,b/2], weighted by f. -/
def Ends (P : Model n R b) (f : Skeleton → ℝ≥0∞) (k : OU.State × OU.State → ℝ≥0∞) : Prop :=
  Measurable k ∧
    (Ordered.RingModes.Noise.law.withDensity (f ∘ lineRead P 0 (b/2))).map
      (fun ω => (OU.x (rate P) 0 ω,OU.x (rate P) (b/2) ω)) = (OU.μ.prod OU.μ).withDensity k

/-! Both paths are the same function of their ends and a bridge. -/

/-- Nominal time of a skeleton label on the half period. -/
def cutTime (b : ℝ) (p : ℚ × ℕ) : ℝ := clamp 0 (b/2) p.1

theorem cutTime_mem (P : Model n R b) (p : ℚ × ℕ) : cutTime b p ∈ Icc 0 (b/2) :=
  ⟨le_max_left _ _,max_le (half_period P).le (min_le_left _ _)⟩

/-- Interpolate the ends and add the bridge. -/
def rebuild (P : Model n R b) (x : OU.State × OU.State) (y : Skeleton) : Skeleton := fun p =>
  Cut.left ((rate P).ω p.2) (b/2) (cutTime b p) * x.1 p.2 +
    Cut.right ((rate P).ω p.2) (b/2) (cutTime b p) * x.2 p.2 + y p

theorem rebuild_meas (P : Model n R b) : Measurable (Function.uncurry (rebuild P)) := by
  refine Measurable.of_eval fun p => ?_
  unfold Function.uncurry rebuild
  fun_prop

def lineBridge (P : Model n R b) (ω : Ordered.RingModes.Noise.Path) : Skeleton := fun p =>
  Cut.bridge (OU.coord (rate P)) (rate P).ω (b/2) Prod.snd (cutTime b) (cutTime b) p ω

def outBridge (Z : Oscillators P (1*b)) (z : Z.Ω) : Skeleton := fun p =>
  Cut.bridge (fun t i z => loopState Z z t i) (rate P).ω (b/2) Prod.snd (cutTime b) (cutTime b) p z

def inBridge (Z : Oscillators P (1*b)) (z : Z.Ω) : Skeleton := fun p =>
  Cut.bridge (fun t i z => loopState Z z t i) (rate P).ω (b/2) Prod.snd (cutTime b)
    (fun p => 2*(b/2) - cutTime b p) p z

theorem line_rebuild (P : Model n R b) (ω : Ordered.RingModes.Noise.Path) :
    lineRead P 0 (b/2) ω = rebuild P (lineEnds P ω) (lineBridge P ω) := by
  funext p
  simp only [lineRead,rebuild,lineEnds,lineBridge,Cut.bridge,OU.x,cutTime]
  ring

theorem outward_rebuild (Z : Oscillators P (1*b)) (z : Z.Ω) :
    outward Z z = rebuild P (loopEnds Z z) (outBridge Z z) := by
  funext p
  simp only [outward,rebuild,loopEnds,outBridge,Cut.bridge,cutTime]
  ring

theorem inward_rebuild (Z : Oscillators P (1*b)) (z : Z.Ω) :
    inward Z z = rebuild P (loopEnds Z z) (inBridge Z z) := by
  funext p
  simp only [inward,rebuild,loopEnds,inBridge,Cut.bridge,cutTime,mul_div_cancel₀ b two_ne_zero]
  ring

theorem lineBridge_meas (P : Model n R b) : Measurable (lineBridge P) :=
  Measurable.of_eval fun p => (line_free P).bridge_meas p
theorem outBridge_meas (Z : Oscillators P (1*b)) : Measurable (outBridge Z) :=
  Measurable.of_eval fun p => (loop_free Z).bridge_meas p
theorem inBridge_meas (Z : Oscillators P (1*b)) : Measurable (inBridge Z) :=
  Measurable.of_eval fun p => (loop_free Z).bridge_meas p

private def pairing (v : ℕ ⊕ ℕ → ℝ) : OU.State × OU.State :=
  (fun i => v (.inl i),fun i => v (.inr i))

private theorem pairing_meas : Measurable pairing := by
  unfold pairing
  fun_prop

theorem line_split (P : Model n R b) :
    ProbabilityTheory.IndepFun (lineEnds P) (lineBridge P) Ordered.RingModes.Noise.law :=
  ((line_free P).split (Cut.line_regress (rate_pos P) (half_period P))
    (Cut.forward (σ := Prod.snd) _ (cutTime_mem P))).comp pairing_meas measurable_id

theorem loop_split (Z : Oscillators P (1*b)) :
    ProbabilityTheory.IndepFun (loopEnds Z) (fun z => (outBridge Z z,inBridge Z z)) Z.μ :=
  ((loop_free Z).split_two (Cut.ring_regress (rate_pos P) (half_period P))
    (Cut.forward (σ := Prod.snd) _ (cutTime_mem P))
    (Cut.backward (cutTime_mem P))).comp pairing_meas measurable_id

theorem bridges_separate (Z : Oscillators P (1*b)) :
    ProbabilityTheory.IndepFun (outBridge Z) (inBridge Z) Z.μ :=
  Cut.loop_separate (rate_pos P) (loop_free Z) (cutTime_mem P)

theorem outBridge_law (Z : Oscillators P (1*b)) :
    Z.μ.map (outBridge Z) = Ordered.RingModes.Noise.law.map (lineBridge P) :=
  Cut.outward_law (rate_pos P) (line_free P) (loop_free Z) (cutTime_mem P)

theorem inBridge_law (Z : Oscillators P (1*b)) :
    Z.μ.map (inBridge Z) = Ordered.RingModes.Noise.law.map (lineBridge P) :=
  Cut.inward_law (rate_pos P) (line_free P) (loop_free Z) (cutTime_mem P)

/-- The free density of the line at the two ends. -/
def lineDensity (P : Model n R b) : OU.State × OU.State → ℝ≥0∞ :=
  (Ordered.RingModes.Noise.law.map (lineEnds P)).rnDeriv (OU.μ.prod OU.μ)

/-- Average of a path weight over the bridge of the line. -/
def bridgeMean (P : Model n R b) (f : Skeleton → ℝ≥0∞) : OU.State × OU.State → ℝ≥0∞ :=
  Cut.average (Ordered.RingModes.Noise.law.map (lineBridge P)) (rebuild P) f

theorem bridgeMean_meas (P : Model n R b) {f : Skeleton → ℝ≥0∞} (hf : Measurable f) :
    Measurable (bridgeMean P f) := Cut.average_meas (rebuild_meas P) hf

/-- A weighted end density is the free one times the bridge average. -/
theorem Ends.eq {f : Skeleton → ℝ≥0∞} {k : OU.State × OU.State → ℝ≥0∞}
    (hf : Measurable f) (hk : Ends P f k) :
    k =ᵐ[OU.μ.prod OU.μ] lineDensity P * bridgeMean P f := by
  have hd : Measurable (lineDensity P) := Measure.measurable_rnDeriv _ _
  have h := Cut.weighted_ends (μ := Ordered.RingModes.Noise.law) (A := rebuild P)
    (lineEnds_meas P) (lineBridge_meas P) (line_split P) (rebuild_meas P) hf
  simp only [← line_rebuild] at h
  have he : Ordered.RingModes.Noise.law.map (lineEnds P) =
      (OU.μ.prod OU.μ).withDensity (lineDensity P) :=
    (Measure.withDensity_rnDeriv_eq _ _ line_density).symm
  rw [he,← withDensity_mul _ hd (Cut.average_meas (rebuild_meas P) hf)] at h
  exact (withDensity_eq_iff_of_sigmaFinite hk.1.aemeasurable
    (hd.mul (bridgeMean_meas P hf)).aemeasurable).mp (hk.2.symm.trans h)

/-- The free loop, cut at 0 and b/2, with its normalization. -/
theorem glue (Z : Oscillators P (1*b)) {f g : Skeleton → ℝ≥0∞} {k q : OU.State × OU.State → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hf' : ∫⁻ ω, f (lineRead P 0 (b/2) ω) ∂Ordered.RingModes.Noise.law ≠ ∞)
    (hg' : ∫⁻ ω, g (lineRead P 0 (b/2) ω) ∂Ordered.RingModes.Noise.law ≠ ∞)
    (hk : Ends P f k) (hq : Ends P g q) :
    ENNReal.ofReal (freeProduct P.M.band b) * ∫⁻ z, f (outward Z z) * g (inward Z z) ∂Z.μ =
      ∫⁻ p, k p * q p ∂OU.μ.prod OU.μ := by
  have h := Cut.two_halves (μ := Z.μ) (A := rebuild P) (loopEnds_meas Z) (outBridge_meas Z)
    (inBridge_meas Z) (loop_split Z) (bridges_separate Z) (rebuild_meas P) hf hg
  simp only [← outward_rebuild,← inward_rebuild,outBridge_law,inBridge_law] at h
  have hm : Measurable (fun x => bridgeMean P f x * bridgeMean P g x) :=
    (bridgeMean_meas P hf).mul (bridgeMean_meas P hg)
  obtain ⟨hac,hd⟩ := loop_density Z
  have hr := Measure.measurable_rnDeriv (Z.μ.map (loopEnds Z)) (OU.μ.prod OU.μ)
  rw [h]
  change _ * (∫⁻ x, bridgeMean P f x * bridgeMean P g x ∂Z.μ.map (loopEnds Z)) = _
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  rw [lintegral_withDensity_eq_lintegral_mul _ hr hm,← lintegral_const_mul _ (hr.mul hm)]
  refine lintegral_congr_ae ?_
  filter_upwards [hd,hk.eq hf,hq.eq hg] with p h₁ h₂ h₃
  rw [h₂,h₃]
  simp only [Pi.mul_apply]
  rw [← mul_assoc,h₁]
  change lineDensity P p ^ 2 * _ = _
  ring

/-- The free ends, as the density of the unit weight. -/
theorem ends_one (P : Model n R b) : Ends P (fun _ => 1) (lineDensity P) := by
  refine ⟨Measure.measurable_rnDeriv _ _,?_⟩
  change (Ordered.RingModes.Noise.law.withDensity 1).map (lineEnds P) = _
  rw [withDensity_one]
  exact (Measure.withDensity_rnDeriv_eq _ _ line_density).symm

/-- A set of paths which the line avoids has zero end density. -/
theorem ends_null (P : Model n R b) {s : Set Skeleton} (hs : MeasurableSet s)
    (h : Ordered.RingModes.Noise.law.map (lineRead P 0 (b/2)) s = 0) :
    Ends P (s.indicator 1) 0 := by
  refine ⟨measurable_zero,?_⟩
  have hz : Ordered.RingModes.Noise.law.withDensity (s.indicator 1 ∘ lineRead P 0 (b/2)) = 0 := by
    refine withDensity_eq_zero_iff ((measurable_one.indicator hs).comp
      (lineRead_measurable P _ _)).aemeasurable |>.mpr ?_
    rw [Measure.map_apply (lineRead_measurable P _ _) hs] at h
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with ω hω
    exact indicator_of_notMem (s := s) (f := (1 : Skeleton → ℝ≥0∞)) hω
  rw [hz,Measure.map_zero,withDensity_zero]

/-- Each half of the free loop is absolutely continuous to the line. -/
theorem outward_ac (Z : Oscillators P (1*b)) :
    Z.μ.map (outward Z) ≪ Ordered.RingModes.Noise.law.map (lineRead P 0 (b/2)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
  have hm : Measurable (s.indicator (1 : Skeleton → ℝ≥0∞)) := measurable_one.indicator hs
  have hf : ∫⁻ ω, s.indicator 1 (lineRead P 0 (b/2) ω) ∂Ordered.RingModes.Noise.law ≠ ∞ := by
    rw [← lintegral_map hm (lineRead_measurable P _ _),lintegral_indicator_one hs,h]
    exact ENNReal.zero_ne_top
  have he := glue Z hm measurable_const hf (by simp) (ends_null P hs h) (ends_one P)
  simp only [mul_one,Pi.zero_apply,zero_mul,lintegral_zero] at he
  rw [← lintegral_map hm (outward_measurable Z),lintegral_indicator_one hs] at he
  exact (mul_eq_zero.mp he).resolve_left
    (ENNReal.ofReal_pos.mpr (freeProduct_pos _ P.period)).ne'
theorem inward_ac (Z : Oscillators P (1*b)) :
    Z.μ.map (inward Z) ≪ Ordered.RingModes.Noise.law.map (lineRead P 0 (b/2)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
  have hm : Measurable (s.indicator (1 : Skeleton → ℝ≥0∞)) := measurable_one.indicator hs
  have hf : ∫⁻ ω, s.indicator 1 (lineRead P 0 (b/2) ω) ∂Ordered.RingModes.Noise.law ≠ ∞ := by
    rw [← lintegral_map hm (lineRead_measurable P _ _),lintegral_indicator_one hs,h]
    exact ENNReal.zero_ne_top
  have he := glue Z measurable_const hm (by simp) hf (ends_one P) (ends_null P hs h)
  simp only [one_mul,Pi.zero_apply,mul_zero,lintegral_zero] at he
  rw [← lintegral_map hm (inward_measurable Z),lintegral_indicator_one hs] at he
  exact (mul_eq_zero.mp he).resolve_left
    (ENNReal.ofReal_pos.mpr (freeProduct_pos _ P.period)).ne'

end Ordered.RingLoop
end
