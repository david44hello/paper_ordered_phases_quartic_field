-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.JointLimit

/-! One convergent subsequence of the joint laws gives all real masses,
including those where the quadratic energy need not be a field observable. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology BoundedContinuousFunction
namespace Ordered.Mesh
open Average Coordinates PeriodicMass _root_.Ordered.Tilt

variable {p : Parameters} {s : ℕ} {a : ℕ → ℕ → Test} {P : State}
  {M : ProbabilityMeasure Sample} {σ : ℕ → ℕ} {m : ℝ}

theorem finite_record (hz : p.field = 0) (a : ℕ → ℕ → Test) (s n : ℕ)
    (m : ℝ) (f : Code →ᵇ ℝ) :
    (∫ x, weight m x * f x.1 ∂(recorded p s a n).toMeasure) =
      Mass.den (family p s n) m * mean (torusState (atMass p m) n s) (f ∘ record a) := by
  have hm : Measurable (fun x : Sample => weight m x * f x.1) :=
    (continuous_weight m).measurable.mul (f.continuous.measurable.comp measurable_fst)
  have hf := f.continuous.measurable.comp (measurable_record a)
  rw [recorded,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_encode _ _ _ _).aemeasurable hm.aestronglyMeasurable,
    mean,torusState,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_torusField _ _).aemeasurable hf.aestronglyMeasurable]
  have eq : periodic (atMass p m) n s = torus p s n m := by simp [torus,atMass,hz]
  rw [eq]
  exact finite_tilt p s n m (fun x => f (record a (torusField n s x)))

theorem den_tendsto (hz : p.field = 0) (hd : Diagonal p s)
    (h : Tendsto (recorded p s a ∘ σ) atTop (𝓝 M)) (m : ℝ) :
    Tendsto (fun n => Mass.den (family p s (σ n)) m) atTop
      (𝓝 (realTiltDenom M.toMeasure Prod.snd 0 m)) := by
  have ht := tilt_tendsto hd h m 1
  have he (n : ℕ) : (∫ x, weight m x ∂(recorded p s a n).toMeasure) =
      Mass.den (family p s n) m := by
    simpa [mean,Function.comp_def] using finite_record hz a s n m 1
  change Tendsto (fun n => ∫ x, weight m x * 1 ∂(recorded p s a (σ n)).toMeasure)
    atTop (𝓝 (∫ x, weight m x * 1 ∂M.toMeasure)) at ht
  simp only [mul_one,he] at ht
  simpa only [realTiltDenom,realTiltIntegral,weight,one_mul] using ht

theorem projected_code (hz : p.field = 0) (hd : Diagonal p s)
    (h : Tendsto (recorded p s a ∘ σ) atTop (𝓝 M)) (hσ : StrictMono σ)
    (hP : Reference (atMass p m) s P) :
    (recordLaw a P).toMeasure =
      (normalizedTiltedMeasure M.toMeasure Prod.snd 0 m).map Prod.fst := by
  have hexp := moments hd h
  have hpr := isProbabilityMeasure_normalizedTiltedMeasure hexp measurable_snd 0 m
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : Sample →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x.1) (f.continuous.comp continuous_fst) ‖f‖ (fun _ => f.norm_coe_le_norm _)
  have hden := den_tendsto hz hd h m
  have hn := tilt_tendsto hd h m F
  have hf := (hP.2.2.2 _ (observable_record a f)).comp hσ.tendsto_atTop
  have he := tendsto_nhds_unique (hn.congr' (Eventually.of_forall fun n =>
    finite_record hz a s (σ n) m f)) (hden.mul hf)
  rw [integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_normalizedTiltedMeasure hexp measurable_snd, realTiltIntegral]
  simp_rw [mul_comm (f _)]
  have he' : (∫ x, weight m x * f x.1 ∂M.toMeasure) =
      realTiltDenom M.toMeasure Prod.snd 0 m * mean P (f ∘ record a) := he
  change profile a P f = (∫ x, weight m x * f x.1 ∂M.toMeasure) / _
  rw [profile_apply,he',mul_div_cancel_left₀ _
    (realTiltDenom_pos hexp measurable_snd.aestronglyMeasurable 0 m).ne']

def decode (d : Code → Field) (x : Sample) : Field × ℝ := (d x.1,x.2)

theorem measurable_decode {d : Code → Field} (hd : Measurable d) : Measurable (decode d) :=
  (hd.comp measurable_fst).prodMk measurable_snd

theorem decode_moments {d : Code → Field} (hd : Measurable d)
    (hexp : HasAllExpMoments M.toMeasure Prod.snd) :
    HasAllExpMoments (M.map (decode d)).toMeasure Prod.snd := by
  intro n hn
  have hm : Measurable (fun x : Field × ℝ => Real.exp ((n:ℝ) * |x.2|)) := by fun_prop
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure hm.aestronglyMeasurable
    (measurable_decode hd).aemeasurable]
  exact hexp n hn

theorem tilt_decode {d : Code → Field} (hd : Measurable d) (M : ProbabilityMeasure Sample)
    (m : ℝ) :
    (normalizedTiltedMeasure (M.map (decode d)).toMeasure Prod.snd 0 m).map Prod.fst =
      ((normalizedTiltedMeasure M.toMeasure Prod.snd 0 m).map Prod.fst).map d := by
  have hm := measurable_decode hd
  have hwt : Measurable (fun x : Field × ℝ => ENNReal.ofReal (realTiltWeight 0 m x.2)) := by
    unfold realTiltWeight
    fun_prop
  have hz : realTiltDenom (M.toMeasure.map (decode d)) Prod.snd 0 m =
      realTiltDenom M.toMeasure Prod.snd 0 m := by
    rw [realTiltDenom_eq_integral,realTiltDenom_eq_integral]
    exact integral_map hm.aemeasurable (by unfold realTiltWeight; fun_prop)
  rw [ProbabilityMeasure.toMeasure_map,normalizedTiltedMeasure,normalizedTiltedMeasure,hz,
    Measure.map_map hd measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ (hd.comp measurable_fst).aemeasurable]
  unfold tiltedMeasure
  congr 1
  refine Measure.ext fun U hu => ?_
  rw [Measure.map_apply measurable_fst hu,Measure.map_apply (hd.comp measurable_fst) hu,
    withDensity_apply _ (measurable_fst hu),withDensity_apply _ (hd.comp measurable_fst hu),
    setLIntegral_map (measurable_fst hu) hwt hm]
  rfl

theorem joint_torus (hz : p.field = 0) (hd : Diagonal p s)
    (hT : ∀ m : ℝ, ∃ T, Reference (atMass p m) s T) : Nonempty (JointTorus p s 0) := by
  choose law hlaw using hT
  obtain ⟨a,d,hdec,hrec⟩ := exists_tests
  obtain ⟨M,σ,hσ,h⟩ := extract hz hd (hlaw 0) a
  refine ⟨M.map (decode d),law,decode_moments hdec (moments hd h),hlaw,fun m => ?_⟩
  rw [tilt_decode hdec, ← projected_code hz hd h hσ (hlaw m),
    ← ProbabilityMeasure.toMeasure_map, decode_recordLaw hdec hrec (hlaw m).2.1]

end Ordered.Mesh
end
