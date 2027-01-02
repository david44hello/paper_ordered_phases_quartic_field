-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderPaths
public import Ordered.Proofs.RingLoopPathsJoint

/-! Sections 23–24. The cutoff fields of the loop on a retained interval,
read from the restricted outward half. The loop state agrees with its
restriction at almost every time. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set QuarticField
open scoped Topology ENNReal NNReal InnerProductSpace Real
namespace Ordered.RingLoop.Paths
open MeridianApprox.FreeIntervals RingModes RingModes.Noise SlabTransfer Pressure Angular
open Longitude SlabTimes
open OU (Rate State History)

section Times
variable {n : ℕ} {R b : ℝ} {P : Model n R b} {s e : ℝ}

theorem value_joint : Measurable (fun q : Skeleton × ℝ => value q.1 q.2) := value_measurable

theorem turn_times {W : Weights P} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NeZero (Module.finrank ℂ E)] (hR : ∀ i, (rate P).ω (OU.mate E i) = (rate P).ω i)
    (h : s < e) (θ : Angle) : ∀ᵐ y ∂W.double s e, ∀ᵐ t : ℝ,
      value (turnAll E θ y.1) t = turn E θ (value y.1 t) := by
  have := W.piece_finite h
  have hfin : IsFiniteMeasure (W.double s e) := by unfold Weights.double; infer_instance
  have hm : MeasurableSet {q : Two × ℝ |
      value (turnAll E θ q.1.1) q.2 = turn E θ (value q.1.1 q.2)} :=
    state_eq (value_joint.comp (((turnAll_at E θ).comp measurable_fst.fst).prodMk measurable_snd))
      ((turn_at E θ).comp (value_joint.comp (measurable_fst.fst.prodMk measurable_snd)))
  refine (Measure.ae_ae_comm hm).mpr (ae_of_all _ fun t => ?_)
  exact Measure.quasiMeasurePreserving_fst.ae (Weights.value_turn (W := W) hR h.le t θ)

/-- Restriction does not change the value at a fixed interior time. -/
theorem cut_value (hs : 0 ≤ s) (h : s < e) (he : e ≤ b/2) (Z : Oscillators P (1*b)) {t : ℝ}
    (ht : t ∈ Icc s e) : ∀ᵐ z ∂Z.μ,
      value (cut s e (outward Z z)) t = loopState Z z t := by
  have hh : (0:ℝ) ≤ b/2 := hs.trans (h.le.trans he)
  have hm : MeasurableSet {y : Skeleton | value (cut s e y) t = value y t} :=
    state_eq ((value_at t).comp (cut_meas s e)) (value_at t)
  have hl : ∀ᵐ y ∂law.map (lineRead P 0 (b/2)), value (cut s e y) t = value y t := by
    refine (ae_map_iff (lineRead_measurable P _ _).aemeasurable hm).mpr ?_
    filter_upwards [cut_line (P := P) hs h.le he,line_value P h.le t,line_value P hh t]
      with ω h₁ h₂ h₃
    rw [h₁,h₂,h₃,clamp_inside ht,clamp_inside ⟨hs.trans ht.1,ht.2.trans he⟩]
  have ho := (ae_map_iff (outward_measurable Z).aemeasurable hm).mp ((outward_ac Z).ae_le hl)
  filter_upwards [ho,outward_value Z t] with z h₁ h₂
  rw [h₁,h₂,clamp_inside ⟨hs.trans ht.1,ht.2.trans he⟩]

theorem cut_times (hs : 0 ≤ s) (h : s < e) (he : e ≤ b/2) (Z : Oscillators P (1*b)) :
    ∀ᵐ z ∂Z.μ, ∀ᵐ t : ℝ, t ∈ Ioo s e →
      value (cut s e (outward Z z)) t = loopState Z z t := by
  have hE : MeasurableSet {q : Z.Ω × ℝ |
      value (cut s e (outward Z q.1)) q.2 = loopState Z q.1 q.2} :=
    state_eq (value_joint.comp ((((cut_meas s e).comp (outward_measurable Z)).comp
      measurable_fst).prodMk measurable_snd)) (loopState_measurable Z)
  have hm : MeasurableSet {q : Z.Ω × ℝ | q.2 ∈ Ioo s e →
      value (cut s e (outward Z q.1)) q.2 = loopState Z q.1 q.2} := by
    have hu : {q : Z.Ω × ℝ | q.2 ∈ Ioo s e →
        value (cut s e (outward Z q.1)) q.2 = loopState Z q.1 q.2} =
        (Prod.snd ⁻¹' Ioo s e)ᶜ ∪ {q : Z.Ω × ℝ |
          value (cut s e (outward Z q.1)) q.2 = loopState Z q.1 q.2} := by
      ext q
      exact imp_iff_not_or
    rw [hu]
    exact (measurable_snd measurableSet_Ioo).compl.union hE
  refine (Measure.ae_ae_comm hm).mpr (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Ioo s e
  · filter_upwards [cut_value hs h he Z ⟨ht.1.le,ht.2.le⟩] with z hz _ using hz
  · exact ae_of_all _ fun z hz => absurd hz ht

/-- The slice field along the first of two retained paths. -/
def along (P : Model n R b) (y : Two) (m : ℕ) : Latitude.Cells.Values n :=
  fun l t θ => field P m (value y.1 t) l θ

theorem along_joint (m : ℕ) (l : Fin n) :
    Measurable (fun q : (Two × ℝ) × ℝ => field P m (value q.1.1.1 q.1.2) l q.2) := by
  have hr : Measurable (fun q : (Two × ℝ) × ℝ => (q.1.1.1,q.1.2)) :=
    measurable_fst.fst.fst.prodMk measurable_fst.snd
  have hv : Measurable (fun q : (Two × ℝ) × ℝ => value q.1.1.1 q.1.2) := value_joint.comp hr
  have hp : Measurable (fun q : (Two × ℝ) × ℝ => (value q.1.1.1 q.1.2,(l,q.2))) :=
    hv.prodMk (measurable_const.prodMk measurable_snd)
  have hf := field_measurable P m
  exact Measurable.comp (g := fun p : OU.State × (Fin n × ℝ) => field P m p.1 p.2.1 p.2.2)
    (f := fun q : (Two × ℝ) × ℝ => (value q.1.1.1 q.1.2,(l,q.2))) hf hp

theorem level_measurable (cells : Latitude.Regular n) {v : E} (a : Motion.Axes v) (c : E)
    (f : Test) (m : ℕ) :
    Measurable (fun y : Two => cells.toCells.level a c R f (along P y m)) := by
  have hj (l : Fin n) : Measurable (fun q : (Two × ℝ) × ℝ =>
      cells.toCells.ringTest a c R f l q.1.2 q.2 * along P q.1.1 m l q.1.2 q.2) :=
    ((cells.test_meas a c f R l).comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (along_joint m l)
  have hi : Measurable (fun q : Two × ℝ => ∑ l : Fin n, ∫ θ in (0:ℝ)..2*π,
      cells.toCells.ringTest a c R f l q.2 θ * along P q.1 m l q.2 θ) := by
    refine Finset.measurable_fun_sum _ fun l _ => ?_
    simp_rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*π by positivity)]
    exact (hj l).stronglyMeasurable.integral_prod_right'.measurable
  unfold Latitude.Cells.level
  exact hi.stronglyMeasurable.integral_prod_right'.measurable

end Times

variable {R b lam mu : ℝ} {v : E} {B : Profile.Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam} {cylinder : Profile.Cylinder R}
    (A : Profile.Annular.Data B L hl R b D cylinder) (a : Motion.Axes v) (c : E)
    (cells : ∀ i, Latitude.Regular (A.count i)) (hc : Longitude.GaussianSites.DegreeFour) (i : ℕ)

/-- The oscillators of the constructed periodic loop. -/
def loopZ : Oscillators (A.fixed i) (1*Collars.period R) :=
  brownian.ensemble (A.fixed i) (mul_pos one_pos (A.fixed i).period)

theorem period_half : Collars.period R / 2 = halfTime R := by
  unfold Collars.period
  ring

theorem law_ac : (A.law a c cells hc i).law.toMeasure ≪ (loopZ A i).μ :=
  withDensity_absolutelyContinuous _ _

theorem cutoff_field (z : (loopZ A i).Ω) (m : ℕ) (l : Fin (A.count i)) {t : ℝ}
    (ht : t ∈ Ico 0 (Collars.period R)) (θ : ℝ) :
    A.cutoff a c cells hc i z m l t θ =
      field (A.fixed i) m (loopState (loopZ A i) z t) l θ := by
  let P := A.fixed i
  let x : Labels (A.count i) (Collars.period R) :=
    (l,Latitude.wrap P.period t,Latitude.wrap (by positivity : 0 < 2*π) θ)
  change (loopZ A i).field m z x = _
  rw [loop_field]
  have h₁ : P.data.time x = t :=
    congrArg Subtype.val (Latitude.wrap_val P.period ⟨t,ht⟩)
  have h₂ : P.data.angle x = toIcoMod (by positivity : 0 < 2*π) 0 θ := rfl
  change field P m (loopState (loopZ A i) z (P.data.time x)) l (P.data.angle x) = _
  rw [h₁,h₂,← self_sub_toIcoDiv_zsmul,(field_periodic P m _ l).sub_zsmul_eq]

/-- Readings of one retained interval from its first path. -/
def reading (hR : 0 < R) {n : ℕ} (hn : 0 < n) (j : Fin (n+1)) (W : Weights (A.fixed i))
    [NeZero (Module.finrank ℂ (Ring (A.count i)))]
    (hR' : ∀ k, (rate (A.fixed i)).ω (OU.mate (Ring (A.count i)) k) = (rate (A.fixed i)).ω k) :
    A.Restriction a c cells hc i j (W.double (start R j) (stop R j))
      (fun z => halves (loopZ A i) (start R) (stop R) z j)
      (Weights.actFirst (E := Ring (A.count i)) (angle n : Angle)) where
  piece y m := along (A.fixed i) y m
  measurable f m := level_measurable (cells i) a c f m
  periodic := ae_of_all _ fun y m l t => field_periodic _ _ _ _
  rotate := by
    filter_upwards [turn_times (W := W) hR' (retained hR hn j).2.1 (angle n : Angle)] with y hy m
    filter_upwards [hy] with t ht l θ
    change field _ m (value (turnAll _ _ y.1) t) l θ = field _ m (value y.1 t) l (θ - angle n)
    rw [ht,turn_coe]
    exact field_rotate (A.fixed i) m (angle n) _ l θ
  agree := by
    have hj := retained hR hn j
    have he : stop R j ≤ Collars.period R / 2 := by rw [period_half]; exact hj.2.2
    apply (law_ac A a c cells hc i).ae_le
    filter_upwards [cut_times hj.1 hj.2.1 he (loopZ A i)] with z hz m
    filter_upwards [hz] with t ht l θ hi
    have hp := (A.fixed i).period
    rw [cutoff_field A a c cells hc i z m l
      ⟨hj.1.trans hi.1.le,(hi.2.trans_le he).trans (by linarith)⟩ θ]
    exact congrArg (fun s => field (A.fixed i) m s l θ) (ht hi)

end Ordered.RingLoop.Paths
end
