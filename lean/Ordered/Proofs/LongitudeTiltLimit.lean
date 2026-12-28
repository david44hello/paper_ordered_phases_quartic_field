-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeTiltTest
public import Ordered.Proofs.LongitudeProbeVector

/-! The fixed-ring mesh limit on finite lists of observations under
the normalized interacting law, using their joint free limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology
namespace Ordered.Longitude.GaussianSites
open Interaction

variable {T : Type} [MeasurableSpace T] {X : Interaction} {k : ℕ}
    (ν : Measure T) [IsProbabilityMeasure ν] (F : ℕ → GaussianSites T X)
    (p : Fin k → Probe T)

def readings (z : X.Ω) (i : Fin k) := (field ν F (p i)).V z

theorem readings_meas : Measurable (readings ν F p) :=
  Measurable.of_eval fun i => (field ν F (p i)).measurable

def distribution (h : 0 < X.weight) := (X.tilted h).map (readings ν F p)

variable (f : BoundedContinuousFunction (Fin k → ℝ) ℝ)

theorem distribution_mean (h : 0 < X.weight) :
    (∫ t, f t ∂(distribution ν F p h).toMeasure) =
      (∫ z, exp (-X.V z) * f (readings ν F p z) ∂X.μ) / X.weight := by
  rw [distribution,ProbabilityMeasure.toMeasure_map,
    integral_map (readings_meas ν F p).aemeasurable f.continuous.aestronglyMeasurable]
  exact tilt_mean h _

def onLayer (C : ℝ) (n : ℕ) (z : Measurements k) :=
  layer C n (z (Sum.inl ())) * f (fun i => z (Sum.inr i))

theorem layer_test {C : ℝ} (h : 0 < C) (n : ℕ) :
    ∃ g : BoundedContinuousFunction (Measurements k) ℝ, ∀ z, g z = onLayer f C n z := by
  have hc : Continuous (onLayer f C n) := by
    unfold onLayer
    exact ((layer_cont C n).comp (by fun_prop)).mul (f.continuous.comp (by fun_prop))
  have hb (z) : ‖onLayer f C n z‖ ≤ exp (level C n) * ‖f‖ := by
    rw [onLayer,norm_mul,Real.norm_eq_abs,abs_of_nonneg (layer_nonneg h _ _)]
    exact mul_le_mul (layer_le C n _) (f.norm_coe_le_norm _) (norm_nonneg _) (exp_pos _).le
  refine ⟨⟨⟨_,hc⟩,2*(exp (level C n)*‖f‖),fun z y => ?_⟩,fun _ => rfl⟩
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hb z,hb y])

theorem layer_series {C : ℝ} (h : X.Control C) :
    HasSum (fun n => ∫ z, onLayer f C n (vector p ν F z) ∂X.μ)
      (∫ z, exp (-X.V z) * f (readings ν F p z) ∂X.μ) :=
  weighted_sum h (f.continuous.measurable.comp (readings_meas ν F p))
    (fun z => f.norm_coe_le_norm _)

theorem layer_bound {C : ℝ} (h : X.Control C) (n : ℕ) :
    ‖∫ z, onLayer f C n (vector p ν F z) ∂X.μ‖ ≤ ‖f‖ * majorant C n :=
  norm_integral_le_integral_norm _ |>.trans (weighted_layer h
    (f.continuous.measurable.comp (readings_meas ν F p)) (fun z => f.norm_coe_le_norm _) n).2

namespace JointLimit
variable {ν} {U : ℕ → Interaction} {Y : Interaction} (W : JointLimit ν U Y)

theorem weighted_limit {C : ℝ} (hU : ∀ i, (U i).Control C) (hY : Y.Control C) :
    Tendsto (fun i => ∫ z, exp (-(U i).V z) * f (readings ν
      (fun n => (W.fixed n).grid i) p z) ∂(U i).μ) atTop
      (𝓝 (∫ z, exp (-Y.V z) * f (readings ν (fun n => (W.fixed n).limit) p z) ∂Y.μ)) := by
  simp_rw [← (layer_series ν (fun n => (W.fixed n).grid _) p f (hU _)).tsum_eq,
    ← (layer_series ν (fun n => (W.fixed n).limit) p f hY).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence ((majorant_summable hY.pos).mul_left ‖f‖)
    (fun n => ?_) (Eventually.of_forall fun i n => layer_bound ν _ p f (hU i) n)
  obtain ⟨g,hg⟩ := layer_test f hY.pos n
  have hv := W.joint p
  simp_rw [← hg]
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hv.forall_aemeasurable hv.aemeasurable_limit).mp hv g

theorem interacting (l : LoopLimit U Y) :
    Tendsto (fun i => distribution ν (fun n => (W.fixed n).grid i) p (l.positive.1 i))
      atTop (𝓝 (distribution ν (fun n => (W.fixed n).limit) p l.positive.2)) := by
  obtain ⟨C,hU,hY⟩ := l.bounds
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [distribution_mean]
  exact (W.weighted_limit p f hU hY).div (l.law.tendsto_weight hU hY) hY.weight_pos.ne'

end JointLimit
end Ordered.Longitude.GaussianSites
end
