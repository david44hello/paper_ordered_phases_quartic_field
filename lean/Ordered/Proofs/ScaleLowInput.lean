-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleLowMatch
public import Ordered.Proofs.ScaleCenterBound
public import Ordered.Proofs.ScaleLowMoment
public import Ordered.Proofs.ScaleSampleExtend

/-! Every realized low Gaussian sample satisfies the two estimates on the cutoff. Only the common convergence data need to be matched. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open ScaleMatching

namespace Concrete
variable {B : Concrete I d q} {test : V →ₗ[ℝ] (I → ℝ)} {v : Fin l → HeatTest V}
    {S : Sample Ω (Fin l → ℝ)}

theorem Match.input (M : B.Match test v j γ S) (he : HeatEquation B.heat) :
    CoupledInput γ q (centerCost d q) (IncGaussian.K d) S.M S.V := by
  have hq := zero_lt_one.trans_le B.hq
  obtain ⟨hi,hl⟩ := B.low_moment he
  have hc : Measurable (fun y => B.heat.size q y ^ 128) := by
    simp_rw [B.heat.size_pow hq]
    exact (B.heat.cost_cont q).measurable
  rw [← M.law,integrable_map_measure hc.aestronglyMeasurable M.meas.aemeasurable] at hi
  rw [← M.law,integral_map M.meas.aemeasurable hc.aestronglyMeasurable] at hl
  refine ⟨S.mM,S.mV,fun z hz => ?_,?_,?_⟩
  · rw [M.norm] at hz
    rw [M.centered]
    exact B.center_bound he _ hz
  · simp_rw [M.norm]
    exact hi
  · simp_rw [M.norm]
    exact hl

end Concrete

structure Convergence (γ : Measure Ω) (w : Sample Ω (Fin l → ℝ)) where
  sample : ℕ → Sample Ω (Fin l → ℝ)
  norm : TendstoInMeasure γ (fun j => (sample j).M) atTop w.M
  centered : TendstoInMeasure γ (fun j => (sample j).V) atTop w.V
  smears : TendstoInMeasure γ (fun j => (sample j).Y) atTop w.Y

theorem Convergence.coupling {w : Sample Ω (Fin l → ℝ)} (u : Convergence γ w)
    (hsmall : 16^128 * IncGaussian.K d / q < 1)
    (hi : ∀ᶠ j in atTop, CoupledInput γ q (Concrete.centerCost d q) (IncGaussian.K d)
      (u.sample j).M (u.sample j).V) :
    ∃ z : Coupling γ q w, ∀ᶠ j in atTop, z.sample j = u.sample j :=
  Extension.extend hsmall _ hi u.norm u.centered u.smears

end Ordered.ScaleEvolution
end
