-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleLocalLimit

/-! Separate the three centered polynomials. The quartic uses only convergence of the two physical coefficients and the heat kernels. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b) (F : Realization G)

variable {P : ℝ → X × X → ℝ}

def rValue (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :=
  let D := (G n).mesh.concrete hq
  D.M.atScale (Site.R D) q (noise G n 0 q z) - D.M.atScale (Site.R D) q 0

def sValue (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :=
  let D := (G n).mesh.concrete hq
  D.M.atScale (Site.S D) q (noise G n 0 q z) - D.M.atScale (Site.S D) q 0

lemma combine (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :
    centered G hq n z = pValue G hq n z + rValue G hq n z + sValue G hq n z := by
  simp only [centered,pValue,rValue,sValue,Concrete.potential,Modes.atScale,
    Site.P,Site.R,Site.S,Action.V]
  ring

theorem centered_limit (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q)
    (hr : HasLimit F.prob.toMeasure (rValue G hq)) (hs : HasLimit F.prob.toMeasure (sValue G hq)) :
    HasLimit F.prob.toMeasure (centered G hq) := by
  obtain ⟨p,mp,tp⟩ := p_limit G F hp hc hq
  obtain ⟨r,mr,tr⟩ := hr
  obtain ⟨w,mw,tw⟩ := hs
  have mm {f : ∀ n : ℕ, ((G n).I → ℝ) → ℝ} (hf : ∀ n, Continuous (f n)) :
      ∀ n, Measurable (fun z => f n (noise G n 0 q z) - f n 0) :=
    fun n => ((hf n).measurable.comp (noise_meas G n 0 q)).sub measurable_const
  have hv : Converges F.prob.toMeasure (rValue G hq) r := by
    refine ⟨?_,tr⟩
    unfold rValue
    refine mm (fun n => ?_)
    let D := (G n).mesh.concrete hq
    exact ((Action.sites D.a.ref).testR D.M (white_standard _)).smooth.continuous.comp
      (continuous_id.prodMk (continuous_const (y := D.M.amp q)))
  have hw : Converges F.prob.toMeasure (sValue G hq) w := by
    refine ⟨?_,tw⟩
    unfold sValue
    refine mm (fun n => ?_)
    let D := (G n).mesh.concrete hq
    exact ((Action.sites D.a.ref).testS D.M (white_standard _)).smooth.continuous.comp
      (continuous_id.prodMk (continuous_const (y := D.M.amp q)))
  refine ⟨_,(mp.add mr).add mw,?_⟩
  exact ((((tp.conv one_ne_zero).add hv).add hw).congr
    (fun n z => (combine G hq n z).symm) (fun _ => rfl)).lim

end Grid

end Ordered.ScaleEvolution
end
