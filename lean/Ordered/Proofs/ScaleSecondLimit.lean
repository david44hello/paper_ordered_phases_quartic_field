-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleRegularRows
public import Ordered.Proofs.ScaleActionLimit

/-! Centering removes the two vacuum terms. The remaining singular part is the cubic kernel paired with a field increment. -/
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

open Along

lemma pair_identity (hq : 1 ≤ q) (n : ℕ) (z : Sample G) :
    let x := noise G n 0 q z
    rValue G hq n z =
      pairMass G hq n x + pairJump G hq n x - pairOne G hq n x -
        (pairTwo G hq n x - pairTwo G hq n 0) := by
  intro x
  let D := (G n).mesh.concrete hq
  let g := current G hq n
  change D.M.atScale (Site.R D) q x - D.M.atScale (Site.R D) q 0 = _
  unfold Site.R
  rw [Site.second_action D.M D.a.ref (zero_le_one.trans hq),
    Site.second_action D.M D.a.ref (zero_le_one.trans hq)]
  change g.Rfield x - g.Rfield 0 = _
  simp only [Scale.Graph.Rfield,pairMass,pairJump,pairOne,pairTwo,Scale.pair,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h0 (i : (G n).I) : g.deriv₁ i 0 = 0 := by simp [Scale.Graph.deriv₁]
  unfold g at h0 ⊢
  simp only [Scale.Graph.localR,Pi.zero_apply,h0]
  ring

theorem r_mean (hp : HeatLimit G P) (hc : Coefficients G) (hq : 1 ≤ q)
    (hj : Mean F.prob.toMeasure (fun n z => pairJump G hq n (noise G n 0 q z))) :
    Mean F.prob.toMeasure (rValue G hq) := by
  have hx := low_random G F hp hq
  have hz : Random F.prob.toMeasure ν (extension G (fun _ _ _ => 0)) :=
    Random.const _ _ 0
  have hu := (pair_mass G hp hc hq hx).add hj
  have hv := hu.sub (pair_one G hp hc hq hx)
  exact (hv.sub ((pair_two G hp hc hq hx).sub
    (pair_two G hp hc hq hz))).congr fun n z => (pair_identity G hq n z).symm

end Grid

end Ordered.ScaleEvolution
end
