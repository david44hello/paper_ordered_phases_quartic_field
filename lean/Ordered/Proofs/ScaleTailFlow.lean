-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCubeChange

/-! Truncate the Laplace resolvent in heat time. A difference of two such tails decreases as the cutoff grows. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
namespace ResolventTail
variable {g : Model I} (b : TruePair.Block.Path g) {p : Heat g}
variable {s t u M : ℝ}

def value (p : Heat g) (s : ℝ) (i j : I) (u : ℝ) :=
  exp (-(1+s)*u) * comp g.w (p.H u) (b.C s) i j

theorem init (he : HeatEquation p) (s : ℝ) (i j : I) :
    value b p s i j 0 = b.C s i j := by
  simp [value,comp,he.initial,Bulk.Pair.delta,ite_mul]

theorem pos (p : Heat g) (hs : 1 ≤ s) (i j : I) (hu : 0 ≤ u) :
    0 ≤ value b p s i j u := by
  refine mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun k _ => ?_)
  exact mul_nonneg (mul_nonneg (g.volume k).le (p.nonneg u hu i k)) (b.cpos hs k j)

theorem flow (he : HeatEquation p) (hs : 1 ≤ s) (i j : I) (hu : 0 ≤ u) :
    HasDerivAt (value b p s i j) (-(exp (-(1+s)*u) * p.H u i j)) u := by
  have h : HasDerivAt (fun z => -(1+s)*z) (-(1+s)) u := hasDerivAt_const_mul _
  convert! h.exp.mul (b.evolve he hs i j hu) using 1
  ring

theorem start_bound (he : HeatEquation p) (hs : 1 ≤ s) (i j : I) (hu : 0 ≤ u) :
    value b p s i j u ≤ b.C s i j := by
  have hm : AntitoneOn (value b p s i j) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun v hv => (flow b he hs i j hv).continuousAt.continuousWithinAt)
      (fun v hv => (flow b he hs i j (interior_subset hv)).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    have hv' := mem_Ici.mp (interior_subset hv)
    rw [(flow b he hs i j hv').deriv]
    exact neg_nonpos.mpr (mul_nonneg (exp_pos _).le (p.nonneg v hv' i j))
  exact (hm (mem_Ici.mpr le_rfl) hu hu).trans_eq (init b he s i j)

theorem diff (he : HeatEquation p) (hs : 1 ≤ s) (ht : s ≤ t) (i j : I) (hu : 0 ≤ u) :
    value b p s i j u - value b p t i j u ≤ b.C s i j - b.C t i j := by
  have hd (v : ℝ) (hv : v ∈ Ici (0:ℝ)) :=
    (flow b he hs i j hv).sub (flow b he (hs.trans ht) i j hv)
  have hm : AntitoneOn (value b p s i j - value b p t i j) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    have hv' := mem_Ici.mp (interior_subset hv)
    rw [(hd v hv').deriv]
    exact sub_nonpos.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hv')) (p.nonneg v hv' i j)))
  simpa only [Pi.sub_apply,init b he] using hm (mem_Ici.mpr le_rfl) hu hu

theorem decreasing (hs : 1 ≤ s) (ht : s ≤ t) (i j : I) : b.C t i j ≤ b.C s i j := by
  have hm : AntitoneOn (fun v => b.C v i j) (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun v hv => (b.deriv v hv i j).continuousAt.continuousWithinAt)
      (fun v hv => (b.deriv v (interior_subset hv) i j).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    rw [(b.deriv v (interior_subset hv) i j).deriv]
    exact neg_nonpos.mpr (b.sq_pos (interior_subset hv) i j)
  exact hm hs (hs.trans ht) ht

end ResolventTail

end Ordered.ScaleEvolution
end
