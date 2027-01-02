-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHermiteDerivative

/-! The exact volume gradient of the second action. The row difference and the increment are separated before estimating the norm. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Site
variable (g : Scale.Graph I)

def derivativeRow (x : I → ℝ) (i : I) := ∑ j, g.w j * edgeGrad g i j (x i) (x j)

theorem pair_derivative (x v : I → ℝ) :
    HasDerivAt (fun t : ℝ => g.Rfield (x + t • v)) (smear g.w (derivativeRow g x) v) 0 := by
  let a (i : I) (t : ℝ) := x i + t * v i
  have h (i) : HasDerivAt (a i) (v i) 0 := by
    simpa only [one_mul,a] using! (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (local_derivative g i j (h i) (h j)).const_mul (g.w i*g.w j)
  convert! he using 1
  simp only [a,zero_mul,add_zero,mul_add,Finset.sum_add_distrib]
  unfold smear derivativeRow
  rw [Finset.sum_comm (f := fun i j => g.w i * g.w j * (secondEdge g i j (x i) (x j) * v j))]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← combine]
  ring

variable {s : ℝ}

theorem gradient_row (M : Modes (I → ℝ) I) (hs : 0 ≤ s) (x : I → ℝ)
    (hw : ∀ i, 0 < g.w i) (ho : M.Orthonormal g.w) :
    M.siteGrad ((Action.sites g).R M (white I)) s x = derivativeRow (graph M g s) x := by
  let A := Action.sites g
  let F := A.R M (white I)
  have hf : Test F := A.testR M (white_standard I)
  have h0 : M.atScale F s = (graph M g s).Rfield := funext (second_action M g hs)
  have ht : Differentiable ℝ (M.atScale F s) := by
    have hv := hf.diff
    exact hv.comp (differentiable_id.prodMk (differentiable_const (M.amp s)))
  ext i
  let v : I → ℝ := e i
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have he := ((ht _).hasFDerivAt.comp_hasDerivAt 0 hd)
  simp only [zero_smul,add_zero] at he
  have hh := pair_derivative (graph M g s) x v
  rw [← h0] at hh
  have hu : D v (M.atScale F s) x = _ := he.unique hh
  rw [Modes.differential ho hf] at hu
  change smear g.w (M.siteGrad F s x) v = smear g.w (derivativeRow (graph M g s) x) v at hu
  simp [smear,v,e,Pi.single_apply,mul_ite] at hu
  exact hu.resolve_right (hw i).ne'

end Site

end Ordered.ScaleEvolution
end
