-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCenterDerivative

/-! A mean value argument on the cutoff ball bounds the potential minus its value at zero. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Concrete
variable (B : Concrete I d q)

theorem center_bound (he : HeatEquation B.heat) (x : I → ℝ)
    (hx : 8 * B.heat.size q x < barrier q) :
    |B.potential x - B.potential 0| ≤ centerCost d q := by
  have hq := zero_lt_one.trans_le B.hq
  have hn : 0 ≤ B.heat.size q x := by rw [← B.heat.norm_J hq]; exact norm_nonneg _
  have hv : B.heat.size q x ≤ barrier q := by linarith
  have hf : Differentiable ℝ B.potential :=
    ((Action.sites B.a.ref).testV B.M (white_standard I)).diff.comp
      (differentiable_id.prodMk (differentiable_const (B.M.amp q)))
  let f := fun t : ℝ => B.potential (t • x)
  let f' := fun t : ℝ => D x B.potential (t • x)
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have hp : HasDerivAt (fun a : ℝ => a • x) x t := by
      simpa using! ((hasDerivAt_id' t).smul_const x)
    exact (hf _).hasFDerivAt.comp_hasDerivAt t hp
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope f f' (zero_lt_one : (0:ℝ)<1)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  simp only [f,f',one_smul,zero_smul,sub_zero,div_one] at heq
  rw [← heq]
  refine B.derivative_bound he ?_ hv
  rw [← B.heat.norm_J hq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,B.heat.norm_J hq]
  exact (mul_le_of_le_one_left hn ht.2.le).trans hv

end Concrete

end Ordered.ScaleEvolution
end
