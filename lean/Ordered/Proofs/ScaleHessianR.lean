-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSixRow
public import Ordered.Proofs.ScaleSixBound

/-! Control the Hessian of the second action by interpolation along one direction, using its full scale norm. -/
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
namespace Site
variable {s : ℝ} (B : Concrete I d q)

def secondR (d : ℝ) := 2 * boundR d * 4^5

theorem perturb (hs : 1 ≤ s) (x w : I → ℝ) {A a : ℝ} (hA : 0 < A)
    (hw : B.heat.size s w ≤ A) (ha : |a| ≤ 3 * (size B s x / A)) :
    size B s (x + a • w) ≤ 4 * size B s x := by
  have hp := zero_lt_one.trans_le hs
  have hl := zero_lt_one.trans_le (size_facts B hs x).1
  have ht := mul_le_mul ha hw (rpow_nonneg (B.heat.cost_pos hp w) _)
    (by positivity : 0 ≤ 3*(size B s x/A))
  rw [mul_assoc,div_mul_cancel₀ _ hA.ne'] at ht
  have hh : B.heat.size s (x+a • w) ≤ B.heat.size s x + |a| * B.heat.size s w := by
    rw [← B.heat.norm_J hp,← B.heat.norm_J hp,← B.heat.norm_J hp,map_add,map_smul]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs])
  simp only [size,Polynomial.radius_eq hp] at ht ⊢
  linarith only [ht,hh]

theorem hess_r (he : HeatEquation B.heat) (hs : 1 ≤ s) (x w : I → ℝ)
    {A : ℝ} (hA : 0 < A) (hw : B.heat.size s w ≤ A) :
    Volume.lp B.a.ref.w (128/5) (B.M.second (R B) s x w) ≤
      secondR d * Real.log (2*s) * (size B s x ^ 4 / s) * A := by
  have hp := zero_lt_one.trans_le hs
  have hl := zero_lt_one.trans_le (size_facts B hs x).1
  have hc := boundR_nonneg B.a.heat.sizes.nonneg
  have hn : 0 ≤ Real.log (2*s) := Real.log_nonneg (by linarith)
  let t := size B s x / A
  have ht : 0 < t := div_pos hl hA
  let U := boundR d * Real.log (2*s) * ((4 * size B s x)^5 / s)
  have hu : 0 ≤ U := by unfold U; positivity
  have hb (a : ℝ) (ha : |a| ≤ 3*t) : Volume.lp B.a.ref.w (128/5)
      (rField B s (x + a • w)) ≤ U := by
    have hL := zero_lt_one.trans_le (size_facts B hs (x+a • w)).1
    refine (row_estimate B he hs _).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hL.le (perturb B hs x w hA hw ha) _) hp.le) (by positivity)
  have hv := SixPoint.estimate B.a.volume (by norm_num : (1:ℝ) ≤ 128/5) ht hu
    (fun a => rField B s (x+a • w)) _ (interpolated B hs x w t) hb
  rw [← mul_le_mul_iff_right₀ ht]
  refine hv.trans_eq ?_
  unfold t U secondR
  field_simp

end Site

end Ordered.ScaleEvolution
end
