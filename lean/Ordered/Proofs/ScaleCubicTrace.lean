-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCubicYoung
public import Ordered.Proofs.ScaleCubicFlow

/-! The mass-weighted heat average of a product of a random coefficient and a single increment is small. Only a uniform second moment and the averaged increment moment enter. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real Charts
namespace Cubic
variable [IsProbabilityMeasure γ]
variable {W : I → I → ℝ} {X Y : I → I → Ω → ℝ} {t C D v : ℝ}

theorem average (ht : 0 < t) (hw : ∀ i j, 0 ≤ W i j) (hv : (∑ i, ∑ j, W i j) ≤ v)
    (hc : 0 ≤ C)
    (hx : ∀ i j, Measurable (X i j)) (hy : ∀ i j, Measurable (Y i j))
    (hX : ∀ i j, Integrable (fun z => X i j z^2) γ ∧ (∫ z, X i j z^2 ∂γ) ≤ C)
    (hY : ∀ i j, Integrable (fun z => Y i j z^128) γ)
    (hD : (∫ z, ∑ i, ∑ j, W i j * Y i j z^128 ∂γ) ≤ D * √t) :
    Integrable (fun z => ∑ i, ∑ j, W i j * |X i j z*Y i j z|) γ ∧
    (∫ z, ∑ i, ∑ j, W i j * |X i j z*Y i j z| ∂γ) ≤
      (v*(C+1)+D) * small t := by
  have hp : 0 < small t := rpow_pos_of_pos ht _
  have hi (i j : I) := expectation (hx i j) (hy i j) (hX i j).1 (hY i j) (hX i j).2 hp
  have hb (i j : I) := (hi i j).1.const_mul (W i j)
  have ha (i j : I) := (hY i j).const_mul (W i j)
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hb i j,?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hb i j)]
  have hsum : (∑ i, ∑ j, W i j * (∫ z, Y i j z^128 ∂γ)) ≤ D * √t := by
    refine le_trans (le_of_eq ?_) hD
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ha i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => ha i j)]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  have h0 := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ small t*(C+1))
  have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (small t^127)⁻¹)
  refine le_trans ?_ ((add_le_add h0 h1).trans_eq ?_)
  · simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hb i j)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_const_mul,mul_left_comm _ (W i j) (∫ z, Y i j z^128 ∂γ),← mul_add]
    exact mul_le_mul_of_nonneg_left (hi i j).2 (hw i j)
  · rw [mul_left_comm _ D,balance ht]
    ring

theorem bound {f g : Ω → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : Measurable f) (hg : Integrable g γ)
    (hb : ∀ z, |f z| ≤ c*g z) :
    (∫ z, ‖f z‖ ∂γ) ≤ c*(∫ z, g z ∂γ) := by
  have hu (z) : ‖f z‖ ≤ c*g z := by rw [Real.norm_eq_abs]; exact hb z
  have hi := (hg.const_mul c).mono' hf.aestronglyMeasurable (ae_of_all _ hu)
  rw [← integral_const_mul]
  exact integral_mono hi.norm (hg.const_mul c) hu

end Cubic

end Ordered.ScaleEvolution
end
