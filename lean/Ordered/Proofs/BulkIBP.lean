-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkGriffiths
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Exact integration by parts in one coordinate of the finite graph.
The positive quartics give integrability of each polynomial term. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk
open LatticeGibbs.Quartic
namespace Pair
open Four

variable {I : Type}
def delta (k : I) (j : I) : ℝ := if k = j then 1 else 0

lemma coordinate (x : I → ℝ) (k j : I) :
    HasDerivAt (fun t : ℝ => (x + t • delta k) j) (delta k j) 0 := by
  simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (delta k j)).const_add (x j)

variable [Fintype I] (J : I → I → ℝ) (r l : I → ℝ)

def force (k : I) (x : I → ℝ) := r k * x k + 4 * l k * x k ^ 3 - ∑ j, J k j * x j

lemma onsite_deriv (x : I → ℝ) (k : I) :
    HasDerivAt (fun t : ℝ => ∑ i, ((0:I → ℝ) i * (x + t • delta k) i -
      (r i / 2) * ((x + t • delta k) i)^2 - l i * ((x + t • delta k) i)^4))
      (-(r k * x k + 4 * l k * x k ^ 3)) 0 := by
  have h (i : I) : HasDerivAt (fun t : ℝ => (0:I → ℝ) i * (x + t • delta k) i -
      (r i / 2) * ((x + t • delta k) i)^2 - l i * ((x + t • delta k) i)^4)
      (delta k i * (-(r i * x i + 4 * l i * x i ^ 3))) 0 := by
    have he := coordinate x k i
    convert ((he.const_mul ((0:I → ℝ) i)).sub ((he.pow 2).const_mul (r i / 2))).sub
      ((he.pow 4).const_mul (l i)) using 1
    simp
    ring
  simpa [delta,ite_mul] using (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i)

lemma edge_deriv (sym : ∀ i j, J i j = J j i) (x : I → ℝ) (k : I) :
    HasDerivAt (fun t : ℝ => (1/2:ℝ) * ∑ i, ∑ j, J i j *
      (x + t • delta k) i * (x + t • delta k) j) (∑ j, J k j * x j) 0 := by
  have h (i j : I) : HasDerivAt (fun t : ℝ => J i j *
      (x + t • delta k) i * (x + t • delta k) j)
      (delta k i * (J i j * x j) + delta k j * (J j i * x i)) 0 := by
    convert ((coordinate x k i).const_mul (J i j)).mul (coordinate x k j) using 1
    simp only [zero_smul,add_zero]
    rw [sym j i]
    ring
  have he := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h i j).const_mul (1/2:ℝ)
  convert he using 1
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [delta,ite_mul]
  ring

lemma density_line (sym : ∀ i j, J i j = J j i) (x : I → ℝ) (k : I) :
    HasLineDerivAt ℝ (density J 0 r l) (-(density J 0 r l x * force J r l k x)) x (delta k) := by
  have h : HasLineDerivAt ℝ (logWeight J 0 r l) (-force J r l k x) x (delta k) := by
    rw [force,neg_sub,sub_eq_neg_add]
    exact (onsite_deriv r l x k).add (edge_deriv J sym x k)
  unfold HasLineDerivAt at h ⊢
  have hd := h.exp.const_mul (partitionFn J 0 r l)⁻¹
  rw [zero_smul,add_zero] at hd
  rw [show (partitionFn J 0 r l)⁻¹ * (Real.exp (logWeight J 0 r l x) * -force J r l k x)
      = -(density J 0 r l x * force J r l k x) by unfold density weight; ring] at hd
  exact hd

/-- Derive the integrability of the force times the spin and its exact
expectation under the normalized measure. -/
lemma force_value (hl : ∀ j, 0 < l j) (k i : I) :
    Value (gibbsMeasure J 0 r l) (fun x => force J r l k x * x i)
      (r k * G J r l k i + 4 * l k * H J r l k i - ∑ j, J k j * G J r l j i) := by
  have hs : Value (gibbsMeasure J 0 r l) (fun x => ∑ j, J k j * (x j * x i))
      (∑ j, J k j * G J r l j i) := by
    have h j := (valG J r l hl j i).scale (J k j)
    refine ⟨integrable_finsetSum _ fun j _ => (h j).1,?_⟩
    rw [integral_finsetSum _ (fun j _ => (h j).1)]
    exact Finset.sum_congr rfl fun j _ => (h j).2
  have he := (((valG J r l hl k i).scale (r k)).add ((valH J r l hl k i).scale (4*l k))).sub hs
  simpa only [force,sub_mul,add_mul,Finset.sum_mul,mul_assoc] using he

lemma times_density (hl : ∀ j, 0 < l j) {F : (I → ℝ) → ℝ}
    (hf : Integrable F (gibbsMeasure J 0 r l)) :
    Integrable (fun x => density J 0 r l x * F x) := by
  rw [gibbsMeasure,integrable_withDensity_iff_integrable_smul' (measurable_density _ _ _ _)
    (by simp)] at hf
  simp only [toReal_density J 0 r l hl,smul_eq_mul] at hf
  exact hf

/-- Schwinger-Dyson equation for one spin and one insertion. The source
is 1 on the diagonal and 0 elsewhere, in counting-measure units. -/
theorem equation (sym : ∀ i j, J i j = J j i) (hl : ∀ j, 0 < l j) (k i : I) :
    r k * G J r l k i + 4 * l k * H J r l k i - (∑ j, J k j * G J r l j i) =
      delta k i := by
  have hv := force_value J r l hl k i
  have hf : Integrable (fun x => -(density J 0 r l x * force J r l k x) * x i) := by
    simpa only [neg_mul,mul_assoc] using! (times_density J r l hl hv.1).neg
  have hx : Integrable (fun x => x i) (gibbsMeasure J 0 r l) := by
    simpa using integrable_eval J 0 r l hl (MvPolynomial.X i)
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := density J 0 r l) (f' := fun x => -(density J 0 r l x * force J r l k x))
    (g := fun x => x i) (g' := fun _ => delta k i) (v := delta k)
    hf ((integrable_density J 0 r l hl).mul_const (delta k i)) (times_density J r l hl hx)
    (fun x _ => density_line J r l sym x k) (fun x _ => coordinate x k i)
  change (∫ x, density J 0 r l x * delta k i) =
    - ∫ x, -(density J 0 r l x * force J r l k x) * x i at he
  simp only [neg_mul,mul_assoc,integral_neg,neg_neg,integral_mul_const,
    integral_density J 0 r l hl,one_mul] at he
  rw [← hv.2, gibbsMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_density _ _ _ _) (by simp)]
  simp only [toReal_density J 0 r l hl,smul_eq_mul]
  exact he.symm

end Pair
end Ordered.Bulk
end
