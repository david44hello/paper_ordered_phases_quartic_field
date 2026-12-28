-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairODE
public import Ordered.Proofs.TruePairInput
public import Ordered.Proofs.BulkIBP
public import Ordered.Proofs.TruePairConcavity

/-! Single-site equation of motion in a nonzero field. This supplies
the maximum argument at the high-mass starting point. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Motion
open Bulk.Pair Bulk.Four

variable {I : Type} [Fintype I] (J : I → I → ℝ) (r l h : I → ℝ)

lemma onsite (x : I → ℝ) (k : I) :
    HasDerivAt (fun t : ℝ => ∑ i, (h i * (x + t • delta k) i -
      (r i / 2) * ((x + t • delta k) i)^2 - l i * ((x + t • delta k) i)^4))
      (h k - (r k * x k + 4 * l k * x k ^ 3)) 0 := by
  have hh (i : I) : HasDerivAt (fun t : ℝ => h i * (x + t • delta k) i -
      (r i / 2) * ((x + t • delta k) i)^2 - l i * ((x + t • delta k) i)^4)
      (delta k i * (h i - (r i * x i + 4 * l i * x i ^ 3))) 0 := by
    have he := coordinate x k i
    convert! ((he.const_mul (h i)).sub ((he.pow 2).const_mul (r i / 2))).sub
      ((he.pow 4).const_mul (l i)) using 1
    simp
    ring
  simpa [delta,ite_mul] using (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hh i)

lemma density_line (sym : ∀ i j, J i j = J j i) (x : I → ℝ) (k : I) :
    HasLineDerivAt ℝ (density J h r l)
      (density J h r l x * (h k - force J r l k x)) x (delta k) := by
  have hu : HasLineDerivAt ℝ (logWeight J h r l) (h k - force J r l k x) x (delta k) := by
    rw [force,sub_sub_eq_add_sub,add_sub_right_comm]
    exact (onsite r l h x k).add (edge_deriv J sym x k)
  unfold HasLineDerivAt at hu ⊢
  have hd := hu.exp.const_mul (partitionFn J h r l)⁻¹
  rw [zero_smul,add_zero,← mul_assoc] at hd
  exact hd

def third (i : I) := ∫ x, (x i)^3 ∂gibbsMeasure J h r l

theorem motion (sym : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i) (k : I) :
    h k = r k * Field.m J r l h k + 4 * l k * third J r l h k -
      ∑ j, J k j * Field.m J r l h j := by
  let μ := gibbsMeasure J h r l
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have hm (i : I) : Value μ (fun x => x i) (Field.m J r l h i) := by
    refine ⟨?_,rfl⟩
    simpa using integrable_eval J h r l hl (MvPolynomial.X i)
  have ht : Value μ (fun x => x k ^ 3) (third J r l h k) := by
    refine ⟨?_,rfl⟩
    simpa using integrable_coordProd J h r l hl (Finset.range 3) (fun _ => k)
  have hs : Value μ (fun x => ∑ j, J k j * x j) (∑ j, J k j * Field.m J r l h j) := by
    have hi j := (hm j).scale (J k j)
    refine ⟨integrable_finsetSum _ fun j _ => (hi j).1,?_⟩
    rw [integral_finsetSum _ (fun j _ => (hi j).1)]
    exact Finset.sum_congr rfl fun j _ => (hi j).2
  have hc : Value μ (fun _ => h k) (h k) := ⟨integrable_const _,by simp⟩
  have he := hc.sub ((((hm k).scale (r k)).add (ht.scale (4*l k))).sub hs)
  let f := fun x => h k - force J r l k x
  have hf : Integrable f μ := he.1
  have hd : Integrable (fun x => density J h r l x * f x) := by
    change Integrable f (gibbsMeasure J h r l) at hf
    rw [gibbsMeasure,integrable_withDensity_iff_integrable_smul' (measurable_density _ _ _ _)
      (by simp)] at hf
    simp only [toReal_density J h r l hl,smul_eq_mul] at hf
    exact hf
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := density J h r l)
    (f' := fun x => density J h r l x * f x) (g := fun _ => 1) (g' := fun _ => 0) (v := delta k)
    (hd.mul_const 1) ((integrable_density J h r l hl).mul_const 0)
    ((integrable_density J h r l hl).mul_const 1) (fun x _ => density_line J r l h sym x k)
    (fun _ _ => hasDerivAt_const _ _)
  change (∫ x, density J h r l x * 0) = -∫ x, density J h r l x * f x * 1 at hi
  simp only [mul_one,mul_zero,integral_zero,eq_neg_iff_add_eq_zero,zero_add] at hi
  have hz : (∫ x, f x ∂μ) = 0 := by
    rw [show μ = gibbsMeasure J h r l from rfl,gibbsMeasure,
      integral_withDensity_eq_integral_toReal_smul (measurable_density _ _ _ _) (by simp)]
    simp only [toReal_density J h r l hl,smul_eq_mul]
    exact hi
  exact sub_eq_zero.mp (he.2.symm.trans hz)

end Motion
end Ordered.TruePair
end
