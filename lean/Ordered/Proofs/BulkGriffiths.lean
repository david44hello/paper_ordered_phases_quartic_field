-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkMoment

/-! Single-site identities for the zero-field quartic law with arbitrary
quadratic coefficients. These estimates will be used at the maximum
of a column of the difference between the true and free pairs. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk
open LatticeGibbs.Quartic
namespace Pair
open Four Parity

variable {I : Type} [Fintype I] (J : I → I → ℝ) (r l : I → ℝ)

def G (k i : I) := ∫ x, x k * x i ∂gibbsMeasure J 0 r l
def H (k i : I) := ∫ x, (x k)^3 * x i ∂gibbsMeasure J 0 r l

lemma valG (hl : ∀ j, 0 < l j) (k i : I) :
    Value (gibbsMeasure J 0 r l) (fun x => x k * x i) (G J r l k i) :=
  ⟨integrable_pair J 0 r l hl k i,rfl⟩

lemma valH (hl : ∀ j, 0 < l j) (k i : I) :
    Value (gibbsMeasure J 0 r l) (fun x => (x k)^3 * x i) (H J r l k i) := by
  refine ⟨?_,rfl⟩
  simpa [Fin.prod_univ_four,pow_succ,mul_assoc] using
    integrable_coordProd J 0 r l hl Finset.univ ![k,k,k,i]

lemma pair_bound (hl : ∀ j, 0 < l j) (k i : I) :
    2 * G J r l k i ≤ G J r l k k + G J r l i i := by
  have he := ((valG J r l hl k k).add (valG J r l hl i i)).sub ((valG J r l hl k i).scale 2)
  apply sub_nonneg.mp
  exact (integral_nonneg (fun x => by rw [Pi.zero_apply]; nlinarith [sq_nonneg (x k - x i)])).trans_eq he.2

omit [Fintype I] in
lemma mark_identity (z : Config I) (k i : I) :
    (z.1 k ^ 3 * z.1 i + z.2 k ^ 3 * z.2 i) -
      ((z.1 k * z.1 k) * (z.2 k * z.2 i) + (z.1 k * z.1 i) * (z.2 k * z.2 k)) =
    2 * ((U k z * V k z) * (U k z * V i z) + (U k z * V k z) * (U i z * V k z)) := by
  simp only [U_eq,V_eq,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- A special case of the second Griffiths inequality, from the two-copy
sign argument. Repeated vertices, in particular i = k, are allowed. -/
theorem griffiths (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ j, 0 < l j) (k i : I) :
    G J r l k k * G J r l k i ≤ H J r l k i := by
  have : IsProbabilityMeasure (gibbsMeasure J 0 r l) :=
    isProbabilityMeasure_gibbsMeasure J 0 r l hl
  have hm (a b : I) : Value (twoCopies J r l)
      (fun z => (U k z * V k z) * (U a z * V b z))
      (∫ z, (U k z * V k z) * (U a z * V b z) ∂twoCopies J r l) ∧
      0 ≤ ∫ z, (U k z * V k z) * (U a z * V b z) ∂twoCopies J r l := by
    have h := mixed_marks J r l hj hl (fun t : Bool => if t then (k,k) else (a,b))
    simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at h
    exact ⟨⟨h.1,rfl⟩,h.2⟩
  have h₁ := hm k i
  have h₂ := hm i k
  have h₃ := ((h₁.1.add h₂.1).scale 2)
  have he := ((valH J r l hl k i).left.add (valH J r l hl k i).right).sub
    (((valG J r l hl k k).tensor (valG J r l hl k i)).add
     ((valG J r l hl k i).tensor (valG J r l hl k k)))
  have hv := he.2
  simp_rw [mark_identity] at hv
  have hpos := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg h₁.2 h₂.2)).trans_eq h₃.2.symm
  have hh := hpos.trans_eq hv
  linarith only [hh]

end Pair
end Ordered.Bulk
end
