-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkIBP
public import Ordered.Proofs.BulkHeat

/-! A direct diagonal estimate for finite ferromagnets. Take the
maximum of the difference between a column of the interacting pair
and the corresponding column of the free resolvent. At a positive
maximum the equation and Griffiths bound force the diagonal at that
vertex to be small. This needs no interacting pair estimate. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk
open LatticeGibbs.Quartic
namespace Pair

variable {I : Type} [Fintype I] {J : I → I → ℝ} {w r l : I → ℝ}
  {C : I → I → ℝ} {b : ℝ}

/-- The free mass-one resolvent in site-volume convention. After
multiplying by the site volume the source is Kronecker delta. -/
def Resolvent (J : I → I → ℝ) (w : I → ℝ) (C : I → I → ℝ) : Prop :=
  ∀ k i, (w k + ∑ j, J k j) * C k i - (∑ j, J k j * C j i) = delta k i

theorem Resolvent.nonneg (hc : Resolvent J w C) (hj : ∀ i j, 0 ≤ J i j)
    (hw : ∀ k, 0 < w k) (k i : I) : 0 ≤ C k i := by
  obtain ⟨u,_,hu⟩ := Finset.univ.exists_min_image (fun j => C j i) ⟨k,Finset.mem_univ _⟩
  refine le_trans ?_ (hu k (Finset.mem_univ _))
  have h : (∑ j, J u j) * C u i ≤ ∑ j, J u j * C j i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj' => mul_le_mul_of_nonneg_left (hu j hj') (hj u j)
  have he : 0 ≤ delta u i := by unfold delta; split <;> norm_num
  apply nonneg_of_mul_nonneg_right _ (hw u)
  linarith only [h,hc u i,he]

/-- It suffices to know a lower bound for the bare quadratic coefficient
relative to the row sum. A large positive bare coefficient causes no loss. -/
theorem diagonal (sym : ∀ i j, J i j = J j i) (hj : ∀ i j, 0 ≤ J i j)
    (hl : ∀ k, 0 < l k) (hw : ∀ k, 0 < w k) (hc : Resolvent J w C)
    (hb : 0 ≤ b) (hr : ∀ k, w k + ∑ j, J k j ≤ r k + 4*l k*b) (i : I) :
    G J r l i i ≤ 2 * C i i + b := by
  let u (j : I) := G J r l j i - C j i
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_max_image u ⟨i,Finset.mem_univ _⟩
  have hmax : G J r l i i - C i i ≤ G J r l k i - C k i := hk i (Finset.mem_univ _)
  have hkk := hc.nonneg hj hw k i
  have hii := hc.nonneg hj hw i i
  by_cases hk' : G J r l k k ≤ b
  · linarith only [pair_bound J r l hl k i,hmax,hkk,hk']
  by_cases hu : 0 < u k
  · have hg : 0 ≤ G J r l k i := hkk.trans (sub_pos.mp hu).le
    have he : (w k + ∑ j, J k j) * G J r l k i ≤
        r k * G J r l k i + 4 * l k * H J r l k i := by
      have ha := (hr k).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_of_not_ge hk') (by have := hl k; positivity)))
      refine (mul_le_mul_of_nonneg_right ha hg).trans ?_
      rw [add_mul,mul_assoc (4 * l k)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (griffiths J r l hj hl k i)
        (by have := hl k; positivity))
    have hs : (∑ j, J k j * G J r l j i) - (∑ j, J k j * C j i) ≤ (∑ j, J k j) * u k := by
      rw [← Finset.sum_sub_distrib,Finset.sum_mul]
      refine Finset.sum_le_sum fun j h => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hk j h) (hj k j)
    have hpos := mul_pos (hw k) hu
    unfold u at hpos hs
    linarith only [he,hs,hpos,equation J r l sym hl k i,hc k i]
  · unfold u at hu
    linarith only [hmax,hu,hii,hb]

end Pair

end Ordered.Bulk
end
