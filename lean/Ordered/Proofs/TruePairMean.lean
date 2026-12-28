-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairTilt
public import Ordered.Proofs.TruePairMass

/-! The differential inequality for the mean under a uniform mass
decrement. Derive the third-cumulant sign by differentiating the
positive-field pair comparison. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Tilt
open Ordered.TruePair.Field

variable {I : Type} [Fintype I] (J : I → I → ℝ) (r l h w : I → ℝ)

def single (hl : ∀ k, 0 < l k) (j : I) : Family I where
  J := J
  h := fun t k => h k + t * Pair.delta j k
  r := fun _ => r
  l := l
  pos := hl
  L := fun x => x j
  poly := Poly.x j
  affine t x := by
    simp only [logWeight,zero_mul,add_zero,← add_assoc]
    rw [add_left_inj]
    have he : t * x j = ∑ k, t * Pair.delta j k * x k := by
      simp [Pair.delta,mul_ite,ite_mul]
    rw [he,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

def third (i j : I) := ∫ x, x j * (x i * x j) ∂gibbsMeasure J h r l

theorem skew (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ k, 0 < l k) (hh : ∀ k, 0 ≤ h k)
    (i j : I) : third J r l h i j - e J r l h j j * m J r l h i ≤
      2 * c J r l h i j * m J r l h j := by
  let a := single J r l h hl j
  have ha : a.h 0 = h := by funext k; simp [a,single]
  let F := fun t => c J r l (a.h t) i j
  have hu : AntitoneOn F (Ici 0) := by
    intro s hs t _ hst
    apply decreasing J r l hj hl
    · intro k
      change 0 ≤ h k + s * Pair.delta j k
      exact add_nonneg (hh _) (mul_nonneg hs (by unfold Pair.delta; split <;> norm_num))
    · intro k
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hst
        (show 0 ≤ Pair.delta j k by unfold Pair.delta; split <;> norm_num))
  have hd := (a.deriv ((Poly.x i).mul (Poly.x j)) 0).sub
    ((a.deriv (Poly.x i) 0).mul (a.deriv (Poly.x j) 0))
  have hv := hu.derivWithin_nonpos (x := (0:ℝ))
  change HasDerivAt F _ 0 at hd
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0:ℝ) _ (self_mem_Ici))] at hv
  change third J r l (a.h 0) i j - m J r l (a.h 0) j * e J r l (a.h 0) i j -
    ((e J r l (a.h 0) j i - m J r l (a.h 0) j * m J r l (a.h 0) i) * m J r l (a.h 0) j +
     m J r l (a.h 0) i * (e J r l (a.h 0) j j - m J r l (a.h 0) j * m J r l (a.h 0) j)) ≤ 0 at hv
  have he : e J r l h j i = e J r l h i j :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm (x j) (x i))
  rw [ha,he] at hv
  unfold c
  linarith only [hv]

def mass (hl : ∀ k, 0 < l k) : Family I where
  J := J
  h := fun _ => h
  r := Interpolate.coeff r w
  l := l
  pos := hl
  L := Interpolate.moment w
  poly := Poly.sum (f := fun i x => w i/2*(x i*x i))
    (fun i => (Poly.const _).mul ((Poly.x _).mul (Poly.x _)))
  affine t x := by
    simp only [logWeight,Interpolate.coeff,Interpolate.moment,zero_mul,sub_zero,← add_assoc]
    rw [add_left_inj,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

def rate (i : I) (t : ℝ) :=
  let b := Interpolate.coeff r w t
  ∑ k, (w k/2) * (third J b l h i k - e J b l h k k * m J b l h i)

theorem mean_deriv (hl : ∀ k, 0 < l k) (i : I) (t : ℝ) :
    HasDerivAt (fun s => m J (Interpolate.coeff r w s) l h i) (rate J r l h w i t) t := by
  let a := mass J r l h w hl
  let b := Interpolate.coeff r w t
  let μ := gibbsMeasure J h b l
  have hi (j : I) : Integrable (fun x => x j * (x i * x j)) μ := by
    simpa [Fin.prod_univ_three,mul_assoc] using integrable_coordProd J h b l hl Finset.univ ![j,i,j]
  have he : a.mean (fun x => a.L x * x i) t =
      ∑ j, (w j/2) * third J b l h i j := by
    have hx (x : I → ℝ) : a.L x * x i = ∑ j, w j/2 * (x j * (x i * x j)) := by
      change Interpolate.moment w x * x i = _
      rw [Interpolate.moment,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change (∫ x, a.L x * x i ∂μ) = _
    simp_rw [hx]
    rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (w j/2))]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hu : a.mean a.L t = ∑ j, w j/2 * e J b l h j j := by
    change (∫ x, Interpolate.moment w x ∂μ) = _
    unfold Interpolate.moment
    rw [integral_finsetSum _ (fun j _ => (integrable_pair J h b l hl j j).const_mul (w j/2))]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hd := a.deriv (Poly.x i) t
  rw [he,hu,Finset.sum_mul,← Finset.sum_sub_distrib] at hd
  convert! hd using 1
  change (∑ j, (w j/2) * (third J b l h i j - e J b l h j j * m J b l h i)) =
    ∑ j, ((w j/2) * third J b l h i j - (w j/2 * e J b l h j j) * m J b l h i)
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mean_nonneg (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (hh : ∀ i, 0 ≤ h i) (i : I) : 0 ≤ m J r l h i := by
  have : IsProbabilityMeasure (gibbsMeasure J 0 r l) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have : IsProbabilityMeasure (gibbsMeasure J h r l) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have hi : Integrable (fun x => x i) (gibbsMeasure J h r l) := by
    simpa using integrable_eval J h r l hl (MvPolynomial.X i)
  have he := positive_tilt hj hl (r := r) (t := r) (fun _ => le_rfl) hh (F := fun z => z.1 i)
    (hi.comp_fst _) (fun z => first_pos z i)
  rw [integral_fun_fst (fun x : I → ℝ => x i),probReal_univ,one_smul] at he
  exact he

end Tilt
end Ordered.TruePair
end
