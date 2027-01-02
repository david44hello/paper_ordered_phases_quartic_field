-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonContinuity
public import Ordered.Proofs.SkeletonFourth

/-!
# The three finite-graph inputs to the high-mass bootstrap

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {L : ι → ι → ℝ}
    {p : ℝ → ι → ι → ℝ} {A v C K : ℝ} {lam : ι → ℝ}

/-- The zero endpoint is the Lebesgue Gaussian integral, identified by
its equation of motion using the left inverse of the heat resolvent. -/
theorem free_pair (hp : MarkovHeatSemigroup w L p A) (hv : 0 < v)
    (hl : ∀ i, 0 < lam i) (d : ι → ℝ) (x y : ι) :
    family w L (freeResolvent p v) v lam d 0 x y = freeResolvent p v x y := by
  let G := family w L (freeResolvent p v) v lam d 0
  have hc := freeResolvent_nonneg hp (v := v)
  have h := (envelope hp.hω hp.hL hc hv hl d).regular (left_mem_Icc.mpr zero_le_one)
  have he (i) : matAct L (fun j => G j y) i + v * G i y =
      if i = y then (w i)⁻¹ else 0 := by
    have e := equation hp.hω hp.hL.symm h i y
    have hzero (j) : scale lam 0 j = 0 := zero_mul _
    have hmass : path w (freeResolvent p v) v lam d 0 i = v := by
      simp [path,refBareMass,scale]
    rw [hmass,hzero i,mul_zero,zero_mul,add_zero] at e
    exact e
  change G x y = _
  rw [← freeResolvent_left_inv hp hv (fun i => G i y) x]
  simp_rw [he]
  simp [mul_ite,(hp.hω y).ne',mul_comm,mul_left_comm]

/-- Vanishing of the quartic at t=0 removes the need for any Gaussian
version of a skeleton inequality. -/
theorem zero_skeleton (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    {r : ι → ℝ} (h : Regular w L r 0) (hc : 0 ≤ C) (hK : 0 ≤ K) :
    SkeletonPairEquation w L r 0 (4*C*K^3) (pair w L r 0) := by
  have hg := pair_nonneg hw hL.off_diag_nonpos h
  refine ⟨pair_symm _ _ _ _,hg,fun _ _ => 0,fun _ _ => le_rfl,?_,?_⟩
  · intro i j
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro z _
    rw [F_expand]
    apply mul_nonneg _ (hg _ _)
    refine mul_nonneg (hw _).le (Finset.sum_nonneg fun u _ => ?_)
    exact mul_nonneg (hw _).le (mul_nonneg
      (add_nonneg (mul_nonneg (sq_nonneg _) (hg _ _)) (mul_nonneg (hg _ _) (sq_nonneg _)))
      (sq_nonneg _))
  · intro i j
    simpa [remainder] using jump_equation hw hL.symm h i j

/-- Direct construction with the finite fourth-moment lemma [J, 4.2]
as the sole correlation input. No equation, positivity, integrability,
continuity or initial covariance is assumed. -/
theorem inputs_of_lemma42 (hp : MarkovHeatSemigroup w L p A)
    (hv : 0 < v) (hl : ∀ i, 0 < lam i) (hu : ∀ i, lam i ≤ K) (hK : 0 ≤ K)
    (d : ι → ℝ) (hc : 0 ≤ C) (hJ : Lemma42 ι C) :
    let G := family w L (freeResolvent p v) v lam d
    (∀ x y, G 0 x y = freeResolvent p v x y) ∧
    (∀ x y, ContinuousOn (fun t => G t x y) (Icc 0 1)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation w L
      (refBareMass w (freeResolvent p v) v (fun i => t*lam i) (fun i => t*d i))
      (fun i => t*lam i) (4*C*K^3) (G t)) := by
  have P := envelope hp.hω hp.hL (freeResolvent_nonneg hp (v := v)) hv hl d
  refine ⟨free_pair hp hv hl d,P.continuous,fun t ht => ?_⟩
  have hm := P.regular ht
  rcases ht.1.eq_or_lt with h | h
  · subst t
    have hz : scale lam 0 = 0 := by ext; simp [scale]
    change SkeletonPairEquation w L (path w (freeResolvent p v) v lam d 0) (scale lam 0)
      _ (pair _ _ _ (scale lam 0))
    rw [hz] at hm ⊢
    exact zero_skeleton hp.hω hp.hL hm hc hK
  have ht' (i) : 0 < scale lam t i := mul_pos h (hl i)
  have hk (i) : scale lam t i ∈ Icc 0 K :=
    ⟨(ht' i).le,(mul_le_of_le_one_left (hl i).le ht.2).trans (hu i)⟩
  obtain ⟨h₁,h₂⟩ := from_counting hJ hp.hω hp.hL.symm hp.hL.off_diag_nonpos ht'
    (path w (freeResolvent p v) v lam d t)
  exact skeleton hp.hω hp.hL hm hk hc h₁ h₂

end Ordered.Skeleton
