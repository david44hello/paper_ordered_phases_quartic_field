-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalPrediction
public import Ordered.Proofs.SkeletonBase
public import Ordered.Proofs.SkeletonEmbedding
public import Ordered.Proofs.TruePairConcavity

/-! Exponential probes of the actual finite Gibbs measures. All finite
source directions are allowed, including overlapping lists of sites. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open LatticeGibbs.Quartic
namespace Ordered.Thermal.Prediction

variable {J I : Type} [Fintype J] [Fintype I]
  {A : J → J → ℝ} {r k : J → ℝ}

theorem expo (A : J → J → ℝ) (r : J → ℝ) (hk : ∀ i, 0 < k i)
    (L : (J → ℝ) →ₗ[ℝ] ℝ) :
    Integrable (fun X => Real.exp (L X)) (gibbsMeasure A 0 r k) := by
  classical
  let h (i : J) := L (Pi.single i 1)
  have he (X : J → ℝ) : L X = ∑ i, h i * X i := by
    have heq : ∑ i, X i • (Pi.single i (1:ℝ) : J → ℝ) = X := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      _ = L (∑ i, X i • (Pi.single i (1:ℝ) : J → ℝ)) := congrArg L heq.symm
      _ = _ := by simp [h,map_sum,mul_comm]
  apply integrable_gibbsMeasure _ _ _ _ hk
  have hw : (fun X => weight A 0 r k X * Real.exp (L X)) = weight A h r k := by
    ext X
    rw [weight,weight,← Real.exp_add,he]
    congr 1
    unfold logWeight
    rw [add_right_comm,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by simp; ring
  rw [hw]
  exact integrable_weight _ _ _ _ hk

theorem centered (A : J → J → ℝ) (r : J → ℝ) (hk : ∀ i, 0 < k i) (i : J) :
    (∫ X, X i ∂gibbsMeasure A 0 r k) = 0 := by
  have h := TruePair.Field.m_neg A r k hk 0 i
  rw [neg_zero] at h
  unfold TruePair.Field.m at h
  linarith

theorem coordinate (A : J → J → ℝ) (r : J → ℝ) (hk : ∀ i, 0 < k i) (i : J) :
    MemLp (fun X => X i) 2 (gibbsMeasure A 0 r k) := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
  simpa only [sq] using integrable_pair A 0 r k hk i i

def face (e : I → J) (b : I → ℝ) : (J → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, b i • LinearMap.proj (e i)

theorem face_apply (e : I → J) (b : I → ℝ) (X : J → ℝ) :
    face e b X = linear (fun i X => X (e i)) b X := by
  simp [face,linear,LinearMap.sum_apply]

theorem face_lp (A : J → J → ℝ) (r : J → ℝ) (hk : ∀ i, 0 < k i)
    (e : I → J) (b : I → ℝ) :
    MemLp (linear (fun i (X : J → ℝ) => X (e i)) b) 2 (gibbsMeasure A 0 r k) := by
  exact memLp_finsetSum Finset.univ (f := fun i (X : J → ℝ) => b i * X (e i))
    fun i _ => (coordinate A r hk (e i)).const_mul (b i)

theorem source_moment (A : J → J → ℝ) (r : J → ℝ) (hk : ∀ i, 0 < k i)
    (x : J) (e f : I → J) (t : ℝ) (b c : I → ℝ) :
    let μ := gibbsMeasure A 0 r k
    let F := error (fun X => X x) (fun i X => X (e i)) (fun i X => X (f i)) t b c
    Integrable (fun X => Real.exp (F X)) μ ∧ Integrable (fun X => Real.exp (-F X)) μ ∧
      (∫ X, Real.exp (F X) ∂μ) = ∫ X, Real.exp (-F X) ∂μ := by
  let L : (J → ℝ) →ₗ[ℝ] ℝ := t • LinearMap.proj x - (face e b + face f c)
  intro μ F
  have he : F = L := by
    ext X
    simp only [L,F,error,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,LinearMap.proj_apply,face_apply]
  rw [he]
  refine ⟨expo A r hk L,expo A r hk (-L),?_⟩
  simpa only [neg_zero,map_neg] using
    TruePair.Field.neg A r k hk 0 (fun X => Real.exp (L X))

theorem cross (A : J → J → ℝ) (r : J → ℝ) (hk : ∀ i, 0 < k i)
    (h : ∀ x y, 0 ≤ ∫ X, X x * X y ∂gibbsMeasure A 0 r k)
    (e f : I → J) (b c : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ∫ X, linear (fun i X => X (e i)) b X * linear (fun j X => X (f j)) c X
      ∂gibbsMeasure A 0 r k := by
  let g (i j : I) (X : J → ℝ) := (b i*c j)*(X (e i)*X (f j))
  have hg (i j : I) (_ : j ∈ Finset.univ) : Integrable (g i j) (gibbsMeasure A 0 r k) :=
    (integrable_pair A 0 r k hk (e i) (f j)).const_mul _
  have he (X : J → ℝ) :
      linear (fun i X => X (e i)) b X * linear (fun j X => X (f j)) c X =
        ∑ i, ∑ j, g i j X := by
    unfold linear
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold g; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hg i))]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [integral_finsetSum _ (hg i)]
  refine Finset.sum_nonneg fun j _ => ?_
  unfold g
  rw [integral_const_mul]
  exact mul_nonneg (mul_nonneg (hb _) (hc _)) (h _ _)

end Ordered.Thermal.Prediction
end
