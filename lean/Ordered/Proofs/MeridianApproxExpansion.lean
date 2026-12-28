-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxGaussianPair

/-! Section 22. Gaussian projections and the two raw positive-half polynomials. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open ProbabilityTheory Matrix
variable {I J Λ : Type} [Fintype I] [Fintype J] [MeasurableSpace Λ]
  {ν : Measure Λ} [IsProbabilityMeasure ν]

/-- A pair of raw polynomials, sharing the list of real linear forms.
The two columns can use different terms by inserting zero coefficients. -/
structure Expansion (I J : Type) where
  degree : ℕ
  n : J → ℕ
  bound : ∀ j, n j ≤ degree
  dir : Matrix I J ℝ
  amp : Matrix J (Fin 2) ℂ

namespace Expansion

variable (F : Expansion I J)

def direction (j : J) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, F.dir i j • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)

def linear (X : I → Λ → ℝ) (j : J) (x : Λ) := ∑ i, F.dir i j * X i x

def evaluate (X : I → Λ → ℝ) (a : Fin 2) (x : Λ) : ℂ :=
  ∑ j, F.amp j a * (F.linear X j x : ℂ) ^ F.n j

omit [Fintype J] [MeasurableSpace Λ] in
theorem direction_eq (X : I → Λ → ℝ) (j : J) (x : Λ) :
    F.direction j (fun i => X i x) = F.linear X j x := by
  simp [direction,linear]

def D : Matrix I J ℂ := F.dir.map Complex.ofReal

def transform (C : Matrix I I ℂ) := F.Dᴴ * C * F.D

omit [Fintype J] in
theorem transform_apply (C : Matrix I I ℂ) (a b : J) :
    F.transform C a b = ∑ i, ∑ j,
      (F.dir i a : ℂ) * (F.dir j b : ℂ) * C i j := by
  simp only [transform,Matrix.mul_apply,Matrix.conjTranspose_apply,D,Matrix.map_apply,
    Complex.star_def,Complex.conj_ofReal,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {X Y : I → Λ → ℝ}

omit [Fintype J] [IsProbabilityMeasure ν] in
theorem joint (h : HasGaussianLaw (fun x => (fun i => X i x,fun i => Y i x)) ν)
    (a b : J) :
    HasGaussianLaw (fun x => (F.linear X a x,F.linear Y b x)) ν := by
  convert h.map ((F.direction a).prodMap (F.direction b)) using 1
  funext x
  exact Prod.ext (F.direction_eq X a x).symm (F.direction_eq Y b x).symm

omit [Fintype J] in
theorem linear_meas (h : ∀ i, Measurable (X i)) (a : J) :
    Measurable (F.linear X a) := by
  unfold linear
  fun_prop

omit [Fintype J] in
theorem centered (h : ∀ i, MemLp (X i) 2 ν) (he : ∀ i, (∫ x, X i x ∂ν) = 0) (a : J) :
    (∫ x, F.linear X a x ∂ν) = 0 := by
  unfold linear
  rw [integral_finsetSum _ (fun i _ => ((h i).integrable (by norm_num)).const_mul _)]
  simp only [integral_const_mul,he,mul_zero,Finset.sum_const_zero]

omit [Fintype J] in
theorem linear_cov (hX : ∀ i, MemLp (X i) 2 ν) (hY : ∀ i, MemLp (Y i) 2 ν)
    {C : Matrix I I ℂ} (hc : ∀ i j, (ProbabilityTheory.covariance (X i) (Y j) ν : ℂ) = C i j)
    (a b : J) :
    (ProbabilityTheory.covariance (F.linear X a) (F.linear Y b) ν : ℂ) = F.transform C a b := by
  have e := covariance_sum_sum (fun i => (hX i).const_smul (F.dir i a))
    (fun j => (hY j).const_smul (F.dir j b))
  have h1 : F.linear X a = ∑ i, F.dir i a • X i := by
    funext x
    simp [linear,Finset.sum_apply]
  have h2 : F.linear Y b = ∑ i, F.dir i b • Y i := by
    funext x
    simp [linear,Finset.sum_apply]
  rw [h1,h2,e,F.transform_apply]
  simp only [covariance_smul_left,covariance_smul_right,Complex.ofReal_sum,Complex.ofReal_mul,
    hc,mul_assoc,mul_left_comm]

def powers (V : ℂ → Matrix I I ℂ)
    (hv : ∀ i j, AnalyticOnNhd ℂ (fun z => V z i j) (band 1)) : Powers I J where
  degree := F.degree
  n := F.n
  bound := F.bound
  dir := F.D
  amp := F.amp
  V a z := F.transform (V z) a a
  analytic a := by
    simp_rw [F.transform_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun _ _ =>
      Finset.analyticOnNhd_fun_sum _ fun _ _ => analyticOnNhd_const.mul (hv _ _)

/-- On the ordinary axis we only use the real Gaussian law, zero means
and the three covariance matrices. -/
structure Ordinary (ν : Measure Λ) (X Y : I → Λ → ℝ) (A B C : Matrix I I ℂ) : Prop where
  law : HasGaussianLaw (fun x => (fun i => X i x,fun i => Y i x)) ν
  mx : ∀ i, Measurable (X i)
  my : ∀ i, Measurable (Y i)
  ex : ∀ i, (∫ x, X i x ∂ν) = 0
  ey : ∀ i, (∫ x, Y i x ∂ν) = 0
  xx : ∀ i j, (ProbabilityTheory.covariance (X i) (X j) ν : ℂ) = A i j
  yy : ∀ i j, (ProbabilityTheory.covariance (Y i) (Y j) ν : ℂ) = B i j
  xy : ∀ i j, (ProbabilityTheory.covariance (X i) (Y j) ν : ℂ) = C i j

theorem ordinary_wick [DecidableEq J] {C : Matrix I I ℂ} {V : ℂ → Matrix I I ℂ}
    (hv : ∀ i j, AnalyticOnNhd ℂ (fun z => V z i j) (band 1)) {z : ℂ}
    (h : Ordinary ν X Y (V (conj z)) (V z) C) (i j : Fin 2) :
    (∫ x, conj (F.evaluate X i x) * F.evaluate Y j x ∂ν) =
      (F.powers V hv).wick.form C z i j := by
  have mx (i) : MemLp (X i) 2 ν :=
    (h.law.fst.map (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)).memLp_two
  have my (j) : MemLp (Y j) 2 ν :=
    (h.law.snd.map (ContinuousLinearMap.proj j : (I → ℝ) →L[ℝ] ℝ)).memLp_two
  have hpair : (F.powers V hv).GaussianPair C z ν (F.linear X) (F.linear Y) := by
    refine ⟨F.joint h.law, F.linear_meas h.mx,F.linear_meas h.my,
      F.centered mx h.ex,F.centered my h.ey,?_,?_,F.linear_cov mx my h.xy⟩
    · intro a
      rw [← covariance_self (F.linear_meas h.mx a).aemeasurable]
      exact F.linear_cov mx mx h.xx a a
    · intro a
      rw [← covariance_self (F.linear_meas h.my a).aemeasurable]
      exact F.linear_cov my my h.yy a a
  exact hpair.wick i j

end Expansion

end Ordered.MeridianApprox
end
