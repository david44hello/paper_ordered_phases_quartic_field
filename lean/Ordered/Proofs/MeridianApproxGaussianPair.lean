-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxPowers

/-! Section 22. The two-column Wick identity for actual Gaussian expectations. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open ProbabilityTheory Matrix
open scoped Nat

namespace Moments

variable {Λ : Type} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  {X Y : Λ → ℝ}

theorem of_joint (hg : HasGaussianLaw (fun x => (X x,Y x)) ν)
    (hx : Measurable X) (hy : Measurable Y)
    (hX : (∫ x, X x ∂ν) = 0) (hY : (∫ x, Y x ∂ν) = 0) :
    Normal ν X Y (ProbabilityTheory.variance X ν) (ProbabilityTheory.variance Y ν) (ProbabilityTheory.covariance X Y ν) := by
  refine ⟨hx,hy,fun s t => ?_⟩
  let Z := s • X + t • Y
  have hZ : HasGaussianLaw Z ν := hg.map (s • ContinuousLinearMap.fst ℝ ℝ ℝ +
    t • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h : HasLaw Z (gaussianReal (∫ x, Z x ∂ν) (ProbabilityTheory.variance Z ν).toNNReal) ν :=
    ⟨hZ.aemeasurable,hZ.map_eq_gaussianReal⟩
  have hm : (∫ x, Z x ∂ν) = 0 := by
    change (∫ x, s * X x + t * Y x ∂ν) = 0
    rw [integral_add (hg.fst.integrable.const_mul _) (hg.snd.integrable.const_mul _),
      integral_const_mul, integral_const_mul,hX,hY]
    ring
  have hv : ProbabilityTheory.variance Z ν = s^2 * ProbabilityTheory.variance X ν + 2*s*t*ProbabilityTheory.covariance X Y ν +
      t^2 * ProbabilityTheory.variance Y ν := by
    rw [show Z = s • X + t • Y from rfl,
      variance_add (hg.fst.smul s).memLp_two (hg.snd.smul t).memLp_two,
      variance_smul,variance_smul,covariance_smul_left,covariance_smul_right]
    ring
  have he := mgf_gaussianReal h 1
  rw [hm,Real.coe_toNNReal _ (variance_nonneg _ _),hv] at he
  simp only [ProbabilityTheory.mgf,one_mul] at he
  refine he.trans ?_
  congr 1
  ring

theorem conj_coefficient (A : ℝ) (n m : ℕ) :
    conj (coefficient n m A) = coefficient n m A := by
  simp only [coefficient,← raw_eq,map_mul,Complex.conj_ofReal,map_natCast]

end Moments

namespace Powers

variable {Λ I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  (F : Powers I J)

/-- Actual polynomial of finitely many jointly normal linear forms. -/
def evaluate (X : J → Λ → ℝ) (i : Fin 2) (ω : Λ) :=
  ∑ a, F.amp a i * (X a ω : ℂ)^F.n a

/-- A Gaussian pair of lists on the ordinary-rotation axis. Only the
bivariate laws and their first two moments are needed. -/
structure GaussianPair (F : Powers I J) (C : Matrix I I ℂ) (z : ℂ)
    (ν : Measure Λ) (X Y : J → Λ → ℝ) : Prop where
  joint : ∀ a b, HasGaussianLaw (fun ω => (X a ω,Y b ω)) ν
  mx : ∀ a, Measurable (X a)
  my : ∀ b, Measurable (Y b)
  ex : ∀ a, (∫ ω, X a ω ∂ν) = 0
  ey : ∀ b, (∫ ω, Y b ω ∂ν) = 0
  xx : ∀ a, (ProbabilityTheory.variance (X a) ν : ℂ) = F.V a (conj z)
  yy : ∀ b, (ProbabilityTheory.variance (Y b) ν : ℂ) = F.V b z
  xy : ∀ a b, (ProbabilityTheory.covariance (X a) (Y b) ν : ℂ) = F.mixed C a b

variable {F} {C : Matrix I I ℂ} {z : ℂ} {X Y : J → Λ → ℝ}

omit [DecidableEq J] [Fintype J] in
theorem GaussianPair.normal (h : F.GaussianPair C z ν X Y) (a b : J) :
    Moments.Normal ν (X a) (Y b) (ProbabilityTheory.variance (X a) ν) (ProbabilityTheory.variance (Y b) ν)
      (ProbabilityTheory.covariance (X a) (Y b) ν) :=
  Moments.of_joint (h.joint a b) (h.mx a) (h.my b) (h.ex a) (h.ey b)

omit [Fintype J] [DecidableEq J] in
theorem GaussianPair.powers (h : F.GaussianPair C z ν X Y) (a b : J) (i j : Fin 2) :
    (∫ ω, conj (F.amp a i) * F.amp b j * ((X a ω ^ F.n a * Y b ω ^ F.n b : ℝ) : ℂ) ∂ν) =
      ∑ m ∈ Finset.range (F.degree+1), (m ! : ℂ) *
        (conj (F.col m (conj z) a i) * F.mixed C a b ^ m * F.col m z b j) := by
  rw [integral_const_mul, integral_complex_ofReal,
    (h.normal a b).wick (n := F.n b) (F.bound a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [col,Matrix.of_apply,← h.xx,← h.yy,← h.xy,map_mul,Moments.conj_coefficient]
  ring

theorem GaussianPair.wick (h : F.GaussianPair C z ν X Y) (i j : Fin 2) :
    (∫ ω, conj (F.evaluate X i ω) * F.evaluate Y j ω ∂ν) =
      F.wick.form C z i j := by
  let f (a b : J) (ω : Λ) :=
    conj (F.amp a i) * F.amp b j * ((X a ω ^ F.n a * Y b ω ^ F.n b : ℝ) : ℂ)
  have hi (a b) : Integrable (f a b) ν :=
    ((h.normal a b).mixed (F.n a) (F.n b)).1.ofReal.const_mul _
  have he (ω) : conj (F.evaluate X i ω) * F.evaluate Y j ω = ∑ a, ∑ b, f a b ω := by
    simp only [evaluate,map_sum,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [f,map_mul,map_pow,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  simp_rw [he]
  rw [F.wick_expand,integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  exact Finset.sum_congr rfl fun b _ => h.powers a b i j

end Powers

end Ordered.MeridianApprox
end
