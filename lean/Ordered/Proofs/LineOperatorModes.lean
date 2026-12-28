-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorFrequency
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Ordered.Proofs.LineOperatorProduct

/-! Section 22. Orthogonal diagonalization of the standardized
endpoint pair from joint Gaussianity and its covariance. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

namespace Oscillator
open ProbabilityTheory

variable {Z : Type} [m : MeasurableSpace Z] {ν ρ : Measure Z}
    {x y : ℕ → Z → ℝ} {r : ℕ → ℝ}

/-- Raw real coordinates of the two endpoints in a common harmonic
basis. The slice variances have been standardized to one. -/
structure Modes (ν : Measure Z) (x y : ℕ → Z → ℝ) (r : ℕ → ℝ) : Prop where
  gaussian : IsGaussianProcess (Sum.elim x y) ν
  mean₁ : ∀ i, (∫ z, x i z ∂ν) = 0
  mean₂ : ∀ i, (∫ z, y i z ∂ν) = 0
  xx : ∀ i j, covariance (x i) (x j) ν = if i = j then 1 else 0
  yy : ∀ i j, covariance (y i) (y j) ν = if i = j then 1 else 0
  xy : ∀ i j, covariance (x i) (y j) ν = if i = j then r i else 0

def sign (i : ℕ) : ℝ := if i % 2 = 0 then 1 else -1

def diagonal (x y : ℕ → Z → ℝ) (i : ℕ) :=
  (Real.sqrt 2)⁻¹ • (x (i/2) + sign i • y (i/2))

theorem diagonal_meas (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (i : ℕ) :
    Measurable (diagonal x y i) :=
  ((hx _).add ((hy _).const_smul _)).const_smul _

namespace Modes
variable (h : Modes ν x y r)
include h

theorem left (k : ℕ) : HasGaussianLaw (x k) ν := h.gaussian.hasGaussianLaw_eval (.inl k)
theorem right (k : ℕ) : HasGaussianLaw (y k) ν := h.gaussian.hasGaussianLaw_eval (.inr k)

theorem joint : IsGaussianProcess (diagonal x y) ν := by
  apply h.gaussian.of_isGaussianProcess
  intro k
  let I : Finset (ℕ ⊕ ℕ) := {.inl (k/2), .inr (k/2)}
  let a : ↥I := ⟨.inl (k/2),by simp [I]⟩
  let b : ↥I := ⟨.inr (k/2),by simp [I]⟩
  refine ⟨I,(Real.sqrt 2)⁻¹ • (ContinuousLinearMap.proj a +
    sign k • ContinuousLinearMap.proj b), fun z => ?_⟩
  rfl

theorem centered (k : ℕ) : (∫ z, diagonal x y k z ∂ν) = 0 := by
  have h₁ := (h.left (k/2)).integrable
  have h₂ := (h.right (k/2)).integrable
  simp only [diagonal,Pi.smul_apply,Pi.add_apply]
  have hi : Integrable (fun z => sign k • y (k/2) z) ν := h₂.smul (sign k)
  rw [integral_smul,integral_add h₁ hi,integral_smul,h.mean₁,h.mean₂]
  simp

variable [IsProbabilityMeasure ν]

theorem cov (k l : ℕ) :
    covariance (diagonal x y k) (diagonal x y l) ν =
      if k=l then 1 + sign k * r (k/2) else 0 := by
  have h₁ (i) := (h.left i).memLp_two
  have h₂ (i) := (h.right i).memLp_two
  have hxy (i j) : covariance (y i) (x j) ν = if j=i then r j else 0 := by
    rw [covariance_comm,h.xy]
  unfold diagonal
  rw [covariance_smul_left,covariance_smul_right,
    covariance_add_left (h₁ _) ((h₂ _).const_smul _) ((h₁ _).add ((h₂ _).const_smul _)),
    covariance_add_right (h₁ _) (h₁ _) ((h₂ _).const_smul _),
    covariance_smul_left,covariance_add_right (h₂ _) (h₁ _) ((h₂ _).const_smul _),
    covariance_smul_right,covariance_smul_right,h.xx,h.yy,h.xy,hxy]
  by_cases e : k = l
  · subst l
    simp only [ite_true]
    have he : sign k ^ 2 = 1 := by unfold sign; split <;> norm_num
    have ht : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1:ℝ)/2 := by
      rw [← mul_inv,← pow_two, Real.sq_sqrt (by norm_num),one_div]
    rw [← mul_assoc,ht]
    linear_combination he/2
  rw [ite_eq_right e]
  by_cases eq : k/2 = l/2
  · have hs : sign l = -sign k := by
      unfold sign
      split <;> split <;> first | omega | norm_num
    simp only [eq,ite_true,hs]
    have hs₂ : sign k ^ 2 = 1 := by unfold sign; split <;> norm_num
    simp only [mul_eq_zero]
    right; right
    linear_combination -hs₂
  · simp [eq,Ne.symm eq]

theorem law (k : ℕ) : ν.map (diagonal x y k) = shifted (sign k * r (k/2)) := by
  have hk := h.joint.hasGaussianLaw_eval k
  rw [hk.map_eq_gaussianReal,h.centered,← covariance_self hk.aemeasurable,h.cov,
    ite_eq_left rfl,shifted]

theorem independent : iIndepFun (diagonal x y) ν := by
  refine iIndepFun_iff_finset.mpr fun I => ?_
  have hh : HasGaussianLaw (fun z i => I.restrict (diagonal x y) i z) ν :=
    h.joint.hasGaussianLaw I
  apply hh.iIndepFun_of_covariance_eq_zero
  intro i j hij
  change covariance (diagonal x y i.val) (diagonal x y j.val) ν = 0
  rw [h.cov,ite_eq_right (fun he => hij (Subtype.ext he))]

end Modes

theorem diagonal_gen (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k))
    (hgen : (⨆ k, MeasurableSpace.comap (x k) inferInstance ⊔
      MeasurableSpace.comap (y k) inferInstance) = m) :
    (⨆ k, MeasurableSpace.comap (diagonal x y k) inferInstance) = m := by
  refine le_antisymm (iSup_le fun k => (diagonal_meas hx hy k).comap_le)
    (hgen.ge.trans (iSup_le fun k => ?_))
  let m' := ⨆ l, MeasurableSpace.comap (diagonal x y l) inferInstance
  have hm (k) : Measurable[m'] (diagonal x y k) :=
    Measurable.of_comap_le (le_iSup (fun l =>
      MeasurableSpace.comap (diagonal x y l) inferInstance) k)
  have he : diagonal x y (2*k) = (Real.sqrt 2)⁻¹ • (x k + y k) := by
    simp [diagonal,sign]
  have ho : diagonal x y (2*k+1) = (Real.sqrt 2)⁻¹ • (x k - y k) := by
    rw [diagonal, sign, ite_eq_right (by omega), show (2*k+1)/2 = k by omega]
    simp [sub_eq_add_neg]
  have h₁ := hm (2*k)
  have h₂ := hm (2*k+1)
  rw [he] at h₁
  rw [ho] at h₂
  have hf : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
  have hi := (h₁.const_smul ((Real.sqrt 2)⁻¹)⁻¹)
  have hj := (h₂.const_smul ((Real.sqrt 2)⁻¹)⁻¹)
  rw [inv_smul_smul₀ hf] at hi hj
  have h₃ : x k = fun z => ((x k + y k) z + (x k - y k) z)/2 := by
    ext; simp
  have h₄ : y k = fun z => ((x k + y k) z - (x k - y k) z)/2 := by
    ext; simp
  have hx' : Measurable[m'] (x k) := h₃.symm ▸ ((hi.add hj).div_const 2)
  have hy' : Measurable[m'] (y k) := h₄.symm ▸ ((hi.sub hj).div_const 2)
  exact sup_le hx'.comap_le hy'.comap_le

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- Construct the diagonalized coordinates directly from the covariance
of the standardized slices, with no input about independence of modes. -/
def of_modes (F : Frequencies) {d : ℝ} (hd : 0 < d)
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k))
    (hgen : (⨆ k, MeasurableSpace.comap (x k) inferInstance ⊔
      MeasurableSpace.comap (y k) inferInstance) = m)
    (h₀ : Modes ν x y (fun _ => 0))
    (h₁ : Modes ρ x y (fun k => Real.exp (-d * F.ω k))) :
    Coordinates ν ρ (F.spectrum hd) where
  z := diagonal x y
  meas := diagonal_meas hx hy
  gen := diagonal_gen hx hy hgen
  independent := h₀.independent
  line := h₁.independent
  base k := by rw [h₀.law]; simp [shifted,standard]
  law k := by
    rw [h₁.law]
    simp only [Frequencies.spectrum, Frequencies.shifts, sign]
    split <;> simp

end Oscillator
end Ordered.LineOperator
end
