-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityCovariance
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Ordered.Proofs.MeridianDensityPropagation

/-! Section 22. Meridional positivity on actual finite lists of ring labels. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

open scoped Real ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem phase_difference (s t ξ : ℝ) :
    phase s ξ * conj (phase t ξ) = phase (s - t) ξ := by
  simp only [phase,← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_mul, Complex.ofReal_sub]
  congr 1
  ring

namespace Rings

/-- At coincident times use the one-sided limit without the imaginary shift. -/
def cross (P : Rings E) (x y : E) (s t θ φ c d : ℝ) : ℂ :=
  if s = t then limUnder (𝓝[>] (0:ℝ)) (fun b => series (P.coeff x y b) (θ+φ : ℝ))
  else series (P.coeff x y (s-t)) (location θ c + conj (location φ d))

/-- The shift condition only concerns distinct times. -/
def Compatible (P : Rings E) (t c : I → ℝ) : Prop :=
  ∀ i j, (t i = t j → c i = c j) ∧
    (t i ≠ t j → |c i - c j| < |t i - t j| / P.radius)

def crossMatrix (P : Rings E) (x : I → E) (t θ c : I → ℝ) : Matrix I I ℂ :=
  Matrix.of fun i j => P.cross (x i) (x j) (t i) (t j) (θ i) (θ j) (c i) (c j)

namespace TimeSpectrum

variable {P : Rings E} (Q : TimeSpectrum P) (x : I → E) (t θ c : I → ℝ)

def weights (ξ : ℝ) (k : Index E) (i : I) :=
  phase (t i) ξ * conj ((Q.e ξ).repr (P.T (x i)) k)

def integrand (ξ : ℝ) : Matrix I I ℂ := ∑ k,
  green (Q.root ξ k) (fun i => location (θ i) (c i)) (Q.weights x t ξ k)

omit [Fintype I] [DecidableEq I] in
theorem integrand_apply (i j : I) (ξ : ℝ) :
    Q.integrand x t θ c ξ i j =
      Q.imageTerm (x i) (x j) (t i - t j)
        (location (θ i) (c i) + conj (location (θ j) (c j))) ξ := by
  rw [integrand,Matrix.sum_apply,imageTerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [resolvent_green,amplitude,entry,← phase_difference]
  simp only [weights,map_mul,starRingEnd_self_apply]
  ring

omit [Fintype I] [DecidableEq I] in
theorem in_slab (h : ∀ i, θ i ∈ Ioo 0 π) (i j : I) :
    location (θ i) (c i) + conj (location (θ j) (c j)) ∈ slab := by
  simp only [slab,mem_ofPred_eq,location,Complex.add_re,Complex.conj_re,Complex.mul_re,
    Complex.I_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,sub_zero,add_zero]
  exact ⟨add_pos (h i).1 (h j).1, by linarith [(h i).2,(h j).2]⟩

theorem integrable (h : ∀ i, θ i ∈ Ioo 0 π) :
    Integrable (Q.integrand x t θ c) := by
  let L : (I → I → ℂ) →L[ℂ] Matrix I I ℂ :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have hi : Integrable (fun ξ i j => Q.integrand x t θ c ξ i j) := by
    apply Integrable.of_eval
    intro i
    apply Integrable.of_eval
    intro j
    simp only [Q.integrand_apply]
    exact Q.imageTerm_int _ _ _ (in_slab θ c h i j)
  exact L.integrable_comp hi

omit [Fintype I] [DecidableEq I] in
theorem image_cross (h : ∀ i, θ i ∈ Ioo 0 π) (hc : P.Compatible t c) (i j : I) :
    Q.image (x i) (x j) (t i - t j)
      (location (θ i) (c i) + conj (location (θ j) (c j))) =
        P.crossMatrix x t θ c i j := by
  rw [crossMatrix,Matrix.of_apply,cross]
  split_ifs with ht
  · have he : location (θ i) (c i) + conj (location (θ j) (c j)) = ↑(θ i + θ j) := by
      rw [(hc i j).1 ht]
      simp only [location,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
        Complex.ofReal_add]
      ring
    rw [he,ht,sub_self]
    exact (Q.equal_time _ _ (θ := θ i + θ j)
      ⟨add_pos (h i).1 (h j).1,by linarith [(h i).2,(h j).2]⟩).limUnder_eq.symm
  · apply Q.shifted _ _ _ (in_slab θ c h i j)
    simpa [location, sub_eq_add_neg] using (hc i j).2 ht

/-- The Section 22 line covariance is exactly the inverse time integral
of the two-image matrices used by Pressure.cross_pos. -/
theorem integrated (h : ∀ i, θ i ∈ Ioo 0 π) (hc : P.Compatible t c) :
    (∫ ξ, Q.integrand x t θ c ξ) = P.crossMatrix x t θ c := by
  ext i j
  let L := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  refine (L.integral_comp_comm (Q.integrable x t θ c h)).symm.trans ?_
  exact (integral_congr_ae (ae_of_all _ fun ξ => Q.integrand_apply x t θ c i j ξ)).trans
    (Q.image_cross x t θ c h hc i j)
end TimeSpectrum

theorem crossMatrix_pos (P : Rings E) (x : I → E) (t θ c : I → ℝ)
    (h : ∀ i, θ i ∈ Ioo 0 π) (hc : P.Compatible t c) :
    (P.crossMatrix x t θ c).PosSemidef := by
  rw [← P.spectrum.integrated x t θ c h hc]
  exact cross_pos volume P.spectrum.root_pos (fun i => location (θ i) (c i))
    (P.spectrum.weights x t)

end Rings

namespace Rings
variable (P : Rings E)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
/-- The cumulative shift may stop on the two untwisted end intervals. -/
theorem Compatible.of_lipschitz {κ : ℝ} (hκ : |κ| < 1) (t c : I → ℝ)
    (h : ∀ i j, |c i - c j| ≤ |κ| * |t i - t j| / P.radius) :
    P.Compatible t c := by
  intro i j
  constructor
  · intro he
    have h' := h i j
    rw [he,sub_self,abs_zero,mul_zero,zero_div] at h'
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h')
  · intro he
    exact (h i j).trans_lt (div_lt_div_of_pos_right
      (mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr he)) hκ) P.positive)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem clipped_shift {κ : ℝ} (hκ : |κ| < 1) (t : I → ℝ) (a b : ℝ) :
    P.Compatible t (fun i => κ * max a (min b (t i)) / P.radius) := by
  apply Compatible.of_lipschitz _ hκ
  intro i j
  rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos P.positive]
  apply div_le_div_of_nonneg_right _ P.positive.le
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hmax (s u : ℝ) : |max a s - max a u| ≤ |s - u| := by
    rw [abs_le,max_def,max_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (s-u),neg_le_abs (s-u)]
  refine (hmax _ _).trans ?_
  rw [abs_le,min_def,min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self (t i-t j),neg_le_abs (t i-t j)]

/-- A finite polynomial sample in physical ring, longitude and time coordinates.
The only conditions on the shifts are the actual common-strip inequalities. -/
structure Sample where
  labels : ℕ
  x : Fin labels → E
  t : Fin labels → ℝ
  θ : Fin labels → ℝ
  c : Fin labels → ℝ
  half : ∀ i, θ i ∈ Ioo 0 π
  ok : P.Compatible t c
  degree : ℕ
  coeff : ∀ m : ℕ, Matrix (Fin m → Fin labels) (Fin 2) ℂ
  symmetric : ∀ m (σ : Equiv.Perm (Fin m)) v j, coeff m (v ∘ σ) j = coeff m v j

namespace Sample
variable {P} (S : P.Sample)

def wickSample : WickSample where
  labels := S.labels
  modes := Module.finrank ℂ E
  μ := volume
  θ := S.θ
  c := S.c
  a := P.spectrum.root
  positive := P.spectrum.root_pos
  w := P.spectrum.weights S.x S.t
  integrable := P.spectrum.integrable S.x S.t S.θ S.c S.half
  degree := S.degree
  coeff := S.coeff
  symmetric := S.symmetric

theorem cross_eq :
    S.wickSample.cross = P.crossMatrix S.x S.t S.θ S.c :=
  P.spectrum.integrated _ _ _ _ S.half S.ok

def gram : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (S.degree+1), wickGram (P.crossMatrix S.x S.t S.θ S.c) m (S.coeff m)

theorem gram_eq : S.wickSample.gram = S.gram := by
  rw [WickSample.gram,S.cross_eq]
  rfl

end Sample

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : ℤ → Submodule ℂ H} {R κ b : ℝ}

/-- Reduction to the endpoint approximation on actual finite Wick polynomials.
No density, frequency integral, cross positivity, or matrix norm bound is an input. -/
theorem testLimits [CompleteSpace E] (e : OrthonormalBasis (Index E) ℂ E)
    (hb : 0 < b) (J : Fock (Index E) ≃ₗᵢ[ℂ] H) (L : List (ShiftBlock M R κ))
    (h0 : J (vacuum _) ∈ M 0)
    (h : ∀ p : Polynomial E, ∃ y : H, ∀ k : ℕ, 0 < k → ∃ W : ℕ → P.Sample,
      Tendsto (fun l => (W l).gram) atTop
        (𝓝 (endpointGram (ShiftBlock.twist L) k (J (vacuum _))
          (J ((P.free hb.le).second (P.rawPolynomial e p))) y))) :
    ShiftBlock.TestLimits L := by
  apply P.testLimits_of_wick e hb J L h0
  intro p
  obtain ⟨y,hy⟩ := h p
  refine ⟨y,fun k hk => ?_⟩
  obtain ⟨W,hW⟩ := hy k hk
  refine ⟨fun l => (W l).wickSample,?_⟩
  simpa only [Sample.gram_eq] using hW

end Rings

end Ordered.MeridianDensity
end
