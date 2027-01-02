-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! A real operator and its entrywise complexification in the standard
coordinates: symmetry, the quadratic form, and the ordered eigenvalues. -/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace Ordered.RingLoop.Spectrum

variable {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

abbrev lift : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanLin (Matrix.of fun i j => ((L (EuclideanSpace.single j 1) i : ℝ) : ℂ))

def re (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (x i).re
def im (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (x i).im

theorem entries (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    L x i = ∑ j, L (EuclideanSpace.single j 1) i * x j := by
  have h : x = ∑ j, x j • EuclideanSpace.single j (1:ℝ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [h]
  simp [mul_comm]

theorem lift_apply (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    lift L x i = ∑ j, ((L (EuclideanSpace.single j 1) i : ℝ) : ℂ) * x j := by
  simp [Matrix.toLpLin_apply,Matrix.mulVec,dotProduct]

theorem lift_re (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (lift L x i).re = L (re x) i := by
  rw [lift_apply,entries L (re x),Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _

theorem lift_im (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (lift L x i).im = L (im x) i := by
  rw [lift_apply,entries L (im x),Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul _ _

theorem norm_split (x : EuclideanSpace ℂ (Fin n)) : ‖x‖^2 = ‖re x‖^2 + ‖im x‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm,Complex.normSq_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq,sq]
  rfl

theorem form_split (x : EuclideanSpace ℂ (Fin n)) :
    (⟪x,lift L x⟫_ℂ).re = ⟪L (re x),re x⟫_ℝ + ⟪L (im x),im x⟫_ℝ := by
  simp only [PiLp.inner_apply,Complex.re_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := lift_re L x i
  have h₂ := lift_im L x i
  simp only [RCLike.inner_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    conj_trivial] at *
  rw [h₁,h₂]
  change _ = (x i).re * _ + (x i).im * _
  ring

theorem lift_add_smul (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    lift (L + r • K) = lift L + (r:ℂ) • lift K := by
  ext x i
  rw [LinearMap.add_apply,LinearMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,lift_apply,
    lift_apply,lift_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.add_apply,LinearMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
  ring

variable {L}

theorem lift_symmetric (h : L.IsSymmetric) : (lift L).IsSymmetric := by
  rw [Matrix.isSymmetric_toEuclideanLin_iff]
  ext i j
  have hh := h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left] at hh
  simp only [conj_trivial,one_mul] at hh
  simp [Matrix.conjTranspose_apply,hh]

theorem lift_lower {c : ℝ} (hc : ∀ x, c * ‖x‖^2 ≤ ⟪L x,x⟫_ℝ)
    (x : EuclideanSpace ℂ (Fin n)) : c * ‖x‖^2 ≤ (⟪x,lift L x⟫_ℂ).re := by
  rw [form_split,norm_split,mul_add]
  exact add_le_add (hc _) (hc _)

variable (L) in
theorem lift_charpoly : (lift L).charpoly = L.charpoly.map (algebraMap ℝ ℂ) := by
  let u := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  let v := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h : LinearMap.toMatrix u u (lift L) = (LinearMap.toMatrix v v L).map (algebraMap ℝ ℂ) := by
    ext i j
    simp [u,v,LinearMap.toMatrix_apply,Matrix.toLpLin_apply]
  rw [← LinearMap.charpoly_toMatrix (lift L) u,← LinearMap.charpoly_toMatrix L v,h,
    Matrix.charpoly_map]

/-- The descending eigenvalues agree, for any numbering by the same `Fin m`. -/
theorem eigen_eq (h : L.IsSymmetric) {K : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)}
    (hK : K.IsSymmetric) (e : K = lift L) {m : ℕ}
    (hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = m)
    (hk : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = m) :
    hK.eigenvalues hk = h.eigenvalues hm := by
  rw [← List.ofFn_inj,← LinearMap.IsSymmetric.sort_roots_charpoly_eq_eigenvalues,
    ← LinearMap.IsSymmetric.sort_roots_charpoly_eq_eigenvalues,e,lift_charpoly,
    h.splits_charpoly.roots_map,Multiset.map_map]
  congr 1

theorem eigen_cast (h : L.IsSymmetric) {K : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)}
    (hK : K.IsSymmetric) (e : K = lift L)
    (r : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))) :
    hK.eigenvalues rfl i = h.eigenvalues rfl (finCongr r i) := by
  have hh (m : ℕ) (hk : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = m)
      (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)))) :
      hK.eigenvalues rfl i = hK.eigenvalues hk (finCongr hk i) := by
    subst hk
    rfl
  rw [hh _ r i,eigen_eq h hK e rfl r]

end Ordered.RingLoop.Spectrum
end
