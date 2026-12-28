-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.Foundations
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.PiTensorProduct

/-!
# Finite real diagonalization and the free Gaussian integral
Determine the
volume factor of the mode transform by applying it also to the site
mass form. This keeps all factors of the physical cell volumes.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Real MeasureTheory Finset Thermal
open scoped ENNReal NNReal

variable {I K : Type} [Fintype I] [Fintype K]

def gauss (d : I → ℝ) (x : I → ℝ) := exp (-(∑ i, d i * x i ^ 2) / 2)
def volumeScale (d : I → ℝ) := ∏ i, sqrt (2 * π / d i)
def freeEnergy (w : I → ℝ) (L : I → I → ℝ) (x : I → ℝ) :=
  (∑ i, w i * x i * (x i + matAct L x i)) / 2
def freeDensity (w : I → ℝ) (L : I → I → ℝ) (x : I → ℝ) :=
  exp (-freeEnergy w L x)

theorem integral_gauss (d : I → ℝ) : (∫ x, gauss d x) = volumeScale d := by
  have he (x : I → ℝ) : gauss d x = ∏ i, exp (-(d i/2) * x i ^ 2) := by
    rw [gauss, ← Real.exp_sum, ← sum_neg_distrib, Finset.sum_div]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [funext he, integral_fintype_prod_volume_eq_prod
    (E := fun _ : I => ℝ) (fun i t => exp (-(d i/2) * t^2))]
  exact prod_congr rfl fun i _ => by rw [integral_gaussian]; congr 1; ring

theorem volumeScale_pos {d : I → ℝ} (hd : ∀ i, 0 < d i) :
    0 < volumeScale d :=
  Finset.prod_pos fun i _ => sqrt_pos.mpr (div_pos (by positivity) (hd i))

theorem volumeScale_eq (d : I → ℝ) :
    volumeScale d = volumeScale (fun _ : I => 1) * ∏ i, (sqrt (d i))⁻¹ := by
  rw [volumeScale, volumeScale, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    rw [sqrt_div (by positivity), div_one, div_eq_mul_inv]

/-- A real orthonormal eigenbasis for the massive operator 1 + L
relative to the weights w. -/
structure Modes [DecidableEq I] [DecidableEq K] (w : I → ℝ) (L : I → I → ℝ) (d : K → ℝ) where
  v : K → I → ℝ
  hw : ∀ i, 0 < w i
  hd : ∀ k, 0 < d k
  orth : ∀ k l, ∑ i, w i * v k i * v l i = if k = l then 1 else 0
  full : ∀ i j, ∑ k, v k i * v k j = if i = j then (w i)⁻¹ else 0
  eig : ∀ k i, v k i + matAct L (v k) i = d k * v k i

namespace Modes

variable [DecidableEq I] [DecidableEq K]
  {w : I → ℝ} {L : I → I → ℝ} {d : K → ℝ} (A : Modes w L d)

def coeff : (I → ℝ) ≃ₗ[ℝ] (K → ℝ) where
  toFun x k := ∑ i, w i * A.v k i * x i
  invFun y i := ∑ k, y k * A.v k i
  map_add' x y := by
    funext k
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a x := by
    funext k
    simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  left_inv x := by
    funext i
    simp only [Finset.sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ j, w j * x j * ∑ k, A.v k i * A.v k j := by
        simp only [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by simp [A.full, mul_ite]; field_simp [(A.hw i).ne']
  right_inv y := by
    funext k
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ l, y l * ∑ i, w i * A.v k i * A.v l i := by
        simp only [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by simp [A.orth, mul_ite]

theorem reconstruct (x : I → ℝ) (i : I) : ∑ k, A.coeff x k * A.v k i = x i :=
  congrFun (A.coeff.symm_apply_apply x) i

theorem pairing (x : I → ℝ) (y : K → ℝ) :
    (∑ i, w i * x i * ∑ k, y k * A.v k i) = ∑ k, y k * A.coeff x k := by
  change _ = ∑ k, y k * ∑ i, w i * A.v k i * x i
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem parseval (x : I → ℝ) : ∑ i, w i * x i ^ 2 = ∑ k, (A.coeff x k)^2 := by
  simpa only [reconstruct, sq,mul_assoc] using A.pairing x (A.coeff x)

theorem apply_op (x : I → ℝ) (i : I) :
    x i + matAct L x i = ∑ k, (d k * A.coeff x k) * A.v k i := by
  have he : matAct L x i = ∑ k, A.coeff x k * matAct L (A.v k) i := by
    simp only [matAct, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_lhs => rhs; rw [← A.reconstruct x j]
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [he]
  conv_lhs => lhs; rw [← A.reconstruct x i]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_add, A.eig]; ring

theorem mass_eq (x : I → ℝ) :
    gauss w x = gauss (fun _ : K => 1) (A.coeff x) := by
  simp only [gauss,one_mul,A.parseval]

theorem diagonal (x : I → ℝ) : freeDensity w L x = gauss d (A.coeff x) := by
  have he := A.pairing x (fun k => d k * A.coeff x k)
  simp only [freeDensity,freeEnergy,gauss,A.apply_op]
  rw [he]
  simp only [mul_assoc,sq,neg_div]

/-- The two sides use the same linear change of coordinates. -/
theorem volume_change : ∃ c : ℝ, ∀ a : K → ℝ,
    (∫ x : I → ℝ, gauss a (A.coeff x)) = c * volumeScale a := by
  let μ := (volume : Measure (I → ℝ)).map A.coeff
  let ν := (volume : Measure (K → ℝ))
  let _ : Measure.IsAddHaarMeasure μ := A.coeff.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  let c := Measure.addHaarScalarFactor μ ν
  have ha : μ = c • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  refine ⟨(c : ℝ), fun a => ?_⟩
  have hm : Measurable A.coeff := A.coeff.toContinuousLinearEquiv.continuous.measurable
  have hg : Continuous (gauss a) := by unfold gauss; fun_prop
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable]
  change (∫ y, gauss a y ∂μ) = _
  rw [ha, integral_smul_nnreal_measure]
  change (c:ℝ) * (∫ x, gauss a x) = _
  rw [integral_gauss]

include A in
theorem free_integral :
    (∫ x, freeDensity w L x) = volumeScale w * ∏ k, (sqrt (d k))⁻¹ := by
  obtain ⟨c,hc⟩ := A.volume_change
  have h1 := hc (fun _ => 1)
  simp_rw [← A.mass_eq] at h1
  rw [integral_gauss] at h1
  simp_rw [A.diagonal]
  rw [hc,volumeScale_eq d,← mul_assoc,← h1]

end Modes

end Ordered.RingModes
