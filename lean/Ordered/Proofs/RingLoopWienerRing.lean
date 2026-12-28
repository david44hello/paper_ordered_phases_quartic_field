-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWienerModes
public import Ordered.Proofs.RingLoopFrame

/-! Section 22. The real eigenvectors of the ring model give an adapted
basis of the first chaos. Its coefficients on a smeared ring direction
are the coefficients of the smeared physical field. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

variable {n : ℕ} {R b : ℝ}

/-- Complexification of a real ring vector. -/
def lift (x : Radial n) : Ring n := WithLp.toLp 2 fun i => (x i : ℂ)

theorem lift_apply (x : Radial n) (i : Fin n) : lift x i = (x i : ℂ) := rfl

theorem lift_inner (x y : Radial n) : ⟪lift x,lift y⟫_ℂ = ((⟪x,y⟫_ℝ : ℝ) : ℂ) := by
  rw [PiLp.inner_apply,inner_real,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply',lift_apply,lift_apply,Complex.conj_ofReal,Complex.ofReal_mul]

theorem lift_add (x y : Radial n) : lift (x+y) = lift x + lift y := by
  ext i
  simp [lift]

theorem lift_smul (c : ℝ) (x : Radial n) : lift (c • x) = (c : ℂ) • lift x := by
  ext i
  simp [lift]

theorem complexify_lift (L : Radial n →ₗ[ℝ] Radial n) (x : Radial n) :
    complexify L (lift x) = lift (L x) := by
  ext i
  have hx := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
  have hL : (L x) i = ∑ j, L (EuclideanSpace.single j 1) i * x j := by
    conv_lhs => rw [← hx]
    rw [map_sum]
    simp only [map_smul,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  rw [lift_apply,hL,complexify,Matrix.toLpLin_apply]
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,lift]
  push_cast
  rfl

variable (P : Model n R b)

/-- The complexified eigenbasis at a longitude mode. -/
def realFamily (k : ℤ) (j : Index (Ring n)) : Ring n :=
  lift (P.M.vec |(k:ℝ)| (level n j))

theorem realFamily_orthonormal (k : ℤ) : Orthonormal ℂ (realFamily P k) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [realFamily,realFamily,lift_inner,orthonormal_iff_ite.mp (P.M.vec |(k:ℝ)|).orthonormal]
  simp only [(level n).injective.eq_iff]
  split_ifs <;> simp

def realBasis (k : ℤ) : OrthonormalBasis (Index (Ring n)) ℂ (Ring n) :=
  OrthonormalBasis.mk (realFamily_orthonormal P k)
    ((realFamily_orthonormal P k).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge

theorem realBasis_apply (k : ℤ) (j : Index (Ring n)) :
    realBasis P k j = lift (P.M.vec |(k:ℝ)| (level n j)) := by
  rw [realBasis,OrthonormalBasis.coe_mk]
  rfl

theorem pencil_lift (k : ℤ) (x : Radial n) :
    (pencil P).pencil k (lift x) = lift (P.M.pencil |(k:ℝ)| x) := by
  change complexify (RingModes.B R n) (lift x) +
    (((k:ℝ)^2 : ℝ) : ℂ) • complexify (RingModes.D R n) (lift x) =
    lift (RingModes.B R n x + |(k:ℝ)|^2 • RingModes.D R n x)
  rw [complexify_lift,complexify_lift,lift_add,lift_smul,sq_abs]

theorem realBasis_spectral (k : ℤ) (i j : Index (Ring n))
    (h : ⟪(pencil P).basis k i,realBasis P k j⟫_ℂ ≠ 0) :
    (pencil P).omega k i = (pencil P).omega k j := by
  have hb : (pencil P).pencil k ((pencil P).basis k i) =
      ((pencil P).eigen k i : ℂ) • (pencil P).basis k i :=
    ((pencil P).symmetric k).apply_eigenvectorBasis rfl i
  have hr : (pencil P).pencil k (realBasis P k j) =
      (P.M.eig (level n j) |(k:ℝ)| : ℂ) • realBasis P k j := by
    rw [realBasis_apply,pencil_lift,P.M.apply_vec,lift_smul]
  have hs := (pencil P).symmetric k ((pencil P).basis k i) (realBasis P k j)
  rw [hb,hr,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hs
  have he : (pencil P).eigen k i = P.M.eig (level n j) |(k:ℝ)| :=
    Complex.ofReal_injective (mul_right_cancel₀ h hs)
  rw [omega_eq P.pos P.rings k j,Rings.omega,he]
  rfl

theorem basis_coordinate (k : ℤ) (i j : Index (Ring n)) :
    ⟪realBasis P k j,ringBasis n i⟫_ℂ = (P.M.vec |(k:ℝ)| (level n j) (site n i) : ℂ) := by
  rw [realBasis_apply,ringBasis,OrthonormalBasis.reindex_apply,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right,one_mul]
  exact Complex.conj_ofReal _

/-- The real eigenbases of the model. -/
def eigenbasis : Wiener.Eigen (pencil P) (ringBasis n) where
  r := realBasis P
  even k := by
    have h : realFamily P (-k) = realFamily P k := by
      funext j
      rw [realFamily,realFamily,Int.cast_neg,abs_neg]
    simp only [realBasis,h]
  spectral := realBasis_spectral P
  real k i j := by
    rw [basis_coordinate]
    exact Complex.conj_ofReal _

theorem smear_coeff (f : Smear) (k : ℤ) :
    f.coeff k = ((∫ t, f.f t * Real.cos (k*t) : ℝ) : ℂ) -
      ((∫ t, f.f t * Real.sin (k*t) : ℝ) : ℂ) * Complex.I := by
  have hc : Integrable (fun t : ℝ => f.f t * Real.cos (k*t)) :=
    f.integrable.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => Real.abs_cos_le_one _)
  have hs : Integrable (fun t : ℝ => f.f t * Real.sin (k*t)) :=
    f.integrable.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => Real.abs_sin_le_one _)
  have he : (∫ t : ℝ, f.f t • MeridianDensity.wave k t) = ((∫ t, f.f t * Real.cos (k*t) : ℝ) : ℂ) +
      ((∫ t, f.f t * Real.sin (k*t) : ℝ) : ℂ) * Complex.I := by
    rw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_mul_const,
      ← integral_add hc.ofReal (hs.ofReal.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [MeridianDensity.wave,show (t:ℂ) * k * Complex.I = ((k*t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I,Complex.real_smul]
    push_cast
    ring
  rw [Smear.coeff,he,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem smear_angular (f : Smear) (k : ℤ) : (∫ θ in (0:ℝ)..π, f.f θ * angular k θ) =
    if k = 0 then ∫ t, f.f t else
      if 0 < k then √2 * ∫ t, f.f t * Real.cos (k*t)
      else -(√2 * ∫ t, f.f t * Real.sin (k*t)) := by
  have hsub : Function.support (fun θ => f.f θ * angular k θ) ⊆ Ioc 0 π := by
    refine (Function.support_mul_subset_left _ _).trans ((subset_tsupport _).trans ?_)
    exact f.half.trans Ioo_subset_Ioc_self
  rw [intervalIntegral.integral_eq_integral_of_support_subset hsub]
  unfold angular
  split_ifs
  · simp only [mul_one]
  · rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  · rw [← integral_const_mul,← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [Real.sin_neg]
    ring

theorem weight_zero (k : ℤ) (j : Index (Ring n)) :
    (pencil P).weight 0 k j = (√(2*P.omega (k,level n j)))⁻¹ := by
  rw [Rings.weight,omega_eq P.pos P.rings k j,neg_zero,zero_mul,Real.exp_zero,one_div]
  rfl

theorem amplitude_weight (k : ℤ) (j i : Index (Ring n)) :
    √(Charts.Latitude.weight R (site n i)) * amplitude P (k,level n j) (site n i) =
      (√(2*π))⁻¹ * ((pencil P).weight 0 k j * P.M.vec |(k:ℝ)| (level n j) (site n i)) := by
  have hw : √(Charts.Latitude.weight R (site n i)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Charts.Latitude.weight_pos P.pos _)).ne'
  have hx : ⟪P.data.x (site n i),P.M.vec |(k:ℝ)| (level n j)⟫_ℝ = (√(2*π))⁻¹ *
      (P.M.vec |(k:ℝ)| (level n j) (site n i) / √(Charts.Latitude.weight R (site n i))) :=
    probe_apply R (site n i) _
  rw [weight_zero,amplitude,hx]
  field_simp

/-- The chaos coefficient of a smeared ring direction, in physical units. -/
theorem axis_direction (f : Smear) (i : Index (Ring n)) (k : ℤ) (j : Index (Ring n)) :
    ⟪(eigenbasis P).axis k j,OU.direction (pencil P) (ringBasis n) false (f,i)⟫_ℂ =
      ((√(Charts.Latitude.weight R (site n i)) *
        (amplitude P (k,level n j) (site n i) * ∫ θ in (0:ℝ)..π, f.f θ * angular k θ) : ℝ) : ℂ) := by
  let v := OU.direction (pencil P) (ringBasis n) false (f,i)
  have hv (l : ℤ) : v l = (((√(2*π))⁻¹ : ℝ) * f.coeff l : ℂ) •
      (pencil P).raw (ringBasis n) l (ringBasis n i) := by
    change (Real.sqrt (2*π) : ℂ)⁻¹ • (f.coeff l • (pencil P).raw (ringBasis n) l (ringBasis n i)) = _
    rw [smul_smul,Complex.ofReal_inv]
  have hq (l : ℤ) := (eigenbasis P).single_raw l j i _ v (hv l)
  have hc (l : ℤ) : ⟪(eigenbasis P).r l j,ringBasis n i⟫_ℂ =
      (P.M.vec |(l:ℝ)| (level n j) (site n i) : ℂ) := basis_coordinate P l i j
  have h₂ : Wiener.Eigen.amplitude * 2 = ((√2 : ℝ) : ℂ) := by
    rw [Wiener.Eigen.amplitude,← Complex.ofReal_inv]
    norm_cast
    rw [inv_mul_eq_div,div_eq_iff (by positivity),Real.mul_self_sqrt (by norm_num)]
  rw [← mul_assoc,amplitude_weight,smear_angular]
  change ⟪(eigenbasis P).axis k j,v⟫_ℂ = _
  rcases lt_trichotomy k 0 with hk|rfl|hk
  · rw [(eigenbasis P).inner_neg hk,hq,hq,hc,hc,Wiener.weight_neg,Int.cast_neg,abs_neg,
      smear_coeff,smear_coeff,ite_eq_right hk.ne,ite_eq_right (not_lt.mpr hk.le)]
    simp only [Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg,mul_neg,integral_neg]
    push_cast
    rw [← h₂]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [(eigenbasis P).axis_zero,hq,hc,smear_coeff,ite_eq_left rfl]
    simp only [Int.cast_zero,zero_mul,Real.cos_zero,Real.sin_zero,mul_one,mul_zero,integral_zero]
    push_cast
    ring
  · rw [(eigenbasis P).inner_pos hk,hq,hq,hc,hc,Wiener.weight_neg,Int.cast_neg,abs_neg,
      smear_coeff,smear_coeff,ite_eq_right hk.ne',ite_eq_left hk]
    simp only [Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg,mul_neg,integral_neg]
    push_cast
    rw [← h₂]
    ring

end Ordered.RingLoop
end
