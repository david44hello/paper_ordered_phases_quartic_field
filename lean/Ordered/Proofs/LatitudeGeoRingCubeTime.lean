-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalRing

/-! The line kernel times the time separation is bounded. Split the time walk at half time, and integrate the smaller of the two heat bounds. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace Ordered.LineWalk

open Thermal FiniteParts

variable {ε u : ℝ}

theorem heat_displacement (he : 0 < ε) (hu : 0 < u) (n : ℤ) :
    ((n:ℝ)*ε)^2 * heat ε u n ≤ 24*u*(1+(√u)⁻¹) := by
  have hh := half_pos hu
  let q (j : ℤ) := ((j:ℝ)*ε)^2 * heat ε (u/2) j
  let M := 3*(1+(√(u/2))⁻¹)
  have hM : 0 < M := by unfold M; positivity
  have h0 (j : ℤ) : 0 ≤ heat ε (u/2) j := nonneg he hh.le j
  obtain ⟨hq,hq'⟩ := second_moment he hh.le
  have hr : HasSum (fun j => q (n-j)) (∑' j, q j) :=
    (Equiv.subLeft n).hasSum_iff.mpr hq.hasSum
  have hs := (semigroup he hh.le hh.le n).mul_left (((n:ℝ)*ε)^2)
  rw [add_halves] at hs
  have hb := (hq.hasSum.add hr).mul_left (2*M*ε)
  refine (hasSum_le (fun j => ?_) hs hb).trans ?_
  · have h1 : heat ε (u/2) j ≤ M := diagonal he hh j
    have h2 : heat ε (u/2) (n-j) ≤ M := diagonal he hh (n-j)
    have h3 : ((n:ℝ)*ε)^2 ≤ 2*(((j:ℝ)*ε)^2 + (((n-j:ℤ):ℝ)*ε)^2) := by
      push_cast
      nlinarith [sq_nonneg ((2*(j:ℝ)-(n:ℝ))*ε)]
    have h4 := mul_nonneg (h0 j) (h0 (n-j))
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg ((j:ℝ)*ε)) (h0 j))
    have h6 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (sq_nonneg (((n-j:ℤ):ℝ)*ε)) (h0 (n-j)))
    calc
      _ = ε * (((n:ℝ)*ε)^2 * (heat ε (u/2) j * heat ε (u/2) (n-j))) := by ring
      _ ≤ ε * (2*(((j:ℝ)*ε)^2 + (((n-j:ℤ):ℝ)*ε)^2) *
          (heat ε (u/2) j * heat ε (u/2) (n-j))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h4) he.le
      _ ≤ _ := by
        unfold q
        rw [show 2*M*ε*(((j:ℝ)*ε)^2*heat ε (u/2) j +
          (((n-j:ℤ):ℝ)*ε)^2*heat ε (u/2) (n-j)) = ε*(2*(((j:ℝ)*ε)^2*heat ε (u/2) j*M +
          (((n-j:ℤ):ℝ)*ε)^2*heat ε (u/2) (n-j)*M)) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) he.le
  · have h7 : ε * (∑' j, q j) ≤ u := hq'.trans_eq (by ring)
    have h8 : (√(u/2))⁻¹ ≤ 2*(√u)⁻¹ := by
      rw [Real.sqrt_div hu.le,inv_div,div_eq_mul_inv]
      have h : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
      exact mul_le_mul_of_nonneg_right h (by positivity)
    have h9 : 0 ≤ (√u)⁻¹ := by positivity
    have hm : M ≤ 6*(1+(√u)⁻¹) := by unfold M; linarith
    calc
      _ = 4*M*(ε * ∑' j, q j) := by ring
      _ ≤ 4*M*u := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 4*(6*(1+(√u)⁻¹))*u := by gcongr
      _ = _ := by ring

/-- The two bounds together, against the spatial heat bound. -/
theorem heat_weighted (he : 0 < ε) (hu : 0 < u) (n : ℤ) {D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hd : D^2 = ((n:ℝ)*ε)^2) :
    D * (heat ε u n * (C*(1+u⁻¹))) ≤ 81*C*(D + D/(√u*(D^2+u))) := by
  have hs := sqrt_pos.mpr hu
  have hsq := sq_sqrt hu.le
  have h1 := diagonal he hu n
  have h2 := heat_displacement he hu n
  rw [← hd] at h2
  generalize √u = s at *
  subst hsq
  have h3 : heat ε (s^2) n * (D^2+s^2) ≤ 27*(s*(s+1)) := by
    have h4 : s^2*(1+s⁻¹) = s*(s+1) := by field_simp
    have h5 := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
    linarith
  have h6 : heat ε (s^2) n ≤ 27*(s*(s+1))/(D^2+s^2) := (le_div_iff₀ (by positivity)).mpr h3
  have h7 : 27*(s*(s+1))/(D^2+s^2) * (1+(s^2)⁻¹) ≤ 81*(1+1/(s*(D^2+s^2))) := by
    rw [show 27*(s*(s+1))/(D^2+s^2) * (1+(s^2)⁻¹) =
      27*((s+1)*(s^2+1))/(s*(D^2+s^2)) by field_simp,
      show 81*(1+1/(s*(D^2+s^2))) = 81*(s*(D^2+s^2)+1)/(s*(D^2+s^2)) by field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg (add_nonneg hs.le zero_le_one) (sq_nonneg (s-1)),
      mul_nonneg hs.le (sq_nonneg D)]
  calc
    _ = D*C*(heat ε (s^2) n * (1+(s^2)⁻¹)) := by ring
    _ ≤ D*C*(27*(s*(s+1))/(D^2+s^2) * (1+(s^2)⁻¹)) := by gcongr
    _ ≤ D*C*(81*(1+1/(s*(D^2+s^2)))) := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

theorem arctan_integral {D : ℝ} (hD : 0 < D) :
    IntegrableOn (fun u => D/(√u*(D^2+u))) (Ioi 0) ∧
      ∫ u in Ioi (0:ℝ), D/(√u*(D^2+u)) = π := by
  have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivAt (fun u => 2*arctan (√u/D)) (D/(√u*(D^2+u))) u := by
    intro u hu
    have h0 : 0 < u := hu
    have hs := sqrt_pos.mpr h0
    have hsq := sq_sqrt h0.le
    convert (((hasDerivAt_sqrt h0.ne').div_const D).arctan.const_mul 2) using 1
    rw [div_pow,hsq]
    field_simp
  have hc : ContinuousWithinAt (fun u => 2*arctan (√u/D)) (Ici 0) 0 :=
    (by fun_prop : Continuous (fun u => 2*arctan (√u/D))).continuousWithinAt
  have hp : ∀ u ∈ Ioi (0:ℝ), 0 ≤ D/(√u*(D^2+u)) := by
    intro u hu
    have h0 : 0 < u := hu
    positivity
  have ht : Tendsto (fun u => 2*arctan (√u/D)) atTop (𝓝 π) := by
    have h := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (Real.tendsto_sqrt_atTop.atTop_div_const hD)
    simpa only [Function.comp_def,mul_div_cancel₀ π (two_ne_zero' ℝ)] using h.const_mul 2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp ht,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp ht]
  simp

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
  {p : ℝ → I → I → ℝ} {C : ℝ}

/-- The mass-one line kernel is at most a constant over the time separation. -/
theorem green_displacement (he : 0 < ε) (h : SpatialGraphHeat w L p C) (x y : I) (n : ℤ) :
    |(n:ℝ)*ε| * (productHeatData he h).lineGreen 1 x y n ≤ 81*C*(|(n:ℝ)*ε| + π) := by
  let H := productHeatData he h
  have hC := h.hC₀
  let D := |(n:ℝ)*ε|
  rcases (abs_nonneg ((n:ℝ)*ε)).eq_or_lt with h0 | hD
  · rw [← h0]
    have := pi_pos
    simp only [zero_mul,zero_add]
    positivity
  obtain ⟨hi,hv⟩ := arctan_integral hD
  have h1 : IntegrableOn (fun u => exp (-1*u) * D) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).mul_const D
  have h2 : ∫ u in Ioi (0:ℝ), exp (-1*u) * D = D := by
    rw [integral_mul_const,integral_exp_mul_Ioi (by norm_num)]
    simp
  change D * ∫ u in Ioi (0:ℝ), exp (-1*u) * H.pProd u x y n ≤ _
  rw [← integral_const_mul]
  refine (setIntegral_mono_on ((H.integrableOn_lineGreen_integrand zero_lt_one x y n).const_mul D)
    ((h1.add hi).const_mul (81*C)) measurableSet_Ioi fun u hu => ?_).trans_eq ?_
  · have h0 : 0 < u := hu
    have he1 : exp (-1*u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have ht := H.hpTime_nn u h0 n
    have hb : H.pProd u x y n ≤ heat ε u n * (C*(1+u⁻¹)) :=
      mul_le_mul_of_nonneg_left (H.hpSpace_le u h0 x y) ht
    have hw := heat_weighted he h0 n hD hC.le (sq_abs _)
    have hz : 0 ≤ D/(√u*(D^2+u)) := by positivity
    simp only [Pi.add_apply]
    calc
      _ = exp (-1*u) * (D * H.pProd u x y n) := by ring
      _ ≤ exp (-1*u) * (81*C*(D + D/(√u*(D^2+u)))) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact (mul_le_mul_of_nonneg_left hb hD.le).trans hw
      _ = 81*C*(exp (-1*u)*D + exp (-1*u)*(D/(√u*(D^2+u)))) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [mul_le_of_le_one_left hz he1]
  · rw [integral_const_mul,integral_add' h1 hi,h2,hv]

end Ordered.LineWalk
end
