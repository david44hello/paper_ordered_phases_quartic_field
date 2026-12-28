-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalVarying
public import Mathlib.Algebra.Order.Star.Int
public import Ordered.Proofs.FinitePartsHeat

/-! Omitted images of the mass-one line kernel. We estimate finite
subsets before taking series. The statement uses only a semigroup
identity and a bound for the folded time density, in addition to the
line heat data. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace Ordered.Thermal.Varying

open Ordered.FiniteParts

variable {I : Type} [Fintype I] {H : ProductHeatData I} {N : ℕ} {B : ℝ}

/-- Time convolution at a half step and the time-circle supremum.
The constant B includes the factor from using time u/2. -/
structure Fold (H : ProductHeatData I) (N : ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  split : ∀ u > 0, ∀ n : ℤ, H.pTime u n =
    H.ε * ∑' j : ℤ, H.pTime (u/2) j * H.pTime (u/2) (n-j)
  bound : ∀ u > 0, ∀ m : ℤ, ∀ F : Finset ℤ,
    ∑ i ∈ F, H.pTime (u/2) (m + i*N) ≤ B * (1 + (Real.sqrt u)⁻¹)

namespace Fold

variable {u : ℝ}

def term (H : ProductHeatData I) (u : ℝ) (n j : ℤ) :=
  ((j:ℝ)*H.ε)^2 * H.pTime (u/2) j * H.pTime (u/2) (n-j)

theorem term_sum (H : ProductHeatData I) (hu : 0 < u) (n : ℤ) :
    Summable (term H u n) := by
  have hh := half_pos hu
  apply Summable.of_nonneg_of_le _ _ ((H.hpTime_mom2_sum _ hh).mul_right (1/H.ε))
  · intro j
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (H.hpTime_nn _ hh j)) (H.hpTime_nn _ hh _)
  · intro j
    exact mul_le_mul_of_nonneg_left (H.pTime_le_inv_eps hh _)
      (mul_nonneg (sq_nonneg _) (H.hpTime_nn _ hh _))

variable (W : Fold H N B)
include W

theorem far (hu : 0 < u) (n : ℤ) (hn : 1/2 ≤ |(n:ℝ) * H.ε|) :
    H.pTime u n ≤ 16 * H.ε * ∑' j, term H u n j := by
  have hh := half_pos hu
  let f (j : ℤ) := H.pTime (u/2) j * H.pTime (u/2) (n-j)
  let g := term H u n
  let e := Equiv.subLeft n
  have hg : Summable g := term_sum _ hu _
  have he : Summable (fun j => g (e j)) := e.summable_iff.mpr hg
  have hb (j) : f j ≤ 8 * (g j + g (e j)) := by
    have hsq : 1 ≤ 8 * (((j:ℝ)*H.ε)^2 + (((n-j:ℤ):ℝ)*H.ε)^2) := by
      push_cast
      have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hn 2
      rw [sq_abs] at h₁
      nlinarith [sq_nonneg ((2*(j:ℝ)-(n:ℝ))*H.ε)]
    have hnn : 0 ≤ f j := mul_nonneg (H.hpTime_nn _ hh _) (H.hpTime_nn _ hh _)
    calc
      f j ≤ 8 * (((j:ℝ)*H.ε)^2 + (((n-j:ℤ):ℝ)*H.ε)^2) * f j :=
        le_mul_of_one_le_left hnn hsq
      _ = _ := by
        simp only [f,g,e,term,Equiv.subLeft_apply,sub_sub_cancel]
        ring
  have hf : Summable f := Summable.of_nonneg_of_le (fun _ =>
    mul_nonneg (H.hpTime_nn _ hh _) (H.hpTime_nn _ hh _)) hb ((hg.add he).mul_left 8)
  have ht := hf.tsum_le_tsum hb ((hg.add he).mul_left 8)
  rw [tsum_mul_left,hg.tsum_add he,e.tsum_eq] at ht
  rw [W.split u hu]
  exact (mul_le_mul_of_nonneg_left ht H.hε_pos.le).trans_eq (by unfold g; ring)

theorem far_sum (hu : 0 < u) (m : ℤ) (F : Finset ℤ)
    (hd : ∀ i ∈ F, 1/2 ≤ |((m+i*N:ℤ):ℝ) * H.ε|) :
    ∑ i ∈ F, H.pTime u (m+i*N) ≤ 16 * u * (B * (1 + (Real.sqrt u)⁻¹)) := by
  let D := B * (1 + (Real.sqrt u)⁻¹)
  let q (j : ℤ) := ((j:ℝ)*H.ε)^2 * H.pTime (u/2) j
  have hh := half_pos hu
  have hB := W.pos
  have hD : 0 ≤ D := by unfold D; positivity
  have ht (i) (_ : i ∈ F) : Summable (term H u (m+i*N)) := term_sum H hu _
  have hq : Summable q := H.hpTime_mom2_sum _ hh
  have he (j : ℤ) : ∑ i ∈ F, term H u (m+i*N) j ≤ q j * D := by
    unfold term
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (H.hpTime_nn _ hh _))
    simpa only [add_sub_right_comm m _ j,D] using
      (show ∑ i ∈ F, H.pTime (u/2) (m-j+i*N) ≤ D from W.bound u hu (m-j) F)
  calc
    _ ≤ ∑ i ∈ F, 16 * H.ε * ∑' j, term H u (m+i*N) j :=
      Finset.sum_le_sum fun i hi => W.far hu _ (hd i hi)
    _ = 16 * H.ε * ∑' j, ∑ i ∈ F, term H u (m+i*N) j := by
      rw [← Finset.mul_sum,Summable.tsum_finsetSum ht]
    _ ≤ 16 * H.ε * ∑' j, q j * D :=
      mul_le_mul_of_nonneg_left ((summable_sum ht).tsum_le_tsum he (hq.mul_right _))
        (mul_nonneg (by norm_num) H.hε_pos.le)
    _ ≤ _ := by
      rw [tsum_mul_right,← mul_assoc,mul_assoc (16:ℝ)]
      have hq' : H.ε * (∑' j, q j) ≤ u :=
        (H.hpTime_mom2_le _ hh).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' (by norm_num)) hD

omit W in
theorem scalar (hu : 0 < u) {C : ℝ} (hb : 0 < B) (hc : 0 < C) :
    Real.exp (-1*u) * (16*u*(B * (1+(Real.sqrt u)⁻¹)) * (C*(1+u⁻¹))) ≤
      (8*B*C)*(2*(u+1)*Real.exp (-u) +
        Real.exp 1*(2*(Real.sqrt u + 1/Real.sqrt u)*Real.exp (-Real.sqrt u))) := by
  have hs := Real.sqrt_pos.mpr hu
  have hsq := Real.sq_sqrt hu.le
  have he : Real.exp (-u) ≤ Real.exp 1 * Real.exp (-Real.sqrt u) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [sq_nonneg (Real.sqrt u - 1/2)]
  calc
    _ = (8*B*C)*(2*(u+1)*Real.exp (-u) +
        (2*(Real.sqrt u + 1/Real.sqrt u))*Real.exp (-u)) := by
        rw [neg_one_mul]
        field_simp
        ring_nf
        simp only [hsq]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add_right
      rw [mul_left_comm (Real.exp 1)]
      exact mul_le_mul_of_nonneg_left he (by positivity)

def allowance (B C : ℝ) := 8*B*C*(4+Real.exp 1*12)

theorem images (x y : I) (m : ℤ) (F : Finset ℤ)
    (hd : ∀ i ∈ F, 1/2 ≤ |((m+i*N:ℤ):ℝ) * H.ε|) :
    ∑ i ∈ F, H.lineGreen 1 x y (m+i*N) ≤ allowance B H.C_sp := by
  let f := fun (i : ℤ) (u : ℝ) => Real.exp (-1*u) * H.pProd u x y (m+i*N)
  have hf (i) (_ : i ∈ F) : IntegrableOn (f i) (Ioi 0) :=
    H.integrableOn_lineGreen_integrand zero_lt_one _ _ _
  have hj := integral_Ioi_two_mul_add_one_exp.1
  have hk := integral_Ioi_two_mul_sqrt_add_inv_exp_sqrt.1.const_mul (Real.exp 1)
  change ∑ i ∈ F, ∫ u in Ioi (0:ℝ), f i u ≤ _
  rw [← integral_finsetSum _ hf]
  refine le_trans (integral_mono_ae (integrable_finsetSum F hf)
    ((hj.add hk).const_mul (8*B*H.C_sp)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h₀ : 0 < u := hu
    simp only [f,ProductHeatData.pProd,← Finset.mul_sum,← Finset.sum_mul,Pi.add_apply]
    apply le_trans _ (scalar h₀ W.pos H.hC_sp_pos)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (W.far_sum h₀ m F hd)
      (H.hpSpace_le _ h₀ _ _) (H.hpSpace_nn _ h₀ _ _)
      (by have := W.pos; positivity)) (Real.exp_pos _).le
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hj hk,integral_const_mul,
      integral_Ioi_two_mul_add_one_exp.2,integral_Ioi_two_mul_sqrt_add_inv_exp_sqrt.2]
    exact le_rfl

omit W in
theorem line_nonneg (H : ProductHeatData I) (x y : I) (m : ℤ) :
    0 ≤ H.lineGreen 1 x y m := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (H.hpTime_nn _ hu _) (H.hpSpace_nn _ hu _ _))

omit W in
theorem away (hP : 1 ≤ (N : ℝ)*H.ε) {m i : ℤ} (hm : 2*|m| ≤ (N:ℤ)) (hi : i ≠ 0) :
    1/2 ≤ |((m+i*N:ℤ):ℝ)*H.ε| := by
  have ha : (N:ℤ) ≤ |i * (N:ℤ)| := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg N)]
    exact le_mul_of_one_le_left (Int.natCast_nonneg N) (Int.one_le_abs hi)
  have ht := abs_sub_le (m+i*N) 0 m
  rw [add_sub_cancel_left,sub_zero,zero_sub,abs_neg] at ht
  have hx : (N:ℝ) ≤ 2 * |((m+i*N:ℤ):ℝ)| := by
    exact_mod_cast (show (N:ℤ) ≤ 2*|m+i*N| by omega)
  have he := mul_le_mul_of_nonneg_right hx H.hε_pos.le
  rw [abs_mul,abs_of_pos H.hε_pos]
  linarith

theorem omitted (hP : 1 ≤ (N:ℝ)*H.ε) (x y : I) {m : ℤ} (hm : 2*|m| ≤ (N:ℤ)) :
    (∑' i : ℤ, if i = 0 then 0 else H.lineGreen 1 x y (m+i*N)) ≤
      allowance B H.C_sp := by
  apply Real.tsum_le_of_sum_le
  · intro i
    simp only [Pi.zero_apply]
    split <;> first | exact le_rfl | exact line_nonneg _ _ _ _
  intro F
  have he : ∑ i ∈ F, (if i = (0:ℤ) then 0 else H.lineGreen 1 x y (m+i*N)) =
      ∑ i ∈ F.erase 0, H.lineGreen 1 x y (m+i*N) := by
    have hs : F.erase 0 = F.filter (fun i => i ≠ 0) := by ext i; simp [and_comm]
    rw [hs,Finset.sum_filter]
    simp only [ne_eq,ite_not]
  rw [he]
  exact W.images x y m _ (fun _ hi => away hP hm (Finset.mem_erase.mp hi).1)

end Fold
end Ordered.Thermal.Varying
end
