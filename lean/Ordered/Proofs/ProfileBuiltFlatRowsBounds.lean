-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsGreen

/-! Bounds for the lattice Green function, uniform in the spacing and for masses in a compact set. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat
open LineWalk

/-- Physical position of a lattice site, in the maximum norm. -/
def pos (ε : ℝ) (z : Z) : X := fun d => (z d:ℝ)*ε

variable {q ε s κ K : ℝ}

theorem root_mul (hs : 0 < s) : s*((√s)⁻¹*(√s)⁻¹) = 1 := by
  have h := sqrt_pos.mpr hs
  have h2 := mul_self_sqrt hs.le
  field_simp
  nlinarith

theorem box_root (he : 0 < ε) (hs : 0 < s) (z : Z) : s*box ε s z ≤ (√s)⁻¹ := by
  have h0 := fun d => nonneg he hs.le (z d)
  have h1 := fun d => heat_root he hs (z d)
  have hr : 0 ≤ (√s)⁻¹ := by positivity
  calc
    _ ≤ s*((√s)⁻¹*(√s)⁻¹*(√s)⁻¹) := by
      unfold box
      have := h0 0; have := h0 1; have := h0 2
      gcongr
      · exact h1 0
      · exact h1 1
      · exact h1 2
    _ = s*((√s)⁻¹*(√s)⁻¹)*(√s)⁻¹ := by ring
    _ = _ := by rw [root_mul hs,one_mul]

theorem box_mesh (he : 0 < ε) (hs : 0 < s) (z : Z) : ε^2*box ε s z ≤ (√s)⁻¹ := by
  have hr : 0 ≤ (√s)⁻¹ := by positivity
  calc
    _ ≤ ε^2*(ε⁻¹*ε⁻¹*(√s)⁻¹) := by
      unfold box
      have := nonneg he hs.le (z 0); have := nonneg he hs.le (z 1); have := nonneg he hs.le (z 2)
      gcongr
      · exact heat_le_inv he hs.le _
      · exact heat_le_inv he hs.le _
      · exact heat_root he hs _
    _ = _ := by field_simp

theorem pos_sq (ε : ℝ) (z : Z) : ‖pos ε z‖^2 ≤ ((z 0:ℝ)*ε)^2 + ((z 1:ℝ)*ε)^2 + ((z 2:ℝ)*ε)^2 := by
  have h : ‖pos ε z‖ ≤ √(((z 0:ℝ)*ε)^2 + ((z 1:ℝ)*ε)^2 + ((z 2:ℝ)*ε)^2) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun d => ?_
    refine abs_le_sqrt ?_
    fin_cases d
    · change ((z 0:ℝ)*ε)^2 ≤ _
      nlinarith [sq_nonneg ((z 1:ℝ)*ε),sq_nonneg ((z 2:ℝ)*ε)]
    · change ((z 1:ℝ)*ε)^2 ≤ _
      nlinarith [sq_nonneg ((z 0:ℝ)*ε),sq_nonneg ((z 2:ℝ)*ε)]
    · change ((z 2:ℝ)*ε)^2 ≤ _
      nlinarith [sq_nonneg ((z 0:ℝ)*ε),sq_nonneg ((z 1:ℝ)*ε)]
  calc
    _ ≤ (√(((z 0:ℝ)*ε)^2 + ((z 1:ℝ)*ε)^2 + ((z 2:ℝ)*ε)^2))^2 := by gcongr
    _ = _ := sq_sqrt (by positivity)

theorem far_product {x a b c R : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hR : 0 ≤ R) (h1 : x*a ≤ 24*s*(1+R)) (h2 : b ≤ R) (h3 : c ≤ R) (hr : s*(R*R) = 1) :
    x*(a*b*c) ≤ 24*(1+R) := by
  calc
    x*(a*b*c) = (x*a)*(b*c) := by ring
    _ ≤ (24*s*(1+R))*(b*c) := by gcongr
    _ ≤ (24*s*(1+R))*(R*R) := by gcongr
    _ = 24*(1+R)*(s*(R*R)) := by ring
    _ = _ := by rw [hr,mul_one]

theorem box_far (he : 0 < ε) (hs : 0 < s) (z : Z) : ‖pos ε z‖^2*box ε s z ≤ 72*(1+(√s)⁻¹) := by
  have h0 := fun d => nonneg he hs.le (z d)
  have h1 := fun d => heat_root he hs (z d)
  have h2 := fun d => heat_displacement he hs (z d)
  have hr : 0 ≤ (√s)⁻¹ := by positivity
  have hm := root_mul hs
  have e0 := far_product hs (h0 1) (h0 2) hr (h2 0) (h1 1) (h1 2) hm
  have e1 := far_product hs (h0 0) (h0 2) hr (h2 1) (h1 0) (h1 2) hm
  have e2 := far_product hs (h0 0) (h0 1) hr (h2 2) (h1 0) (h1 1) hm
  refine (mul_le_mul_of_nonneg_right (pos_sq ε z) (box_nonneg he hs.le z)).trans ?_
  unfold box
  linarith

/-- All three bounds in one. -/
theorem box_bound (he : 0 < ε) (hs : 0 < s) (z : Z) :
    (ε^2 + ‖pos ε z‖^2 + s)*box ε s z ≤ 74*((√s)⁻¹*(1+√s)) := by
  have h1 := box_root he hs z
  have h2 := box_mesh he hs z
  have h3 := box_far he hs z
  have h4 : (√s)⁻¹*(1+√s) = (√s)⁻¹ + 1 := by
    have := sqrt_pos.mpr hs
    field_simp
  rw [h4]
  linarith

theorem power_integrable (hk : 0 < κ) {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun s => s^a*exp (-κ*s)) (Ioi 0) := by
  simpa only [rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow ha one_pos hk

theorem inv_root (hs : 0 < s) : (√s)⁻¹ = s^(-(1/2):ℝ) := by rw [sqrt_eq_rpow,rpow_neg hs.le]

def weight (κ s : ℝ) := exp (-κ*s)*((√s)⁻¹*(1+√s))

theorem weight_nonneg (κ : ℝ) : 0 ≤ weight κ s := by unfold weight; positivity

theorem weight_integrable (hk : 0 < κ) : IntegrableOn (weight κ) (Ioi 0) := by
  refine ((power_integrable hk (by norm_num : (-1:ℝ) < -(1/2))).add (exp_neg_integrableOn_Ioi 0 hk)).congr_fun
    (fun s hs => ?_) measurableSet_Ioi
  have hs' : 0 < s := hs
  have := sqrt_pos.mpr hs'
  simp only [Pi.add_apply,weight,← inv_root hs']
  field_simp

theorem weight_bound (hk : 0 < κ) (hs : 0 < s) : weight κ s ≤ (2+κ⁻¹)*(√s)⁻¹ := by
  have h1 : √s ≤ 1+s := by rw [sqrt_le_iff]; constructor <;> nlinarith
  have h2 : exp (-κ*s) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h3 : κ*s*exp (-κ*s) ≤ 1 := by
    have h4 := add_one_le_exp (κ*s)
    have h5 : exp (κ*s)*exp (-κ*s) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-κ*s)]
  have h6 : exp (-κ*s)*(1+√s) ≤ 2+κ⁻¹ := by
    calc
      _ ≤ exp (-κ*s)*(2+s) := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ = 2*exp (-κ*s) + κ⁻¹*(κ*s*exp (-κ*s)) := by field_simp
      _ ≤ 2*1 + κ⁻¹*1 := by gcongr
      _ = _ := by ring
  unfold weight
  calc
    _ = exp (-κ*s)*(1+√s)*(√s)⁻¹ := by ring
    _ ≤ _ := by gcongr

theorem layer_bound (he : 0 < ε) (hq : κ ≤ q) (hs : 0 < s) (z : Z) :
    (ε^2 + ‖pos ε z‖^2 + s)*layer q ε z s ≤ 74*weight κ s := by
  have h1 := box_bound he hs z
  have h2 : exp (-q*s) ≤ exp (-κ*s) := exp_le_exp.mpr (by nlinarith)
  have h3 := box_nonneg he hs.le z
  unfold layer weight
  calc
    _ = exp (-q*s)*((ε^2 + ‖pos ε z‖^2 + s)*box ε s z) := by ring
    _ ≤ exp (-κ*s)*(74*((√s)⁻¹*(1+√s))) := by gcongr
    _ = _ := by ring

theorem layer_nonneg (q : ℝ) (he : 0 < ε) (hs : 0 < s) (z : Z) : 0 ≤ layer q ε z s :=
  mul_nonneg (exp_pos _).le (box_nonneg he hs.le z)

theorem kernel_near (hk : 0 < κ) (he : 0 < ε) (hq : κ ≤ q) (z : Z) :
    kernel q ε z*(ε + ‖pos ε z‖) ≤ 2*(74*(2+κ⁻¹)*π) := by
  let D := √(ε^2+‖pos ε z‖^2)
  have hD : 0 < D := sqrt_pos.mpr (by positivity)
  have hD2 : D^2 = ε^2+‖pos ε z‖^2 := sq_sqrt (by positivity)
  have hq' := hk.trans_le hq
  obtain ⟨h1,h2⟩ := arctan_integral hD
  have h3 : D*kernel q ε z ≤ 74*(2+κ⁻¹)*π := by
    rw [← h2,← integral_const_mul]
    unfold kernel
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((layer_integrable hq' he z).const_mul D) (h1.const_mul _)
      measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    have h4 := layer_bound he hq hs' z
    rw [← hD2] at h4
    have h5 := h4.trans (mul_le_mul_of_nonneg_left (weight_bound hk hs') (by norm_num))
    have h6 : 0 < √s := sqrt_pos.mpr hs'
    have h7 : layer q ε z s ≤ 74*((2+κ⁻¹)*(√s)⁻¹)/(D^2+s) := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact h5
    calc
      _ ≤ D*(74*((2+κ⁻¹)*(√s)⁻¹)/(D^2+s)) := by gcongr
      _ = _ := by field_simp
  have h4 : ε + ‖pos ε z‖ ≤ 2*D := by
    have h5 : ε ≤ D := le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖pos ε z‖])
    have h6 : ‖pos ε z‖ ≤ D := le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (kernel_nonneg q he z)
  linarith

theorem kernel_far (hk : 0 < κ) (he : 0 < ε) (hq : κ ≤ q) (z : Z) :
    kernel q ε z*(ε + ‖pos ε z‖)^2 ≤ 2*(74*∫ s in Ioi (0:ℝ), weight κ s) := by
  have hq' := hk.trans_le hq
  have h3 : (ε^2+‖pos ε z‖^2)*kernel q ε z ≤ 74*∫ s in Ioi (0:ℝ), weight κ s := by
    unfold kernel
    rw [← integral_const_mul,← integral_const_mul]
    refine setIntegral_mono_on ((layer_integrable hq' he z).const_mul _)
      ((weight_integrable hk).const_mul _) measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    refine le_trans ?_ (layer_bound he hq hs' z)
    exact mul_le_mul_of_nonneg_right (by linarith) (layer_nonneg q he hs' z)
  have h4 : (ε + ‖pos ε z‖)^2 ≤ 2*(ε^2+‖pos ε z‖^2) := by nlinarith [sq_nonneg (ε-‖pos ε z‖)]
  have h5 := mul_le_mul_of_nonneg_left h4 (kernel_nonneg q he z)
  linarith

end Ordered.Profile.Built.Flat
end
