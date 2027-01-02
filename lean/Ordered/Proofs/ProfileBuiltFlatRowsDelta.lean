-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsBounds

/-! The change of the lattice Green function with the mass is bounded and Hölder continuous at the origin, uniformly in the spacing. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat
open LineWalk

variable {q ε s κ K : ℝ}

def delta (q ε : ℝ) (z : Z) : ℝ := kernel 1 ε z - kernel q ε z

theorem exp_change {a b : ℝ} (hs : 0 < s) (ha : κ ≤ a) (hb : κ ≤ b) :
    |exp (-a*s) - exp (-b*s)| ≤ |a-b| * s*exp (-κ*s) := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm,abs_sub_comm a b]
    exact this hb ha (le_of_not_ge h)
  have h1 : exp (-b*s) = exp (-a*s)*exp (-((b-a)*s)) := by rw [← exp_add]; congr 1; ring
  have h2 := add_one_le_exp (-((b-a)*s))
  have h3 : exp (-a*s) ≤ exp (-κ*s) := exp_le_exp.mpr (by nlinarith)
  have h4 : 0 ≤ (b-a)*s := mul_nonneg (sub_nonneg.mpr h) hs.le
  have h5 : exp (-b*s) ≤ exp (-a*s) := exp_le_exp.mpr (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h5),abs_of_nonpos (sub_nonpos.mpr h),h1]
  calc
    _ = exp (-a*s)*(1-exp (-((b-a)*s))) := by ring
    _ ≤ exp (-a*s)*((b-a)*s) := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ ≤ exp (-κ*s)*((b-a)*s) := mul_le_mul_of_nonneg_right h3 h4
    _ = _ := by ring

theorem delta_integral (hq : 0 < q) (he : 0 < ε) (z : Z) :
    delta q ε z = ∫ s in Ioi (0:ℝ), (exp (-1*s) - exp (-q*s))*box ε s z := by
  unfold delta kernel
  rw [← integral_sub (layer_integrable one_pos he z) (layer_integrable hq he z)]
  exact integral_congr_ae (ae_of_all _ fun s => by simp only [layer]; ring)

theorem delta_bound (hk : 0 < κ) (hk1 : κ ≤ 1) (hq : κ ≤ q) (hK : |1-q| ≤ K) (he : 0 < ε) (z : Z) :
    |delta q ε z| ≤ K*∫ s in Ioi (0:ℝ), s^(-(1/2):ℝ)*exp (-κ*s) := by
  rw [delta_integral (hk.trans_le hq) he,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((power_integrable hk
    (by norm_num : (-1:ℝ) < -(1/2))).const_mul K)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_))
  have hs' : 0 < s := hs
  have h1 := exp_change hs' hk1 hq
  have h2 := box_root he hs' z
  have h3 := box_nonneg he hs'.le z
  rw [norm_mul,Real.norm_of_nonneg h3,← inv_root hs']
  calc
    _ ≤ |1-q| * s*exp (-κ*s)*box ε s z := by gcongr; exact h1
    _ = |1-q| * (exp (-κ*s)*(s*box ε s z)) := by ring
    _ ≤ K*(exp (-κ*s)*(√s)⁻¹) := by
      have := (abs_nonneg (1-q)).trans hK
      gcongr
    _ = _ := by ring

theorem quarter {A x t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (h1 : x ≤ A) (h2 : x ≤ A*t) :
    x ≤ A*t^(1/4:ℝ) := by
  rcases le_total t 1 with h | h
  · refine h2.trans (mul_le_mul_of_nonneg_left ?_ hA)
    rcases ht.eq_or_lt with rfl | h0
    · positivity
    · simpa using rpow_le_rpow_of_exponent_ge h0 h (by norm_num : (1/4:ℝ) ≤ 1)
  · exact h1.trans (le_mul_of_one_le_right hA (one_le_rpow h (by norm_num)))

theorem heat_holder (he : 0 < ε) (hs : 0 < s) (z : Z) (d : Fin 3) :
    |heat ε s 0 - heat ε s (z d)| ≤ (√s)⁻¹*(4*‖pos ε z‖^2/s)^(1/4:ℝ) := by
  refine quarter (by positivity) (by positivity) ?_ ?_
  · have h1 := nonneg he hs.le 0
    have h2 := nonneg he hs.le (z d)
    have h3 := heat_root he hs 0
    have h4 := heat_root he hs (z d)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · refine (heat_gap he hs (z d)).trans ?_
    have h1 : ((z d:ℝ)*ε)^2 ≤ ‖pos ε z‖^2 := sq_le_sq' (neg_le_of_abs_le (norm_le_pi_norm (pos ε z) d))
      (le_of_abs_le (norm_le_pi_norm (pos ε z) d))
    calc
      _ ≤ 4*‖pos ε z‖^2*((√s)⁻¹*s⁻¹) := by gcongr
      _ = _ := by ring

theorem product_change {a b c x y w R G : ℝ} (h2 : 0 ≤ y ∧ y ≤ R)
    (h3 : 0 ≤ w ∧ w ≤ R) (ha : 0 ≤ a ∧ a ≤ R) (hb : 0 ≤ b ∧ b ≤ R)
    (g1 : |a-x| ≤ G) (g2 : |b-y| ≤ G) (g3 : |c-w| ≤ G) :
    |a*b*c - x*y*w| ≤ 3*(R*R*G) := by
  have hR := ha.1.trans ha.2
  have hG := (abs_nonneg _).trans g1
  have e : a*b*c - x*y*w = (a-x)*(y*w) + a*(b-y)*w + a*b*(c-w) := by ring
  rw [e]
  have e1 : |(a-x)*(y*w)| ≤ G*(R*R) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg h2.1 h3.1)]
    exact mul_le_mul g1 (mul_le_mul h2.2 h3.2 h3.1 hR) (mul_nonneg h2.1 h3.1) hG
  have e2 : |a*(b-y)*w| ≤ R*G*R := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg h3.1]
    exact mul_le_mul (mul_le_mul ha.2 g2 (abs_nonneg _) hR) h3.2 h3.1 (mul_nonneg hR hG)
  have e3 : |a*b*(c-w)| ≤ R*R*G := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg ha.1 hb.1)]
    exact mul_le_mul (mul_le_mul ha.2 hb.2 hb.1 hR) g3 (abs_nonneg _) (mul_nonneg hR hR)
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le ((a-x)*(y*w)) (a*(b-y)*w)
  linarith

theorem delta_holder (hk : 0 < κ) (hk1 : κ ≤ 1) (hq : κ ≤ q) (hK : |1-q| ≤ K) (he : 0 < ε) (z : Z) :
    |delta q ε 0 - delta q ε z| ≤ (3*K*∫ s in Ioi (0:ℝ), s^(-(3/4):ℝ)*exp (-κ*s)) *
      (4*‖pos ε z‖^2)^(1/4:ℝ) := by
  have hq' := hk.trans_le hq
  have hi (y : Z) : IntegrableOn (fun s => (exp (-1*s) - exp (-q*s))*box ε s y) (Ioi 0) :=
    ((layer_integrable one_pos he y).sub (layer_integrable hq' he y)).congr
      (ae_of_all _ fun s => by simp only [layer,Pi.sub_apply]; ring)
  rw [delta_integral hq' he,delta_integral hq' he,← integral_sub (hi 0) (hi z),mul_right_comm,
    ← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((power_integrable hk
    (by norm_num : (-1:ℝ) < -(3/4))).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_))
  have hs' : 0 < s := hs
  let R := (√s)⁻¹
  let u := (4*‖pos ε z‖^2)^(1/4:ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have h1 := exp_change hs' hk1 hq
  have h (m : ℤ) : 0 ≤ heat ε s m ∧ heat ε s m ≤ R := ⟨nonneg he hs'.le m,heat_root he hs' m⟩
  have h2 : |box ε s 0 - box ε s z| ≤ 3*(R*R*(R*(4*‖pos ε z‖^2/s)^(1/4:ℝ))) :=
    product_change (h _) (h _) (h _) (h _) (heat_holder he hs' z 0) (heat_holder he hs' z 1)
      (heat_holder he hs' z 2)
  have h3 : (4*‖pos ε z‖^2/s)^(1/4:ℝ) = u*s^(-(1/4):ℝ) := by
    rw [div_rpow (by positivity) hs'.le,rpow_neg hs'.le,div_eq_mul_inv]
  have h4 : R*s^(-(1/4):ℝ) = s^(-(3/4):ℝ) := by
    unfold R
    rw [inv_root hs',← rpow_add hs']
    norm_num
  have h5 : s*(R*R) = 1 := root_mul hs'
  rw [← mul_sub,norm_mul]
  calc
    _ ≤ (|1-q| * s*exp (-κ*s))*(3*(R*R*(R*(4*‖pos ε z‖^2/s)^(1/4:ℝ)))) := by gcongr <;> assumption
    _ = |1-q| * (3*(s*(R*R))*u*((R*s^(-(1/4):ℝ))*exp (-κ*s))) := by rw [h3]; ring
    _ = |1-q| * (3*u*(s^(-(3/4):ℝ)*exp (-κ*s))) := by rw [h4,h5]; ring
    _ ≤ K*(3*u*(s^(-(3/4):ℝ)*exp (-κ*s))) := by gcongr
    _ = _ := by ring

end Ordered.Profile.Built.Flat
end
