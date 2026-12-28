-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltTorusGap

/-! The difference of the periodic and the lattice Green function is Hölder continuous at the origin, uniformly in the mesh, for a torus of any side. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology Classical
namespace Ordered.Profile.Built.Short
open Collars Thermal Rectangular Dyadic

variable {N : ℕ} [NeZero N] {ε u H : ℝ}

theorem excess_gap (hH : 0 < H) (P : side H N ε) (hu : 0 < u) (x : Cell N N N) {r : ℝ}
    (h0 : |(x.1.valMinAbs:ℝ)*ε| ≤ r) (h1 : |(x.2.1.valMinAbs:ℝ)*ε| ≤ r)
    (h2 : |(x.2.2.valMinAbs:ℝ)*ε| ≤ r) :
    |excess ε x u - excess ε (0 : Cell N N N) u| ≤ 1400*cost H^3*r^2*u^(-(5/2):ℝ) := by
  let t := √u
  have ht : 0 < t := Real.sqrt_pos.mpr hu
  have hs : t^2 = u := Real.sq_sqrt hu.le
  have hr : u^(-(5/2):ℝ) = t⁻¹*(u⁻¹)^2 := by
    rw [show (-(5/2):ℝ) = -(1/2) + -(2:ℕ) by norm_num,Real.rpow_add hu,Real.rpow_neg hu.le,
      ← Real.sqrt_eq_rpow,Real.rpow_neg hu.le,Real.rpow_natCast,inv_pow]
  have hr0 := (abs_nonneg _).trans h0
  have hq (y : ZMod N) (hy : |(y.valMinAbs:ℝ)*ε| ≤ r) : ((y.valMinAbs:ℝ)*ε)^2 ≤ r^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hc1 := cost_one hH
  set c := cost H with hcd
  have hc0 : 0 < c := by linarith
  let B := 3*c*(1+t⁻¹)
  have hB (y : ZMod N) : |TimeWalk.heat ε u 0 y| ≤ B := by
    rw [abs_of_nonneg (TimeWalk.heat_nonneg P.2.1 hu.le _ _)]
    exact walk_diagonal hH P hu _ _
  have hh : TimeWalk.heat (N := N) ε (u/2) 0 0 ≤ 6*c*(1+t⁻¹) := by
    refine (walk_diagonal hH P (half_pos hu) _ _).trans ?_
    rw [Real.sqrt_div hu.le,inv_div,div_eq_mul_inv]
    have h7 : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
    have h8 := mul_le_mul_of_nonneg_right h7 (inv_pos.mpr ht).le
    change 3*c*(1+√2*t⁻¹) ≤ _
    have h9 : 1+√2*t⁻¹ ≤ 2*(1+t⁻¹) := by linarith
    calc _ ≤ 3*c*(2*(1+t⁻¹)) := by gcongr
      _ = _ := by ring
  have hC (y : ZMod N) (hy : |(y.valMinAbs:ℝ)*ε| ≤ r) :
      |TimeWalk.heat (N := N) ε u 0 0 - TimeWalk.heat ε u 0 y| ≤ r^2/u*(6*c*(1+t⁻¹)) := by
    have h := circle_gap P.1 P.2.1 hu y.valMinAbs
    rw [ZMod.coe_valMinAbs] at h
    rw [abs_of_nonneg h.1]
    refine h.2.trans (mul_le_mul (div_le_div_of_nonneg_right (hq y hy) hu.le) hh
      (TimeWalk.heat_nonneg P.2.1 (half_pos hu).le _ _) (by positivity))
  have hc := product_gap (hB 0) (hB x.1) (hB x.2.1) (hB x.2.2) (hC _ h0) (hC _ h1) (hC _ h2)
  have hL (y : ZMod N) : |LineWalk.heat ε u y.valMinAbs| ≤ t⁻¹ := by
    rw [abs_of_nonneg (LineWalk.nonneg P.2.1 hu.le _)]
    exact Flat.heat_root P.2.1 hu _
  have hD (y : ZMod N) (hy : |(y.valMinAbs:ℝ)*ε| ≤ r) :
      |LineWalk.heat ε u (0:ZMod N).valMinAbs - LineWalk.heat ε u y.valMinAbs| ≤ 4*r^2*(t⁻¹*u⁻¹) := by
    rw [ZMod.valMinAbs_zero]
    refine (Flat.heat_gap P.2.1 hu y.valMinAbs).trans ?_
    have h := hq y hy
    change 4*_*(t⁻¹*u⁻¹) ≤ _
    gcongr
  have hd := product_gap (hL 0) (hL x.1) (hL x.2.1) (hL x.2.2) (hD _ h0) (hD _ h1) (hD _ h2)
  have hx : excess ε x u - excess ε (0 : Cell N N N) u = exp (-1*u) *
      ((LineWalk.heat ε u (0:ZMod N).valMinAbs * (LineWalk.heat ε u (0:ZMod N).valMinAbs *
        LineWalk.heat ε u (0:ZMod N).valMinAbs) - LineWalk.heat ε u x.1.valMinAbs *
        (LineWalk.heat ε u x.2.1.valMinAbs * LineWalk.heat ε u x.2.2.valMinAbs)) -
      (TimeWalk.heat (N := N) ε u 0 0 * (TimeWalk.heat (N := N) ε u 0 0 * TimeWalk.heat (N := N) ε u 0 0) -
        TimeWalk.heat ε u 0 x.1 * (TimeWalk.heat ε u 0 x.2.1 * TimeWalk.heat ε u 0 x.2.2))) := by
    unfold excess
    simp only [Rectangular.kernel,prodHeat,small,lift,axis,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero]
    ring
  rw [hx,abs_mul,abs_of_pos (exp_pos _),hr]
  have he : exp (-1*u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h3 : exp (-1*u)*(t+1)^3 ≤ 8 := by
    have h4 : 1 + u + u^2/2 ≤ exp u := Real.quadratic_le_exp_of_nonneg hu.le
    rw [show -1*u = -u by ring,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    rw [← hs] at h4 ⊢
    nlinarith [sq_nonneg (t-1),sq_nonneg (t^2-t),sq_nonneg t,sq_nonneg (t^2)]
  have h5 : exp (-1*u)*(1+t⁻¹)^3 ≤ 8*(t⁻¹*u⁻¹) := by
    have h6 : (1+t⁻¹)^3 = (t+1)^3*(t⁻¹*u⁻¹) := by rw [← hs]; field_simp
    rw [h6,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hc3 : 1 ≤ c^3 := one_le_pow₀ hc1
  have hw : 0 ≤ r^2*(t⁻¹*(u⁻¹)^2) := by positivity
  calc
    _ ≤ exp (-1*u) * (3*((t⁻¹)^2*(4*r^2*(t⁻¹*u⁻¹))) + 3*(B^2*(r^2/u*(6*c*(1+t⁻¹))))) := by
      gcongr
      exact (abs_sub _ _).trans (add_le_add hd hc)
    _ = exp (-1*u)*(12*r^2*((t⁻¹)^2*(t⁻¹*u⁻¹))) +
        162*c^3*r^2*u⁻¹*(exp (-1*u)*(1+t⁻¹)^3) := by
      unfold B; ring
    _ ≤ 1*(12*r^2*((t⁻¹)^2*(t⁻¹*u⁻¹))) + 162*c^3*r^2*u⁻¹*(8*(t⁻¹*u⁻¹)) := by gcongr
    _ = (12+1296*c^3)*(r^2*(t⁻¹*(u⁻¹)^2)) := by
      have h7 : (t⁻¹)^2 = u⁻¹ := by rw [inv_pow,hs]
      rw [h7]; ring
    _ ≤ (1400*c^3)*(r^2*(t⁻¹*(u⁻¹)^2)) := mul_le_mul_of_nonneg_right (by linarith) hw
    _ = _ := by ring

/-- Hölder continuity at the origin. -/
theorem gap_holder (hH : 0 < H) (P : side H N ε) (x : Cell N N N) {r : ℝ} (hr : 0 < r)
    (h0 : |(x.1.valMinAbs:ℝ)*ε| ≤ r) (h1 : |(x.2.1.valMinAbs:ℝ)*ε| ≤ r)
    (h2 : |(x.2.2.valMinAbs:ℝ)*ε| ≤ r) :
    |gap ε x - gap ε (0 : Cell N N N)| ≤ (4*gapSide H+1000*cost H^3)*r^(1/2:ℝ) := by
  have hK := gapSide_pos hH
  have hc3 : 0 < cost H^3 := pow_pos (zero_lt_one.trans_le (cost_one hH)) 3
  let B (u : ℝ) := if u ≤ r then 2*gapSide H*u^(-(1/2):ℝ) else 1400*cost H^3*r^2*u^(-(5/2):ℝ)
  have hi := excess_integrable hH P x
  have hj := excess_integrable hH P 0
  have hb (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : ‖excess ε x u - excess ε (0 : Cell N N N) u‖ ≤ B u := by
    have hu' : 0 < u := hu
    rw [Real.norm_eq_abs]
    unfold B
    split_ifs with h
    · obtain ⟨a1,a2⟩ := excess_bound hH P hu' x
      obtain ⟨b1,b2⟩ := excess_bound hH P hu' (0 : Cell N N N)
      have he : exp (-(1/2)*u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hp := Real.rpow_nonneg hu'.le (-(1/2))
      have hc : gapSide H*(u^(-(1/2):ℝ)*exp (-(1/2)*u)) ≤ gapSide H*u^(-(1/2):ℝ) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp he) hK.le
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hK.le hp]
    · exact excess_gap hH P hu' x h0 h1 h2
  have h1i : IntegrableOn (fun u : ℝ => 2*gapSide H*u^(-(1/2):ℝ)) (Ioc 0 r) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1).const_mul _
  have h2i : IntegrableOn (fun u : ℝ => 1400*cost H^3*r^2*u^(-(5/2):ℝ)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hr).const_mul _
  have h1c : IntegrableOn B (Ioc 0 r) := h1i.congr_fun (fun u hu => (ite_eq_left hu.2).symm) measurableSet_Ioc
  have h2c : IntegrableOn B (Ioi r) :=
    h2i.congr_fun (fun u hu => (ite_eq_right (not_le.mpr hu)).symm) measurableSet_Ioi
  have hB : IntegrableOn B (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hr.le]; exact h1c.union h2c
  have e1 : ∫ u in Ioc 0 r, B u = 4*gapSide H*r^(1/2:ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun u hu => ite_eq_left hu.2),
      integral_const_mul,← intervalIntegral.integral_of_le hr.le,integral_rpow (.inl (by norm_num))]
    norm_num
    ring
  have e2 : ∫ u in Ioi r, B u = 1400*cost H^3*(2/3)*r^(1/2:ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => ite_eq_right (not_le.mpr hu)),
      integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hr]
    have h3 : r^(1/2:ℝ) = r^2*r^(-(5/2)+1:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hr]; norm_num
    rw [h3]; ring
  rw [gap_eq hH P,gap_eq hH P,← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hB ((ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ hb))).trans ?_
  rw [← Ioc_union_Ioi_eq_Ioi hr.le,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1c h2c,
    e1,e2]
  have := mul_nonneg hc3.le (Real.rpow_nonneg hr.le (1/2))
  linarith

end Ordered.Profile.Built.Short
end
