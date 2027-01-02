-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltDyadicCircle
public import Ordered.Proofs.ThermalCubicError

/-! The periodic Green function minus the lattice Green function in the central cell. It is bounded, Hölder continuous at the origin and has a limit, all uniformly in the mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Dyadic
open Thermal Rectangular

variable {N : ℕ} [NeZero N] {ε u : ℝ}

def gap (ε : ℝ) (x : Cell N N N) : ℝ := periodic ε x - green ε (lift x 0)

def excess (ε : ℝ) (x : Cell N N N) (u : ℝ) : ℝ := exp (-1*u) *
  (Rectangular.kernel ε u 0 x - small ε u (lift x 0).1 (lift x 0).2.1 (lift x 0).2.2)

def gapCost : ℝ := 3*16*6*512*8

theorem small_integrable (P : Shape N N N ε) (x : Cell N N N) :
    IntegrableOn (fun u => integrand ε u (lift x 0)) (Ioi (0:ℝ)) := by
  refine (P.integrable x).mono' (measurable_int P.step _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have h : 0 < u := hu
  have h0 : 0 ≤ integrand ε u (lift x 0) := mul_nonneg (exp_pos _).le
    (mul_nonneg (LineWalk.nonneg P.step h.le _)
      (mul_nonneg (LineWalk.nonneg P.step h.le _) (LineWalk.nonneg P.step h.le _)))
  rw [Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (P.heat_error h x).1) (exp_pos _).le

theorem excess_integrable (P : Shape N N N ε) (x : Cell N N N) :
    IntegrableOn (excess ε x) (Ioi (0:ℝ)) := by
  refine ((P.integrable x).sub (small_integrable P x)).congr (ae_of_all _ fun u => ?_)
  simp only [Pi.sub_apply,excess,integrand]
  ring

theorem gap_eq (P : Shape N N N ε) (x : Cell N N N) :
    gap ε x = ∫ u in Ioi (0:ℝ), excess ε x u := by
  have h := integral_sub (P.integrable x) (small_integrable P x)
  refine h.symm.trans (integral_congr_ae (ae_of_all _ fun u => ?_))
  simp only [excess,integrand]
  ring

theorem excess_bound (P : Shape N N N ε) (hu : 0 < u) (x : Cell N N N) :
    0 ≤ excess ε x u ∧ excess ε x u ≤ gapCost*(u^(-(1/2):ℝ)*exp (-(1/2)*u)) := by
  obtain ⟨h1,h2⟩ := P.heat_error hu x
  refine ⟨mul_nonneg (exp_pos _).le h1,(mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_⟩
  let t := √u
  have ht : 0 < t := Real.sqrt_pos.mpr hu
  have hs : t^2 = u := Real.sq_sqrt hu.le
  have hr : u^(-(1/2):ℝ) = t⁻¹ := by rw [Real.rpow_neg hu.le,← Real.sqrt_eq_rpow]
  have he : exp (-1*u) = exp (-(1/2)*u)*exp (-(u/2)) := by rw [← exp_add]; congr 1; ring
  have h3 : 1 + u/2 + (u/2)^2/2 ≤ exp (u/2) := Real.quadratic_le_exp_of_nonneg (by positivity)
  have h4 : t^3+t^2+t+1 ≤ 8*exp (u/2) := by
    rw [← hs] at h3 ⊢
    nlinarith [sq_nonneg (t-1),sq_nonneg (t^2-t),sq_nonneg t,sq_nonneg (t^2)]
  have h5 : exp (-(u/2))*(t^3+t^2+t+1) ≤ 8 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm]
    exact h4
  rw [hr,he]
  change exp (-(1/2)*u)*exp (-(u/2))*(3*(16*u*(6*(1+t⁻¹))*(512*(1+u⁻¹)))) ≤ _
  have h6 : u*(1+t⁻¹)*(1+u⁻¹) = t⁻¹*(t^3+t^2+t+1) := by
    rw [← hs]; field_simp; ring
  calc
    _ = 3*16*6*512*exp (-(1/2)*u)*t⁻¹*(exp (-(u/2))*(t^3+t^2+t+1)) := by
      rw [show 3*16*6*512*exp (-(1/2)*u)*t⁻¹*(exp (-(u/2))*(t^3+t^2+t+1)) =
        3*16*6*512*exp (-(1/2)*u)*exp (-(u/2))*(t⁻¹*(t^3+t^2+t+1)) by ring,← h6]
      ring
    _ ≤ 3*16*6*512*exp (-(1/2)*u)*t⁻¹*8 := by gcongr
    _ = _ := by unfold gapCost; ring

theorem major_time : IntegrableOn (fun u : ℝ => gapCost*(u^(-(1/2):ℝ)*exp (-(1/2)*u))) (Ioi 0) := by
  refine Integrable.const_mul ?_ _
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1/2)) (b := 1/2)
    (by norm_num) one_pos (by norm_num)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [rpow_one]

theorem gap_bound (P : Shape N N N ε) (x : Cell N N N) :
    0 ≤ gap ε x ∧ gap ε x ≤ ∫ u in Ioi (0:ℝ), gapCost*(u^(-(1/2):ℝ)*exp (-(1/2)*u)) := by
  rw [gap_eq P]
  exact ⟨setIntegral_nonneg measurableSet_Ioi fun u hu => (excess_bound P hu x).1,
    setIntegral_mono_on (excess_integrable P x) major_time measurableSet_Ioi
      fun u hu => (excess_bound P hu x).2⟩

/-! Limit of small mesh. -/

def gapLimit (H : ℝ) (v : Fin 3 → ℝ) : ℝ := ∫ u in Ioi (0:ℝ), exp (-1*u) *
  (theta H u (v 0)*(theta H u (v 1)*theta H u (v 2)) -
    Flat.gauss u (v 0)*(Flat.gauss u (v 1)*Flat.gauss u (v 2)))

theorem gap_limit {H : ℝ} (hH : 0 < H) {v : Fin 3 → ℝ} (hv : ∀ d, |v d| ≤ H) {N : ℕ → ℕ}
    [∀ i, NeZero (N i)] {ε : ℕ → ℝ} (P : ∀ i, Shape (N i) (N i) (N i) (ε i))
    (h0 : Tendsto ε atTop (𝓝 0)) (hN : ∀ i, (N i:ℝ)*ε i = H) {x : ∀ i, Cell (N i) (N i) (N i)}
    (h₀ : Tendsto (fun i => ((x i).1.valMinAbs:ℝ)*ε i) atTop (𝓝 (v 0)))
    (h₁ : Tendsto (fun i => ((x i).2.1.valMinAbs:ℝ)*ε i) atTop (𝓝 (v 1)))
    (h₂ : Tendsto (fun i => ((x i).2.2.valMinAbs:ℝ)*ε i) atTop (𝓝 (v 2))) :
    Tendsto (fun i => gap (ε i) (x i)) atTop (𝓝 (gapLimit H v)) := by
  simp_rw [fun i => gap_eq (P i) (x i)]
  refine tendsto_integral_of_dominated_convergence
    (fun u => gapCost*(u^(-(1/2):ℝ)*exp (-(1/2)*u)))
    (fun i => (excess_integrable (P i) (x i)).aestronglyMeasurable) major_time (fun i => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := excess_bound (P i) hu (x i)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    have hs := fun i => (P i).step
    have hc (d : Fin 3) (y : ∀ i, ZMod (N i))
        (hy : Tendsto (fun i => ((y i).valMinAbs:ℝ)*ε i) atTop (𝓝 (v d))) :
        Tendsto (fun i => TimeWalk.heat (ε i) u 0 (y i)) atTop (𝓝 (theta H u (v d))) := by
      have h := circle_limit hH (hv d) hu' hs h0 hN hy
      simpa only [ZMod.coe_valMinAbs] using h
    have hl (d : Fin 3) (y : ∀ i, ZMod (N i))
        (hy : Tendsto (fun i => ((y i).valMinAbs:ℝ)*ε i) atTop (𝓝 (v d))) :
        Tendsto (fun i => LineWalk.heat (ε i) u ((y i).valMinAbs + 0*N i)) atTop
          (𝓝 (Flat.gauss u (v d))) := by
      simp only [zero_mul,add_zero]
      exact Flat.heat_limit hu' (Eventually.of_forall hs) h0 hy
    exact (((hc 0 _ h₀).mul ((hc 1 _ h₁).mul (hc 2 _ h₂))).sub
      ((hl 0 _ h₀).mul ((hl 1 _ h₁).mul (hl 2 _ h₂)))).const_mul _

/-! Regularity at the origin. -/

theorem product_gap {a b c e A B : ℝ} (hA : |A| ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (h1 : |A-a| ≤ e) (h2 : |A-b| ≤ e) (h3 : |A-c| ≤ e) :
    |A*(A*A) - a*(b*c)| ≤ 3*(B^2*e) := by
  have hB := (abs_nonneg _).trans hA
  have h : A*(A*A) - a*(b*c) = (A-a)*(A*A) + a*((A-b)*A) + a*(b*(A-c)) := by ring
  rw [h]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  have he := (abs_nonneg _).trans h1
  have e1 : |A-a| * (|A| * |A|) ≤ e*(B*B) := by gcongr
  have e2 : |a| * (|A-b| * |A|) ≤ B*(e*B) := by gcongr
  have e3 : |a| * (|b| * |A-c|) ≤ B*(B*e) := by gcongr
  linarith

theorem excess_gap (P : Shape N N N ε) (hu : 0 < u) (x : Cell N N N) {r : ℝ}
    (h0 : |(x.1.valMinAbs:ℝ)*ε| ≤ r) (h1 : |(x.2.1.valMinAbs:ℝ)*ε| ≤ r)
    (h2 : |(x.2.2.valMinAbs:ℝ)*ε| ≤ r) :
    |excess ε x u - excess ε (0 : Cell N N N) u| ≤ 1400*r^2*u^(-(5/2):ℝ) := by
  let t := √u
  have ht : 0 < t := Real.sqrt_pos.mpr hu
  have hs : t^2 = u := Real.sq_sqrt hu.le
  have hr : u^(-(5/2):ℝ) = t⁻¹*(u⁻¹)^2 := by
    rw [show (-(5/2):ℝ) = -(1/2) + -(2:ℕ) by norm_num,Real.rpow_add hu,Real.rpow_neg hu.le,
      ← Real.sqrt_eq_rpow,Real.rpow_neg hu.le,Real.rpow_natCast,inv_pow]
  have hr0 := (abs_nonneg _).trans h0
  have hq (y : ZMod N) (hy : |(y.valMinAbs:ℝ)*ε| ≤ r) : ((y.valMinAbs:ℝ)*ε)^2 ≤ r^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  let B := 3*(1+t⁻¹)
  have hB (y : ZMod N) : |TimeWalk.heat ε u 0 y| ≤ B := by
    rw [abs_of_nonneg (TimeWalk.heat_nonneg P.step hu.le _ _)]
    exact TimeWalk.diagonal P.n P.step P.hp hu _ _
  have hh : TimeWalk.heat (N := N) ε (u/2) 0 0 ≤ 6*(1+t⁻¹) := by
    refine (TimeWalk.diagonal P.n P.step P.hp (half_pos hu) _ _).trans ?_
    rw [Real.sqrt_div hu.le,inv_div,div_eq_mul_inv]
    have h7 : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
    have h8 := mul_le_mul_of_nonneg_right h7 (inv_pos.mpr ht).le
    change 3*(1+√2*t⁻¹) ≤ _
    linarith
  have hC (y : ZMod N) (hy : |(y.valMinAbs:ℝ)*ε| ≤ r) :
      |TimeWalk.heat (N := N) ε u 0 0 - TimeWalk.heat ε u 0 y| ≤ r^2/u*(6*(1+t⁻¹)) := by
    have h := circle_gap P.n P.step hu y.valMinAbs
    rw [ZMod.coe_valMinAbs] at h
    rw [abs_of_nonneg h.1]
    refine h.2.trans (mul_le_mul (div_le_div_of_nonneg_right (hq y hy) hu.le) hh
      (TimeWalk.heat_nonneg P.step (half_pos hu).le _ _) (by positivity))
  have hc := product_gap (hB 0) (hB x.1) (hB x.2.1) (hB x.2.2) (hC _ h0) (hC _ h1) (hC _ h2)
  have hL (y : ZMod N) : |LineWalk.heat ε u y.valMinAbs| ≤ t⁻¹ := by
    rw [abs_of_nonneg (LineWalk.nonneg P.step hu.le _)]
    exact Flat.heat_root P.step hu _
  have hD (y : ZMod N) (hy : |(y.valMinAbs:ℝ)*ε| ≤ r) :
      |LineWalk.heat ε u (0:ZMod N).valMinAbs - LineWalk.heat ε u y.valMinAbs| ≤ 4*r^2*(t⁻¹*u⁻¹) := by
    rw [ZMod.valMinAbs_zero]
    refine (Flat.heat_gap P.step hu y.valMinAbs).trans ?_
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
  calc
    _ ≤ exp (-1*u) * (3*((t⁻¹)^2*(4*r^2*(t⁻¹*u⁻¹))) + 3*(B^2*(r^2/u*(6*(1+t⁻¹))))) := by
      gcongr
      exact (abs_sub _ _).trans (add_le_add hd hc)
    _ = exp (-1*u)*(12*r^2*((t⁻¹)^2*(t⁻¹*u⁻¹))) + 162*r^2*u⁻¹*(exp (-1*u)*(1+t⁻¹)^3) := by
      unfold B; ring
    _ ≤ 1*(12*r^2*((t⁻¹)^2*(t⁻¹*u⁻¹))) + 162*r^2*u⁻¹*(8*(t⁻¹*u⁻¹)) := by gcongr
    _ = 1308*r^2*(t⁻¹*(u⁻¹)^2) := by
      have h7 : (t⁻¹)^2 = u⁻¹ := by rw [inv_pow,hs]
      rw [h7]; ring
    _ ≤ _ := by gcongr; norm_num

/-- Hölder continuity at the origin. -/
theorem gap_holder (P : Shape N N N ε) (x : Cell N N N) {r : ℝ} (hr : 0 < r)
    (h0 : |(x.1.valMinAbs:ℝ)*ε| ≤ r) (h1 : |(x.2.1.valMinAbs:ℝ)*ε| ≤ r)
    (h2 : |(x.2.2.valMinAbs:ℝ)*ε| ≤ r) :
    |gap ε x - gap ε (0 : Cell N N N)| ≤ (4*gapCost+1000)*r^(1/2:ℝ) := by
  have hK : 0 < gapCost := by norm_num [gapCost]
  let B (u : ℝ) := if u ≤ r then 2*gapCost*u^(-(1/2):ℝ) else 1400*r^2*u^(-(5/2):ℝ)
  have hi := excess_integrable P x
  have hj := excess_integrable P 0
  have hb (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : ‖excess ε x u - excess ε (0 : Cell N N N) u‖ ≤ B u := by
    have hu' : 0 < u := hu
    rw [Real.norm_eq_abs]
    unfold B
    split_ifs with h
    · obtain ⟨a1,a2⟩ := excess_bound P hu' x
      obtain ⟨b1,b2⟩ := excess_bound P hu' (0 : Cell N N N)
      have he : exp (-(1/2)*u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hp := Real.rpow_nonneg hu'.le (-(1/2))
      have hc : gapCost*(u^(-(1/2):ℝ)*exp (-(1/2)*u)) ≤ gapCost*u^(-(1/2):ℝ) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp he) hK.le
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hK.le hp]
    · exact excess_gap P hu' x h0 h1 h2
  have h1i : IntegrableOn (fun u : ℝ => 2*gapCost*u^(-(1/2):ℝ)) (Ioc 0 r) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1).const_mul _
  have h2i : IntegrableOn (fun u : ℝ => 1400*r^2*u^(-(5/2):ℝ)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hr).const_mul _
  have h1c : IntegrableOn B (Ioc 0 r) := h1i.congr_fun (fun u hu => (ite_eq_left hu.2).symm) measurableSet_Ioc
  have h2c : IntegrableOn B (Ioi r) :=
    h2i.congr_fun (fun u hu => (ite_eq_right (not_le.mpr hu)).symm) measurableSet_Ioi
  have hB : IntegrableOn B (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hr.le]; exact h1c.union h2c
  have e1 : ∫ u in Ioc 0 r, B u = 4*gapCost*r^(1/2:ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun u hu => ite_eq_left hu.2),
      integral_const_mul,← intervalIntegral.integral_of_le hr.le,integral_rpow (.inl (by norm_num))]
    norm_num
    ring
  have e2 : ∫ u in Ioi r, B u = 1400*(2/3)*r^(1/2:ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => ite_eq_right (not_le.mpr hu)),
      integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hr]
    have h3 : r^(1/2:ℝ) = r^2*r^(-(5/2)+1:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hr]; norm_num
    rw [h3]; ring
  rw [gap_eq P,gap_eq P,← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hB ((ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ hb))).trans ?_
  rw [← Ioc_union_Ioi_eq_Ioi hr.le,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1c h2c,
    e1,e2]
  have := Real.rpow_nonneg hr.le (1/2)
  linarith

end Ordered.Profile.Built.Dyadic
end
