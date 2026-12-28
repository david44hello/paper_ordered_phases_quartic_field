-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltTorusScale

/-! The periodic Green function minus the lattice Green function in the central cell, for a torus of any side. The proofs are those of the dyadic file for sides at least one, with constants which depend on the side. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology Classical
namespace Ordered.Profile.Built.Short
open Collars Thermal Rectangular Dyadic

variable {N : ℕ} [NeZero N] {ε u H : ℝ}

def gapSide (H : ℝ) : ℝ := cost H^5*gapCost

theorem gapSide_pos (hH : 0 < H) : 0 < gapSide H := by
  have := cost_one hH
  have : 0 < cost H := by linarith
  have : 0 < gapCost := by norm_num [gapCost]
  unfold gapSide; positivity

theorem small_integrable (hH : 0 < H) (P : side H N ε) (x : Cell N N N) :
    IntegrableOn (fun u => integrand ε u (lift x 0)) (Ioi (0:ℝ)) := by
  refine (kernel_integrable P.1 P.2.1 x).mono' (measurable_int P.2.1 _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have h : 0 < u := hu
  have h0 : 0 ≤ integrand ε u (lift x 0) := mul_nonneg (exp_pos _).le
    (mul_nonneg (LineWalk.nonneg P.2.1 h.le _)
      (mul_nonneg (LineWalk.nonneg P.2.1 h.le _) (LineWalk.nonneg P.2.1 h.le _)))
  rw [Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (heat_error hH P h x).1) (exp_pos _).le

theorem excess_integrable (hH : 0 < H) (P : side H N ε) (x : Cell N N N) :
    IntegrableOn (excess ε x) (Ioi (0:ℝ)) := by
  refine ((kernel_integrable P.1 P.2.1 x).sub (small_integrable hH P x)).congr
    (ae_of_all _ fun u => ?_)
  simp only [Pi.sub_apply,excess,integrand]
  ring

theorem gap_eq (hH : 0 < H) (P : side H N ε) (x : Cell N N N) :
    gap ε x = ∫ u in Ioi (0:ℝ), excess ε x u := by
  have h := integral_sub (kernel_integrable P.1 P.2.1 x) (small_integrable hH P x)
  refine h.symm.trans (integral_congr_ae (ae_of_all _ fun u => ?_))
  simp only [excess,integrand]
  ring

theorem time_bound (hu : 0 < u) :
    exp (-1*u)*(3*(16*u*(6*(1+(√u)⁻¹))*(512*(1+u⁻¹)))) ≤
      gapCost*(u^(-(1/2):ℝ)*exp (-(1/2)*u)) := by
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

theorem excess_bound (hH : 0 < H) (P : side H N ε) (hu : 0 < u) (x : Cell N N N) :
    0 ≤ excess ε x u ∧ excess ε x u ≤ gapSide H*(u^(-(1/2):ℝ)*exp (-(1/2)*u)) := by
  obtain ⟨h1,h2⟩ := heat_error hH P hu x
  refine ⟨mul_nonneg (exp_pos _).le h1,(mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_⟩
  have hc : 0 ≤ cost H^5 := pow_nonneg (zero_le_one.trans (cost_one hH)) 5
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (time_bound hu) hc).trans_eq ?_
  unfold gapSide; ring

theorem major_time (H : ℝ) :
    IntegrableOn (fun u : ℝ => gapSide H*(u^(-(1/2):ℝ)*exp (-(1/2)*u))) (Ioi 0) := by
  refine Integrable.const_mul ?_ _
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1/2)) (b := 1/2)
    (by norm_num) one_pos (by norm_num)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [rpow_one]

theorem gap_bound (hH : 0 < H) (P : side H N ε) (x : Cell N N N) :
    0 ≤ gap ε x ∧ gap ε x ≤ ∫ u in Ioi (0:ℝ), gapSide H*(u^(-(1/2):ℝ)*exp (-(1/2)*u)) := by
  rw [gap_eq hH P]
  exact ⟨setIntegral_nonneg measurableSet_Ioi fun u hu => (excess_bound hH P hu x).1,
    setIntegral_mono_on (excess_integrable hH P x) (major_time H) measurableSet_Ioi
      fun u hu => (excess_bound hH P hu x).2⟩

theorem gap_limit (hH : 0 < H) {v : Fin 3 → ℝ} (hv : ∀ d, |v d| ≤ H) {N : ℕ → ℕ}
    [∀ i, NeZero (N i)] {ε : ℕ → ℝ} (P : ∀ i, side H (N i) (ε i))
    (h0 : Tendsto ε atTop (𝓝 0)) {x : ∀ i, Cell (N i) (N i) (N i)}
    (h₀ : Tendsto (fun i => ((x i).1.valMinAbs:ℝ)*ε i) atTop (𝓝 (v 0)))
    (h₁ : Tendsto (fun i => ((x i).2.1.valMinAbs:ℝ)*ε i) atTop (𝓝 (v 1)))
    (h₂ : Tendsto (fun i => ((x i).2.2.valMinAbs:ℝ)*ε i) atTop (𝓝 (v 2))) :
    Tendsto (fun i => gap (ε i) (x i)) atTop (𝓝 (gapLimit H v)) := by
  simp_rw [fun i => gap_eq hH (P i) (x i)]
  refine tendsto_integral_of_dominated_convergence
    (fun u => gapSide H*(u^(-(1/2):ℝ)*exp (-(1/2)*u)))
    (fun i => (excess_integrable hH (P i) (x i)).aestronglyMeasurable) (major_time H) (fun i => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := excess_bound hH (P i) hu (x i)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    have hs := fun i => (P i).2.1
    have hc (d : Fin 3) (y : ∀ i, ZMod (N i))
        (hy : Tendsto (fun i => ((y i).valMinAbs:ℝ)*ε i) atTop (𝓝 (v d))) :
        Tendsto (fun i => TimeWalk.heat (ε i) u 0 (y i)) atTop (𝓝 (theta H u (v d))) := by
      have h := circle_limit hH (hv d) hu' hs h0 (fun i => (P i).2.2) hy
      simpa only [ZMod.coe_valMinAbs] using h
    have hl (d : Fin 3) (y : ∀ i, ZMod (N i))
        (hy : Tendsto (fun i => ((y i).valMinAbs:ℝ)*ε i) atTop (𝓝 (v d))) :
        Tendsto (fun i => LineWalk.heat (ε i) u ((y i).valMinAbs + 0*N i)) atTop
          (𝓝 (Flat.gauss u (v d))) := by
      simp only [zero_mul,add_zero]
      exact Flat.heat_limit hu' (Eventually.of_forall hs) h0 hy
    exact (((hc 0 _ h₀).mul ((hc 1 _ h₁).mul (hc 2 _ h₂))).sub
      ((hl 0 _ h₀).mul ((hl 1 _ h₁).mul (hl 2 _ h₂)))).const_mul _

end Ordered.Profile.Built.Short
end
