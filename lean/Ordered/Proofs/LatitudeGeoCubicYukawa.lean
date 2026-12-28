-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicFourier
public import Ordered.Proofs.Curvature.KernelEstimates

/-! The Laplace transform of the Gaussian is the Yukawa kernel, and the lattice Green functions converge to it away from the origin. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Set
open scoped Topology
namespace Ordered.CubicWindow
open Charts

variable {r s : ℝ}

def bell (w : ℝ) : ℝ := ∫ t in (0:ℝ)..w, Real.exp (-t^2)

theorem bell_deriv (w : ℝ) : HasDerivAt bell (Real.exp (-w^2)) w :=
  ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t^2)).integral_hasStrictDerivAt 0 w).hasDerivAt

theorem bell_top : Tendsto bell atTop (𝓝 (√Real.pi/2)) := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t^2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi 0)
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have h2 := integral_gaussian_Ioi 1
  simp only [neg_mul,one_mul,div_one] at h2
  rwa [h2] at h

theorem bell_neg (w : ℝ) : bell (-w) = -bell w := by
  unfold bell
  have := intervalIntegral.integral_comp_neg (a := 0) (b := w) (fun t : ℝ => Real.exp (-t^2))
  simp only [neg_sq,neg_zero] at this
  rw [this,← intervalIntegral.integral_symm]

theorem bell_bot : Tendsto bell atBot (𝓝 (-(√Real.pi/2))) := by
  have h := (bell_top.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun w => ?_
  simp only [Function.comp_apply,bell_neg,neg_neg]

/-- Primitive of the subordinated Gaussian. -/
def primitive (r s : ℝ) : ℝ :=
  2/r*(Real.exp (-r)*bell (√s - r/(2*√s)) - Real.exp r*bell (√s + r/(2*√s)))

theorem primitive_deriv (hr : 0 < r) (hs : 0 < s) :
    HasDerivAt (primitive r) (((√s)^3)⁻¹ * Real.exp (-s - r^2/(4*s))) s := by
  have hx : 0 < √s := Real.sqrt_pos.mpr hs
  have hq := Real.hasDerivAt_sqrt hs.ne'
  have hsq : √s^2 = s := Real.sq_sqrt hs.le
  have h1 : HasDerivAt (fun s => r/(2*√s)) (-(r/(4*√s^3))) s := by
    have := (hq.const_mul 2).fun_inv (by positivity : 2*√s ≠ 0) |>.const_mul r
    refine this.congr_deriv ?_
    field_simp
    ring
  have ha := (bell_deriv _).comp s (hq.sub h1)
  have hb := (bell_deriv _).comp s (hq.add h1)
  have hd := ((ha.const_mul (Real.exp (-r))).sub (hb.const_mul (Real.exp r))).const_mul (2/r)
  refine hd.congr_deriv ?_
  have e1 : Real.exp (-r) * Real.exp (-(√s - r/(2*√s))^2) = Real.exp (-s - r^2/(4*s)) := by
    rw [← Real.exp_add]
    congr 1
    have key (x : ℝ) (hx : 0 < x) : -r + -(x - r/(2*x))^2 = -x^2 - r^2/(4*x^2) := by
      field_simp
      ring
    have := key (√s) hx
    rwa [hsq] at this
  have e2 : Real.exp r * Real.exp (-(√s + r/(2*√s))^2) = Real.exp (-s - r^2/(4*s)) := by
    rw [← Real.exp_add]
    congr 1
    have key (x : ℝ) (hx : 0 < x) : r + -(x + r/(2*x))^2 = -x^2 - r^2/(4*x^2) := by
      field_simp
      ring
    have := key (√s) hx
    rwa [hsq] at this
  have e3 : ∀ A B : ℝ, Real.exp (-r) * (Real.exp (-(√s - r/(2*√s))^2) * A) -
      Real.exp r * (Real.exp (-(√s + r/(2*√s))^2) * B) = Real.exp (-s - r^2/(4*s)) * (A - B) := by
    intro A B
    rw [← mul_assoc,← mul_assoc,e1,e2]
    ring
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [e3]
  field_simp
  ring

theorem root_top : Tendsto (fun s : ℝ => √s) atTop atTop := Real.tendsto_sqrt_atTop

theorem primitive_top (hr : 0 < r) :
    Tendsto (primitive r) atTop (𝓝 (2/r*(Real.exp (-r)*(√Real.pi/2) - Real.exp r*(√Real.pi/2)))) := by
  have h1 : Tendsto (fun s : ℝ => r/(2*√s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (root_top.const_mul_atTop two_pos)
  have h2 : Tendsto (fun s : ℝ => √s - r/(2*√s)) atTop atTop := by
    simpa [sub_eq_add_neg] using root_top.atTop_add h1.neg
  have h3 : Tendsto (fun s : ℝ => √s + r/(2*√s)) atTop atTop := root_top.atTop_add h1
  exact (((bell_top.comp h2).const_mul _).sub ((bell_top.comp h3).const_mul _)).const_mul _

theorem primitive_zero (hr : 0 < r) :
    Tendsto (primitive r) (𝓝[>] 0) (𝓝 (2/r*(Real.exp (-r)*(-(√Real.pi/2)) - Real.exp r*(√Real.pi/2)))) := by
  have h0 : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0' : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h0,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using Real.sqrt_pos.mpr hs
  have h1 : Tendsto (fun s : ℝ => r/(2*√s)) (𝓝[>] 0) atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp h0').const_mul_atTop (by positivity : 0 < r/2)
    refine this.congr fun s => ?_
    simp only [Function.comp_apply]
    ring
  have h2 : Tendsto (fun s : ℝ => √s - r/(2*√s)) (𝓝[>] 0) atBot := by
    simpa [sub_eq_add_neg] using h0.add_atBot (tendsto_neg_atTop_atBot.comp h1)
  have h3 : Tendsto (fun s : ℝ => √s + r/(2*√s)) (𝓝[>] 0) atTop := h0.add_atTop h1
  exact (((bell_bot.comp h2).const_mul _).sub ((bell_top.comp h3).const_mul _)).const_mul _

theorem subordinated (hr : 0 < r) :
    ∫ s in Ioi (0:ℝ), ((√s)^3)⁻¹ * Real.exp (-s - r^2/(4*s)) = 2*√Real.pi*Real.exp (-r)/r := by
  let a := 2/r*(Real.exp (-r)*(-(√Real.pi/2)) - Real.exp r*(√Real.pi/2))
  let F : ℝ → ℝ := Function.update (primitive r) 0 a
  have hF (s : ℝ) (hs : 0 < s) : F =ᶠ[𝓝 s] primitive r := by
    filter_upwards [eventually_ne_nhds hs.ne'] with x hx using Function.update_of_ne hx _ _
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    apply continuousWithinAt_update_same.mpr
    refine (primitive_zero hr).mono_left (nhdsWithin_mono _ ?_)
    intro x hx
    exact lt_of_le_of_ne hx.1 (Ne.symm hx.2)
  have hd (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : HasDerivAt F (((√s)^3)⁻¹ * Real.exp (-s - r^2/(4*s))) s :=
    (primitive_deriv hr hs).congr_of_eventuallyEq (hF s hs)
  have ht : Tendsto F atTop (𝓝 (2/r*(Real.exp (-r)*(√Real.pi/2) - Real.exp r*(√Real.pi/2)))) := by
    refine (primitive_top hr).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs using (Function.update_of_ne hs.ne' _ _).symm
  have h := integral_Ioi_of_hasDerivAt_of_nonneg hc hd (fun s _ => by positivity) ht
  rw [h]
  simp only [F,Function.update_self,a]
  field_simp
  ring

def gauss3 (x : Fin 3 → ℝ) (s : ℝ) : ℝ := ∏ k, ((√(4*Real.pi*s))⁻¹ * Real.exp (-x k^2/(4*s)))

theorem gauss_integral {x : Fin 3 → ℝ} (hr : 0 < r) (hx : ∑ k, x k^2 = r^2) :
    ∫ s in Ioi (0:ℝ), Real.exp (-s) * gauss3 x s = Curvature.yukawaG r := by
  have hp := Real.pi_pos
  have he : EqOn (fun s => Real.exp (-s) * gauss3 x s)
      (fun s => ((√(4*Real.pi))^3)⁻¹ * (((√s)^3)⁻¹ * Real.exp (-s - r^2/(4*s)))) (Ioi 0) := by
    intro s hs
    have hs' : 0 < s := hs
    dsimp only [gauss3]
    rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Real.sqrt_mul (by positivity),← Finset.sum_div,Finset.sum_neg_distrib,hx]
    rw [show -s - r^2/(4*s) = -s + -r^2/(4*s) by ring,Real.exp_add]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,subordinated hr]
  have h1 : √(4*Real.pi) = 2*√Real.pi := by
    rw [Real.sqrt_mul (by norm_num),show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have h2 : √Real.pi^2 = Real.pi := Real.sq_sqrt hp.le
  have h3 : 0 < √Real.pi := Real.sqrt_pos.mpr hp
  unfold Curvature.yukawaG
  rw [h1]
  nth_rw 3 [← h2]
  field_simp
  norm_num

/-- Lattice Green functions converge to the Yukawa kernel away from the origin. -/
theorem E_limit {e : ℕ → ℝ} (hl : Tendsto e atTop (𝓝 0)) (hp : ∀ n, 0 < e n) {z : ℕ → Lattice}
    {x : Fin 3 → ℝ} (hz : ∀ k, Tendsto (fun n => e n * z n k) atTop (𝓝 (x k)))
    (hr : 0 < r) (hx : ∑ k, x k^2 = r^2) :
    Tendsto (fun n => E (e n) (z n)) atTop (𝓝 (Curvature.yukawaG r)) := by
  rw [← gauss_integral hr hx]
  obtain ⟨k,hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra! h
    simp only [h] at hx
    norm_num at hx
    exact hr.ne' (pow_eq_zero_iff two_ne_zero |>.mp hx.symm)
  have hk2 : 0 < x k^2/2 := by positivity
  have hev : ∀ᶠ n in atTop, x k^2/2 < (e n * z n k)^2 :=
    ((hz k).pow 2).eventually (lt_mem_nhds (by linarith))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => 2916*(Real.exp (-s/2) * s^(-(1:ℝ)/2))/(x k^2/2)) ?_ ?_ ((half_int.const_mul _).div_const _) ?_
  · exact Eventually.of_forall fun n => damp_meas (hp n) _
  · filter_upwards [hev] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have h1 := damp_far (hp n) hs' (z n) k
    have h2 := damp_nn (hp n) hs'.le (z n)
    rw [Real.norm_of_nonneg h2,le_div_iff₀ hk2]
    calc
      _ ≤ damp (e n) s (z n) * (e n * z n k)^2 := mul_le_mul_of_nonneg_left hn.le h2
      _ = _ := mul_comm _ _
      _ ≤ _ := h1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (tendsto_finsetProd _ fun k _ => heat_gauss hl hp (hz k) hs).const_mul _

end Ordered.CubicWindow
end
