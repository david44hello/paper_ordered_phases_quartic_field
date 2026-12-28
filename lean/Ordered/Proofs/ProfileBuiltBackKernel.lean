-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBackKernelIncrement

/-! Rows of the propagator at time t and of its powers, with and without the weight, from the heat bound alone. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

theorem back_kernel (c : ℝ) : ∃ c₁ : ℝ, ∀ {k : ℕ} (G : Collars.Grid (Fin k))
    {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {κ β a v : Fin k → ℝ} {A₀ M A : ℝ}
    (_ : Setting G L T κ β a v A₀ M A c), ∀ t ≥ 1, BackKernel G T v t c₁ := by
  refine ⟨10^8*(1+c)^4,fun {k} G {L T κ β a v A₀ M A} hs t ht => ?_⟩
  have h := hs.heat
  have hA := h.hA₀
  have hw := h.hω
  have hv (i) := (hs.weight.positive i).1
  have ht0 : 0 < t := by linarith
  have hc : 0 < c := hA.trans_le hs.heat_le
  have hL (i) : -(v i/8) ≤ matAct L v i := by
    have := (abs_le.mp (hs.weight.slow 1 (by norm_num) i)).1
    simpa only [zpow_one] using this
  set b := (1+c)^4 with hb
  have h1 : 1 ≤ b := one_le_pow₀ (by linarith)
  have hA1 : A₀ ≤ 1+c := by linarith [hs.heat_le]
  have hA2 : A₀ ≤ b := hA1.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hA3 : A₀^2 ≤ b := (pow_le_pow_left₀ hA.le hA1 2).trans
    (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hA4 : A₀^4 ≤ b := pow_le_pow_left₀ hA.le hA1 4
  have e₁ : t^(-1:ℝ) = t⁻¹ := Real.rpow_neg_one t
  have e₂ : t^(-2:ℝ) = t⁻¹*t⁻¹ := by
    rw [show (-2:ℝ) = -1+-1 by norm_num,Real.rpow_add ht0,e₁]
  have e₃ : t^(-4:ℝ) = (t⁻¹)^4 := by
    rw [show (-4:ℝ) = -2+-2 by norm_num,Real.rpow_add ht0,e₂]
    ring
  have e₄ : t^(1/2:ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
  have e₅ : t^(-1/2:ℝ) = (Real.sqrt t)⁻¹ := by
    rw [show (-1/2:ℝ) = -(1/2) by norm_num,Real.rpow_neg ht0.le,e₄]
  have hq : 0 < t⁻¹ := inv_pos.mpr ht0
  have hr : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht0)
  have row (i) : ∑ j, G.w j * freeResolvent T t i j ≤ t⁻¹ := by
    rw [freeResolvent_row_sum h ht0 i,one_div]
  have col (i) : ∑ j, G.w j * freeResolvent T t i j * v j ≤ 2*t⁻¹*v i := by
    refine (backRow_weight h hL ht i).trans ?_
    rw [div_eq_mul_inv,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hv i).le
    rw [show 2*t⁻¹ = (t/2)⁻¹ by rw [inv_div]; ring]
    exact inv_anti₀ (by linarith) (by linarith)
  have hcomp (f : Fin k → ℝ) (i) : ∑ j, G.w j * square G T t i j * f j =
      ∑ l, G.w l * freeResolvent T t i l * ∑ j, G.w j * freeResolvent T t l j * f j := by
    unfold square
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hK := freeResolvent_nonneg h (v := t)
  exact {
    one := by linarith
    nonneg := hK
    row := fun i => by
      rw [e₁]
      exact (row i).trans (le_mul_of_one_le_left hq.le (by linarith))
    col := fun i => by
      rw [e₁]
      exact (col i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hq.le) (hv i).le)
    row₂ := fun i => by
      rw [e₅]
      exact (freeResolvent_row_L2 h ht i).trans
        (mul_le_mul_of_nonneg_right (by linarith) hr.le)
    col₂ := fun i => by
      rw [e₅]
      exact (backRow_square_weight h (fun i => (hv i).le) hL ht i).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr.le) (hv i).le)
    rowH := fun i => by
      rw [e₂]
      have h₁ := hcomp (fun _ => 1) i
      simp only [mul_one] at h₁
      rw [h₁]
      refine (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (row l)
        (mul_nonneg (hw l).le (hK i l))).trans ?_
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (row i) hq.le).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    colH := fun i => by
      rw [e₂,hcomp v i]
      refine (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (col l)
        (mul_nonneg (hw l).le (hK i l))).trans ?_
      have h₁ := mul_le_mul_of_nonneg_left (col i) (show 0 ≤ 2*t⁻¹ by positivity)
      rw [Finset.mul_sum] at h₁
      refine (le_of_eq (Finset.sum_congr rfl fun l _ => by ring)).trans (h₁.trans ?_)
      have h₂ := mul_le_mul_of_nonneg_right (show 4 ≤ 10^8*b by linarith)
        (show 0 ≤ t⁻¹*t⁻¹*v i from mul_nonneg (by positivity) (hv i).le)
      linarith
    cube := fun i => by
      obtain ⟨h₁,h₂⟩ := backRow_cube h i t ht
      simp only [hs.free]
      refine ⟨fun j => pow_le_pow_left₀ (hK i j) (h₁ j) 3,h₂.trans ?_⟩
      refine mul_le_mul_of_nonneg_right (by linarith) ?_
      unfold ell
      linarith [Real.log_nonneg ht]
    variance := fun i => by
      obtain ⟨h₁,h₂⟩ := backRow_variance h i t ht
      rw [hs.free,abs_of_nonneg h₁,e₄]
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg t))
    increment := fun f => by
      rw [e₃]
      have h₁ : Weighted.act G.w (square G T t) f = Weighted.act G.w (freeResolvent T t)
          (Weighted.act G.w (freeResolvent T t) f) := funext fun i => hcomp f i
      rw [h₁]
      refine (backInc_kernel h hv hL ht f).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (Weighted.energy_nonneg (fun i => (hw i).le) (fun i => (hv i).le) f))
      have : 58*(972*A₀^2)^2 = 54797472*A₀^4 := by ring
      linarith }

end Ordered.Profile.Built
end
