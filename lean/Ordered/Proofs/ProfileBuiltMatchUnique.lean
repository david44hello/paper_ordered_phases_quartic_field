-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchFree
public import Ordered.Proofs.ProfileBuiltRingGauss

/-! A free law determines its conductances, and a change of metric determines its potential. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Charts Curvature

variable {k : ℕ}

theorem match_density_eq {u v : (Fin k → ℝ) → ℝ} (hu : Continuous u) (hv : Continuous v)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : (fun x => c * Real.exp (-u x)) =ᵐ[volume] fun x => c' * Real.exp (-v x))
    (h₀ : u 0 = v 0) : u = v := by
  have h₁ : Continuous (fun x => c * Real.exp (-u x)) := by fun_prop
  have h₂ : Continuous (fun x => c' * Real.exp (-v x)) := by fun_prop
  have he := (Continuous.ae_eq_iff_eq volume h₁ h₂).mp h
  have hz : c * Real.exp (-u 0) = c' * Real.exp (-v 0) := congrFun he 0
  rw [h₀] at hz
  have hcc := mul_right_cancel₀ (Real.exp_pos _).ne' hz
  funext x
  have hx : c * Real.exp (-u x) = c' * Real.exp (-v x) := congrFun he x
  rw [hcc] at hx
  have := Real.exp_injective (mul_left_cancel₀ hc'.ne' hx)
  linarith

theorem match_quadratic_zero (w : Fin k → ℝ) (J : Fin k → Fin k → ℝ) : quadratic w J 0 = 0 := by
  simp [quadratic]

theorem match_quadratic_unique {G : Collars.Grid (Fin k)} {J J' : Fin k → Fin k → ℝ}
    (h : Free G J) (h' : Free G J') : quadratic G.w J = quadratic G.w J' := by
  obtain ⟨z,hz⟩ := h.density
  obtain ⟨z',hz'⟩ := h'.density
  have _ := h.prob
  have i₁ := ring_weight_integrable h.positive h.nonneg
  have i₂ := ring_weight_integrable h'.positive h'.nonneg
  have p₁ := ring_weight_pos h.positive h.nonneg
  have p₂ := ring_weight_pos h'.positive h'.nonneg
  refine match_density_eq (ring_quadratic_continuous _ _) (ring_quadratic_continuous _ _)
    (inv_pos.mpr p₁) (inv_pos.mpr p₂) ?_ ((match_quadratic_zero _ _).trans (match_quadratic_zero _ _).symm)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (i₁.const_mul _) (i₂.const_mul _)
    fun s hs _ => ?_
  have e₁ := ring_free_integral hz (s.indicator fun _ => 1)
  have e₂ := ring_free_integral hz' (s.indicator fun _ => 1)
  have hi (J : Fin k → Fin k → ℝ) : (∫ x, Real.exp (-quadratic G.w J x) *
      s.indicator (fun _ => (1:ℝ)) x) = ∫ x in s, Real.exp (-quadratic G.w J x) := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hi] at e₁ e₂
  rw [integral_const_mul,integral_const_mul]
  exact e₁.symm.trans e₂

theorem match_polar {w : Fin k → ℝ} {J : Fin k → Fin k → ℝ} (hv : (⟨w,J⟩ : Mesh (Fin k)).Valid)
    (x y : Fin k → ℝ) : quadratic w J (x+y) - quadratic w J x - quadratic w J y =
      (⟨w,J⟩ : Mesh (Fin k)).pair x ((⟨w,J⟩ : Mesh (Fin k)).op y) := by
  rw [hv.integration_by_parts]
  have h₁ : ∑ i, w i * (x+y) i^2 = (∑ i, w i * x i^2) + (∑ i, w i * y i^2) +
      2*∑ i, w i * x i * y i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
  have h₂ : ∑ i, ∑ j, J i j * ((x+y) i - (x+y) j)^2 = (∑ i, ∑ j, J i j * (x i - x j)^2) +
      (∑ i, ∑ j, J i j * (y i - y j)^2) +
      4*∑ i, ∑ j, J i j * (x i - x j) * (y i - y j) / 2 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply,Pi.add_apply]; ring
  unfold quadratic Mesh.pair Mesh.form
  rw [h₁,h₂]
  ring

theorem match_conductance_unique {G : Collars.Grid (Fin k)} {J J' : Fin k → Fin k → ℝ}
    (h : Free G J) (h' : Free G J') {i j : Fin k} (hij : i ≠ j) : J i j = J' i j := by
  let M : Mesh (Fin k) := ⟨G.w,J⟩
  let M' : Mesh (Fin k) := ⟨G.w,J'⟩
  have hv : M.Valid := ⟨h.positive,h.symm,h.nonneg⟩
  have hv' : M'.Valid := ⟨h'.positive,h'.symm,h'.nonneg⟩
  have hq := match_quadratic_unique h h'
  let y : Fin k → ℝ := Pi.single j 1
  have hp : M.pair (M.delta i) (M.op y) = M'.pair (M'.delta i) (M'.op y) := by
    rw [← match_polar hv,← match_polar hv',hq]
    rfl
  have hd (N : Mesh (Fin k)) (hN : N.Valid) (u : Fin k → ℝ) : N.pair (N.delta i) u = u i := by
    rw [N.pair_comm,hN.delta_pair]
  rw [hd M hv,hd M' hv'] at hp
  have hl (N : Mesh (Fin k)) : N.op y i = -N.c i j / N.w i := by
    change y i + N.lap y i = _
    have hy : y i = 0 := Pi.single_eq_of_ne hij 1
    rw [hy,zero_add,Mesh.lap,hy]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [y]
    · intro l _ hl
      simp [y,hl]
    · intro hn
      exact absurd (Finset.mem_univ j) hn
  rw [hl,hl] at hp
  have := (div_left_inj₀ (h.positive i).ne').mp hp
  linarith

end Ordered.Profile.Built
end
