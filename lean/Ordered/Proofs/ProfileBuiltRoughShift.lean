-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRoughHeat

/-! The heat shift of a resolvent, its row mass, and the growth of a slowly
varying weight under the heat flow. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Ordered.Profile.Built.RoughPath
open Thermal

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
  {T : ℝ → I → I → ℝ} {A : ℝ}

/-- The heat shift of the resolvent is a tail of the Laplace integral. -/
theorem shifted (h : MarkovHeatSemigroup w L T A) {v u : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (i l : I) :
    (∑ j, w j * T u i j * freeResolvent T v j l) = Real.exp (v*u) * tailResolvent T v u i l := by
  have h₁ : (∑ j, w j * T u i j * freeResolvent T v j l) =
      ∫ s in Ioi (0:ℝ), Real.exp (-v*s) * T (s+u) i l := by
    unfold freeResolvent
    simp_rw [← integral_const_mul]
    rw [← setIntegral_finset_sum_fn _ fun j _ =>
      (h.integrableOn_exp_p hv j l le_rfl).const_mul (w j * T u i j)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    change (∑ j, w j * T u i j * (Real.exp (-v*s) * T s j l)) = _
    rw [add_comm s u,← h.semi u hu s (le_of_lt hs) i l,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₂ := (measurePreserving_add_right volume u).setIntegral_preimage_emb
    (measurableEmbedding_addRight u) (fun s => Real.exp (-v*s) * T s i l) (Ioi u)
  rw [preimage_add_const_Ioi,sub_self] at h₂
  rw [h₁,tailResolvent,← h₂,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  change _ = Real.exp (v*u) * (Real.exp (-v*(s+u)) * T (s+u) i l)
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem shifted_mass (h : MarkovHeatSemigroup w L T A) {v u : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (i : I) :
    (∑ l, w l * ∑ j, w j * T u i j * freeResolvent T v j l) = 1/v := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (j) : (∑ l, w l * (w j * T u i j * freeResolvent T v j l)) = w j * T u i j * (1/v) := by
    rw [← freeResolvent_row_sum h hv j,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [he]
  rw [← Finset.sum_mul,h.markov u hu i,one_mul]

/-- The heat increment of the resolvent has small row mass. -/
theorem defect_mass (h : MarkovHeatSemigroup w L T A) {v u : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (i : I) :
    (∑ l, w l * |freeResolvent T v i l - ∑ j, w j * T u i j * freeResolvent T v j l|) ≤
      2 * min 1 (v*u) / v := by
  let q := Real.exp (v*u)
  let R := fun l => tailResolvent T v u i l
  have hq : 1 ≤ q := Real.one_le_exp (mul_nonneg hv.le hu)
  have hR (l) : 0 ≤ R l := tailResolvent_nonneg h hu i l
  have hb (l) : |freeResolvent T v i l - ∑ j, w j * T u i j * freeResolvent T v j l| ≤
      (freeResolvent T v i l - R l) + (q-1)*R l := by
    rw [shifted h hv hu]
    have hp : 0 ≤ freeResolvent T v i l - R l := by
      change 0 ≤ freeResolvent T v i l - tailResolvent T v u i l
      rw [tailResolvent_eq_sub h hv hu,sub_sub_cancel]
      exact intervalIntegral.integral_nonneg hu fun s hs =>
        mul_nonneg (Real.exp_pos _).le (h.nonneg s hs.1 _ _)
    have hm : 0 ≤ (q-1)*R l := mul_nonneg (by linarith) (hR l)
    change |freeResolvent T v i l - q*R l| ≤ _
    rw [abs_le]
    constructor <;> linarith
  have hm : (∑ l, w l * R l) = q⁻¹/v := by
    have hs := shifted_mass h hv hu i
    simp_rw [shifted h hv hu] at hs
    change (∑ l, w l * (q * R l)) = _ at hs
    have he : (∑ l, w l * (q*R l)) = q * ∑ l, w l * R l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [he] at hs
    have : q ≠ 0 := by positivity
    field_simp at hs ⊢
    linarith
  refine (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hb l) (h.hω l).le).trans ?_
  have he : (∑ l, w l * ((freeResolvent T v i l - R l) + (q-1)*R l)) =
      (∑ l, w l * freeResolvent T v i l) + (q-2) * ∑ l, w l * R l := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [he,hm,freeResolvent_row_sum h hv]
  have hq₀ : q ≠ 0 := by positivity
  have he : 1/v + (q-2)*(q⁻¹/v) = 2*(1-q⁻¹)/v := by field_simp; ring
  rw [he]
  have hi : q⁻¹ = Real.exp (-(v*u)) := (Real.exp_neg _).symm
  have h1 := Real.add_one_le_exp (-(v*u))
  have h2 : 0 ≤ q⁻¹ := by positivity
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_min ?_ ?_) zero_le_two) hv.le
  · linarith
  · rw [hi]; linarith

/-- Growth of a slowly varying weight under the heat flow. -/
theorem weight_growth (h : MarkovHeatSemigroup w L T A) {v : I → ℝ} {q : ℝ}
    (hv : ∀ i, |matAct L v i| ≤ q * v i) {u : ℝ} (hu : 0 ≤ u) (i : I) :
    (∑ j, w j * T u i j * v j) ≤ Real.exp (q*u) * v i := by
  let F := fun s => ∑ j, w j * v j * T s j i
  have hd (s) : HasDerivAt F (-∑ j, w j * T s j i * matAct L v j) s := by
    have hh := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (h.hasDeriv j i s).const_mul (w j * v j)
    refine hh.congr_deriv ?_
    have hs := h.hL.self_adjoint v (fun y => T s y i)
    unfold wInner at hs
    simp only [mul_neg,Finset.sum_neg_distrib]
    rw [hs]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  let E := fun s => Real.exp (-q*s) * F s
  have hE (s) : HasDerivAt E (Real.exp (-q*s) * (-(q * F s + ∑ j, w j * T s j i * matAct L v j))) s := by
    have hx : HasDerivAt (fun s => Real.exp (-q*s)) (Real.exp (-q*s) * -q) s := by
      have := ((hasDerivAt_id s).const_mul (-q)).exp
      simpa using this
    exact (hx.mul (hd s)).congr_deriv (by ring)
  have hm : AntitoneOn E (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hE s).continuousAt.continuousWithinAt)
      (fun s _ => (hE s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hE s).deriv]
    rw [interior_Ici] at hs
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr ?_)
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    have hp := mul_nonneg (h.hω j).le (h.nonneg s (le_of_lt hs) j i)
    have := mul_nonneg hp (by linarith [neg_abs_le (matAct L v j),hv j] : 0 ≤ q*v j + matAct L v j)
    linarith
  have hh := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  have h0 : F 0 = v i := by
    change (∑ j, w j * v j * T 0 j i) = _
    rw [Finset.sum_eq_single i]
    · rw [h.p_zero,ite_eq_left rfl]
      field_simp [(h.hω i).ne']
    · intro j _ hj
      rw [h.p_zero,ite_eq_right hj,mul_zero]
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  have he : (∑ j, w j * T u i j * v j) = F u :=
    Finset.sum_congr rfl fun j _ => by rw [h.symm u hu i j]; ring
  change Real.exp (-q*u) * F u ≤ Real.exp (-q*0) * F 0 at hh
  rw [mul_zero,Real.exp_zero,one_mul,h0] at hh
  rw [he]
  have := mul_le_mul_of_nonneg_left hh (Real.exp_pos (q*u)).le
  rwa [← mul_assoc,← Real.exp_add,show q*u + -q*u = 0 by ring,Real.exp_zero,one_mul] at this

end Ordered.Profile.Built.RoughPath
end
