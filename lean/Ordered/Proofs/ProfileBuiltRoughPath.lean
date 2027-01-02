-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRoughField

/-! The interacting path and the Gaussian path: moments of all orders from the
smoothed field and the independent noise, the covariance, and the drift. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory LatticeGibbs.Quartic
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.RoughPath
open Collars Thermal

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
  {κ β a v : Fin k → ℝ} {A₀ M A c : ℝ}

def pathConst (q : ℕ) : ℝ := 2^q * ((1+momentConst q)+normalMoment q)

theorem pathConst_nonneg (q : ℕ) : 0 ≤ pathConst q := by
  have := (momentConst_pos q).le
  have := normalMoment_nonneg q
  unfold pathConst
  positivity

section Fixed
variable (hs : Setting G L T κ β a v A₀ M A c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  (F : Flow G hs.heat κ β Ω P)
include hs

/-- Moments and covariance of the interacting path. -/
theorem path_tame {t : ℝ} (ht : 1 ≤ t) :
    (∀ i, Tame P (fun x => F.X t x i) (43*c*t^(1/4:ℝ)) pathConst) ∧
    ∀ i j, (∫ x, F.X t x i * F.X t x j ∂P) = freeResolvent T 1 i j - freeResolvent T t i j +
      (t-1)^2 * kComp G.w (freeResolvent T t)
        (kComp G.w (pairError G T κ β) (freeResolvent T t)) i j := by
  have := F.prob
  obtain ⟨N,hI,hN,h0,h2,hX⟩ := position hs F ht
  have hn := noise_tame hs ht hN h0 h2
  have hf := smoothed_tame hs F ht
  let f := fun i x => ∑ j, row G T t i j * F.Φ x j
  let n := fun i x => ∑ j, row G T t i j * N x j
  have hx (i) : (fun x => (t-1) * f i x + n i x) =ᵐ[P] fun x => F.X t x i := by
    filter_upwards [hX] with x hx
    rw [hx i]
    simp only [f,n,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold row; ring
  obtain ⟨hb,h4,_,_,_⟩ := quarter ht
  have hc := constant_ge hs
  have hb0 : 0 < t^(1/4:ℝ) := zero_lt_one.trans_le hb
  have hg (i) : Tame P (fun x => (t-1) * f i x) (43*c*t^(1/4:ℝ)) (fun q => 1+momentConst q) := by
    refine ((hf i).scale (t-1)).mono (by positivity) ?_ (fun _ => le_rfl)
      (fun q => by linarith [momentConst_pos q])
    rw [abs_of_nonneg (by linarith : 0 ≤ t-1)]
    set b := t^(1/4:ℝ)
    have h₁ : b^4*(43*c*(b⁻¹)^3) = 43*c*b := by field_simp
    rw [← h₁]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨fun i => ((hg i).add (hn i).1).congr (hx i),fun i j => ?_⟩
  have mf (i) := (hf i).memLp
  have mn (i) := (hn i).1.memLp
  have cross (i j) : (∫ x, f i x * n j x ∂P) = 0 := by
    have hi : IndepFun (f i) (n j) P :=
      hI.comp (φ := fun y : Fin k → ℝ => ∑ l, row G T t i l * y l)
        (ψ := fun y : Fin k → ℝ => ∑ l, row G T t j l * y l) (by fun_prop) (by fun_prop)
    rw [hi.integral_fun_mul_eq_mul_integral (mf i).aestronglyMeasurable (mn j).aestronglyMeasurable,(hn j).2.1,mul_zero]
  have e₁ : (∫ x, F.X t x i * F.X t x j ∂P) =
      ∫ x, ((t-1)^2 * (f i x * f j x) + (t-1) * (f i x * n j x)) +
        ((t-1) * (f j x * n i x) + n i x * n j x) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hx i,hx j] with x h₁ h₂
    rw [← h₁,← h₂]
    ring
  have i₁ := ((mf i).integrable_mul (mf j)).const_mul ((t-1)^2)
  have i₂ := ((mf i).integrable_mul (mn j)).const_mul (t-1)
  have i₃ := ((mf j).integrable_mul (mn i)).const_mul (t-1)
  have i₄ := (mn i).integrable_mul (mn j)
  rw [e₁]
  have e₂ := integral_add (i₁.add i₂) (i₃.add i₄)
  refine e₂.trans ?_
  have e₃ := integral_add i₁ i₂
  have e₄ := integral_add i₃ i₄
  refine (congrArg₂ (·+·) e₃ e₄).trans ?_
  have e₅ : (∫ x, f i x * f j x ∂P) =
      kComp G.w (freeResolvent T t) (kComp G.w (freeResolvent T 1) (freeResolvent T t)) i j +
      kComp G.w (freeResolvent T t) (kComp G.w (pairError G T κ β) (freeResolvent T t)) i j := by
    rw [← smoothed_second hs]
    have h := bilinear (field_memLp hs F) (row G T t i) (row G T t j)
    simp_rw [field_second hs F] at h
    exact h
  have e₆ := (hn i).2.2 j
  have e₇ := free_covariance hs.heat ht i j
  have c₁ := cross i j
  have c₂ := cross j i
  simp only [Pi.mul_apply,integral_const_mul]
  rw [e₅,c₁,c₂]
  change _ + (_ + ∫ x, (∑ l, row G T t i l * N x l) * (∑ l, row G T t j l * N x l) ∂P) = _
  rw [e₆,← e₇]
  ring

/-- Moments of the Gaussian path. -/
theorem gaussian_path {t : ℝ} (ht : 1 ≤ t) (i : Fin k) :
    Tame P (fun x => F.Y t x i) (43*c*t^(1/4:ℝ)) normalMoment := by
  obtain ⟨hY,h0,h2⟩ := normal hs F ht
  obtain ⟨hb,_,hq,_,_⟩ := quarter ht
  have hc := constant_ge hs
  set b := t^(1/4:ℝ)
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  refine gaussian_tame (hY.map_fun
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i)) (h0 i) (by positivity) ?_
  have h₁ : (∫ x, F.Y t x i^2 ∂P) = freeResolvent T 1 i i - freeResolvent T t i i := by
    rw [← hs.free,← h2]
    exact integral_congr_ae (ae_of_all _ fun x => sq _)
  change (∫ x, F.Y t x i^2 ∂P) ≤ _
  rw [h₁]
  have h₂ := gap hs.heat ht i i
  rw [hq] at h₂
  have h₃ : 21*A₀*b^2 ≤ 43*c*b^2 :=
    mul_le_mul_of_nonneg_right (by linarith [hs.heat_le,hs.heat.hA₀]) (by positivity)
  have h₆ : (43*c*b)^2 = (43*c)*(43*c*b^2) := by ring
  rw [h₆]
  exact h₂.trans (h₃.trans (le_mul_of_one_le_left (by positivity) (by linarith)))

/-- Moments of the drift. -/
theorem drift_tame {t : ℝ} (ht : 1 ≤ t) (i : Fin k) :
    Tame P (fun x => ∑ j, G.w j * square G T t i j * F.g t x j) (43*c*((t^(1/4:ℝ))⁻¹)^3)
      (fun q => 2^q * (pathConst q + (1+momentConst q))) := by
  have := F.prob
  obtain ⟨hb,h4,_,_,_⟩ := quarter ht
  have ht' := zero_lt_one.trans_le ht
  have hX : Tame P (fun x => ∑ j, row G T t i j * F.X t x j) (43*c*((t^(1/4:ℝ))⁻¹)^3) pathConst := by
    have h := Tame.average (path_tame hs F ht).1 (row_nonneg hs t i) (one_div_pos.mpr ht')
      (freeResolvent_row_sum hs.heat ht' i)
    have hb0 : 0 < t^(1/4:ℝ) := zero_lt_one.trans_le hb
    have he : 1/t*(43*c*t^(1/4:ℝ)) = 43*c*((t^(1/4:ℝ))⁻¹)^3 := by
      set b := t^(1/4:ℝ)
      rw [← h4]
      field_simp
    rwa [he] at h
  have hΦ := (smoothed_tame hs F ht i).conditional (F.le t)
  have hE := (hΦ.scale (-1))
  rw [abs_neg,abs_one,one_mul] at hE
  refine (hX.add hE).congr ?_
  have hi (j) : Integrable (fun x => F.Φ x j) P := (field_memLp hs F j).integrable (by norm_num)
  have hc : P[fun x => ∑ j, row G T t i j * F.Φ x j | F.past t] =ᵐ[P]
      fun x => ∑ j, row G T t i j * (P[fun x => F.Φ x j | F.past t]) x := by
    have h₁ := condExp_finsetSum (μ := P) (s := Finset.univ)
      (f := fun j x => row G T t i j * F.Φ x j) (fun j _ => (hi j).const_mul _) (F.past t)
    have h₂ (j) := condExp_smul (μ := P) (row G T t i j) (fun x => F.Φ x j) (F.past t)
    have h₃ : (∑ j, fun x => row G T t i j * F.Φ x j) = fun x => ∑ j, row G T t i j * F.Φ x j := by
      funext x
      simp
    rw [h₃] at h₁
    filter_upwards [h₁,ae_all_iff.mpr h₂] with x h₁ h₂
    rw [h₁,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => h₂ j
  filter_upwards [F.field t ht i,hc] with x h₁ h₂
  rw [h₁,h₂]
  simp only [mul_sub,Finset.sum_sub_distrib,row]
  ring

end Fixed

end Ordered.Profile.Built.RoughPath
end
