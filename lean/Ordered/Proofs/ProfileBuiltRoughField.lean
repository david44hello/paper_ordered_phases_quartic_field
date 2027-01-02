-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRoughGibbs
public import Ordered.Proofs.ProfileBuiltRoughLaw
public import Ordered.Proofs.ProfileBuiltRoughDefect

/-! The smoothed interacting field and the smoothed noise at time t: moments of
all orders and second moments. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory LatticeGibbs.Quartic
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.RoughPath
open Collars Thermal

variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
  {κ β a v : Fin k → ℝ} {A₀ M A c : ℝ}

theorem index_exists (hs : Setting G L T κ β a v A₀ M A c) : ∃ _ : Fin k, True := by
  by_contra hh
  have : IsEmpty (Fin k) := ⟨fun i => hh ⟨i,trivial⟩⟩
  have h := hs.weight.mass_pos
  rw [hs.weight.mass,Finset.univ_eq_empty,Finset.sum_empty] at h
  exact h.false

theorem constant_ge (hs : Setting G L T κ β a v A₀ M A c) : 1 ≤ c := by
  obtain ⟨i,_⟩ := index_exists hs
  have h0 : 0 < c := hs.heat.hA₀.trans_le hs.heat_le
  have h := (hs.quartic i).1.trans (hs.quartic i).2
  by_contra hh
  have h1 := (one_lt_inv₀ h0).mpr (not_le.mp hh)
  linarith [not_le.mp hh]

theorem coupling_pos (hs : Setting G L T κ β a v A₀ M A c) (i : Fin k) : 0 < κ i :=
  (inv_pos.mpr (zero_lt_one.trans_le (constant_ge hs))).trans_le (hs.quartic i).1

/-- Second moments of two linear combinations. -/
theorem bilinear {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → Fin k → ℝ}
    (hf : ∀ i, MemLp (fun x => f x i) 2 P) (p q : Fin k → ℝ) :
    (∫ x, (∑ i, p i * f x i) * (∑ j, q j * f x j) ∂P) =
      ∑ i, ∑ j, p i * q j * ∫ x, f x i * f x j ∂P := by
  have hi (i j) : Integrable (fun x => p i * q j * (f x i * f x j)) P :=
    ((hf i).integrable_mul (hf j)).const_mul _
  have he (x) : (∑ i, p i * f x i) * (∑ j, q j * f x j) =
      ∑ i, ∑ j, p i * q j * (f x i * f x j) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

section Fixed
variable (hs : Setting G L T κ β a v A₀ M A c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  (F : Flow G hs.heat κ β Ω P)
include hs

/-- A row of the scale propagator with the volume. -/
def row (G : Collars.Grid (Fin k)) (T : ℝ → Fin k → Fin k → ℝ) (t : ℝ) (i j : Fin k) :=
  G.w j * freeResolvent T t i j

theorem row_nonneg (t : ℝ) (i j : Fin k) : 0 ≤ row G T t i j :=
  mul_nonneg (hs.heat.hω j).le (freeResolvent_nonneg hs.heat _ _)

include F in
theorem field_memLp (i : Fin k) : MemLp (fun x => F.Φ x i) 2 P := by
  obtain ⟨J,hJ⟩ : ∃ J, Free G J := ⟨_,hs.law⟩
  have hk := coupling_pos hs
  refine (memLp_two_iff_integrable_sq
    ((measurable_pi_apply i).comp F.measurable).aestronglyMeasurable).mpr ?_
  have h := integrable_pair J 0 (quadraticCoef G J κ β) (quarticCoef G κ) (quartic_pos hJ hk) i i
  rw [← field_law hJ hk F,integrable_map_measure (by fun_prop) F.measurable.aemeasurable] at h
  exact h.congr (ae_of_all _ fun x => (sq (F.Φ x i)).symm)

/-- The path observes the field in independent Gaussian noise. -/
theorem position {t : ℝ} (ht : 1 ≤ t) : ∃ N : Ω → Fin k → ℝ, IndepFun F.Φ N P ∧
    HasGaussianLaw N P ∧ (∀ i, ∫ x, N x i ∂P = 0) ∧
    (∀ i j, ∫ x, N x i * N x j ∂P = if i = j then (t-1) / G.w i else 0) ∧
    ∀ᵐ x ∂P, ∀ i, F.X t x i = ∑ j, G.w j * freeResolvent T t i j * ((t-1) * F.Φ x j + N x j) := by
  have := F.prob
  obtain ⟨N,hm,hI,he,hX⟩ := F.observe t ht
  have h : Exponential P N (fun i j => if i = j then (t-1) / G.w i else 0) := fun b => by
    refine ⟨(he b).1,(he b).2.trans ?_⟩
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 (i) : (∫ x, N x i ∂P) = 0 := by
    simpa [Pi.single_apply] using (h.mean hm.aemeasurable (Pi.single i 1)).1
  refine ⟨N,hI,h.gaussian hm.aemeasurable,h0,h.second hm.aemeasurable fun i j => ?_,hX⟩
  by_cases hij : i = j
  · rw [hij]
  · simp [hij,Ne.symm hij]

/-- The law of the Gaussian path. -/
theorem normal {t : ℝ} (ht : 1 ≤ t) : HasGaussianLaw (F.Y t) P ∧ (∀ i, ∫ x, F.Y t x i ∂P = 0) ∧
    ∀ i j, ∫ x, F.Y t x i * F.Y t x j ∂P = G.C i j - freeResolvent T t i j := by
  have := F.prob
  have hm : AEMeasurable (F.Y t) P :=
    (F.joint.2.1.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have h : Exponential P (F.Y t) (fun i j => G.C i j - freeResolvent T t i j) := F.gaussian t ht
  refine ⟨h.gaussian hm,fun i => ?_,h.second hm fun i j => ?_⟩
  · simpa [Pi.single_apply] using (h.mean hm (Pi.single i 1)).1
  · rw [G.sym i j,freeResolvent_symm hs.heat t i j]

theorem field_second (i j : Fin k) : (∫ x, F.Φ x i * F.Φ x j ∂P) = pairMean G κ β i j :=
  F.gibbs (fun x => x i * x j) (by fun_prop)

theorem field_tame {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) {σ : ℝ} (hσ : 0 < σ)
    (hv : (∑ i, ∑ j, p i * p j * pairMean G κ β i j) ≤ σ^2) :
    Tame P (fun x => ∑ i, p i * F.Φ x i) σ (fun q => 1 + momentConst q) := by
  have := F.prob
  obtain ⟨J,hJ⟩ : ∃ J, Free G J := ⟨_,hs.law⟩
  have hk := coupling_pos hs
  have hl := quartic_pos hJ hk
  let ν := gibbsMeasure J 0 (quadraticCoef G J κ β) (quarticCoef G κ)
  have he : P.map F.Φ = ν := field_law hJ hk F
  have hm : Measurable (fun x => form p (F.Φ x)) := (form_measurable p).comp F.measurable
  have hi (n : ℕ) : (∫ x, form p (F.Φ x)^n ∂P) = ∫ x, form p x^n ∂ν := by
    rw [← he,integral_map F.measurable.aemeasurable (by fun_prop)]
  have hv' : (∫ x, form p x^2 ∂ν) ≤ σ^2 := by
    rw [← hi]
    refine le_trans (le_of_eq ?_) hv
    have h := bilinear (field_memLp hs F) p p
    simp_rw [field_second hs F] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun x => sq _)
  have h0 : 0 ≤ ∫ x, form p x^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  refine Tame.of_even hm.aestronglyMeasurable hσ fun n => ⟨?_,?_⟩
  · have h := form_integrable J (quadraticCoef G J κ β) _ hl p (2*2^n)
    change Integrable _ ν at h
    rw [← he,integrable_map_measure (by fun_prop) F.measurable.aemeasurable] at h
    exact h
  · refine (hi _).trans_le ((form_moment J _ _ hJ.nonneg hl hp n).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hv' _) (momentConst_pos n).le

/-- The kernel error of the interacting two-point function. -/
def pairError (G : Collars.Grid (Fin k)) (T : ℝ → Fin k → Fin k → ℝ) (κ β : Fin k → ℝ)
    (i j : Fin k) := pairMean G κ β i j - freeResolvent T 1 i j

theorem error_le (i j : Fin k) : |pairError G T κ β i j| ≤ c := by
  unfold pairError
  rw [← hs.free]
  exact hs.pair i j

theorem smoothed_second (t : ℝ) (i j : Fin k) :
    (∑ l, ∑ m, row G T t i l * row G T t j m * pairMean G κ β l m) =
      kComp G.w (freeResolvent T t) (kComp G.w (freeResolvent T 1) (freeResolvent T t)) i j +
      kComp G.w (freeResolvent T t) (kComp G.w (pairError G T κ β) (freeResolvent T t)) i j := by
  simp only [kComp,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  rw [freeResolvent_symm hs.heat t m j]
  unfold row pairError
  ring

omit hs in
/-- A quarter power of the scale. -/
theorem quarter {t : ℝ} (ht : 1 ≤ t) : let b := t^(1/4:ℝ)
    1 ≤ b ∧ b^4 = t ∧ √t = b^2 ∧ (∀ q : ℕ, t^((q:ℝ)/4) = b^q) ∧
      ∀ q : ℕ, t^(-3*(q:ℝ)/4) = ((b⁻¹)^3)^q := by
  intro b
  have h0 : 0 ≤ t := zero_le_one.trans ht
  have hb : 1 ≤ b := Real.one_le_rpow ht (by norm_num)
  have hq (q : ℕ) : t^((q:ℝ)/4) = b^q := by
    rw [← Real.rpow_natCast b q,← Real.rpow_mul h0]
    congr 1
    ring
  have h4 : b^4 = t := by
    rw [← hq 4]
    norm_num
  refine ⟨hb,h4,?_,hq,fun q => ?_⟩
  · rw [← h4,show b^4 = (b^2)^2 by ring,Real.sqrt_sq (by positivity)]
  · have h3 := hq (3*q)
    rw [show -3*(q:ℝ)/4 = -(((3*q:ℕ):ℝ)/4) by push_cast; ring,Real.rpow_neg h0,h3]
    rw [← pow_mul,inv_pow]

/-- The smoothed field at time t. -/
theorem smoothed_tame {t : ℝ} (ht : 1 ≤ t) (i : Fin k) :
    Tame P (fun x => ∑ j, row G T t i j * F.Φ x j) (43*c*((t^(1/4:ℝ))⁻¹)^3)
      (fun q => 1 + momentConst q) := by
  obtain ⟨hb,h4,h2,_,_⟩ := quarter ht
  set b := t^(1/4:ℝ)
  have hc := constant_ge hs
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  refine field_tame hs F (row_nonneg hs t i) (by positivity) ?_
  rw [smoothed_second hs]
  have h₁ := smoothed hs.heat ht i i
  have h₂ := (le_abs_self _).trans (defect_smoothed hs.heat (zero_lt_one.trans_le ht) le_rfl
    (error_le hs) i).1
  rw [h2] at h₁
  have h₃ : 42*A₀*(b^2)⁻¹/t ≤ 42*c*(b⁻¹)^6 := by
    rw [← h4]
    have : 42*A₀*(b^2)⁻¹/b^4 = 42*A₀*(b⁻¹)^6 := by field_simp
    rw [this]
    have := hs.heat_le
    gcongr
  have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have h₅ : c/t/t ≤ c*(b⁻¹)^6 := by
    rw [← h4]
    have : c/b^4/b^4 = c*((b⁻¹)^6*(b⁻¹)^2) := by field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ?_) (by linarith)
    exact pow_le_one₀ (by positivity) hi
  have h₆ : 43*c*(b⁻¹)^6 ≤ (43*c*(b⁻¹)^3)^2 := by
    have : (43*c*(b⁻¹)^3)^2 = (43*c)*(43*c*(b⁻¹)^6) := by ring
    rw [this]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  linarith

theorem noise_tame {t : ℝ} (ht : 1 ≤ t) {N : Ω → Fin k → ℝ} (hN : HasGaussianLaw N P)
    (h0 : ∀ i, ∫ x, N x i ∂P = 0)
    (h2 : ∀ i j, ∫ x, N x i * N x j ∂P = if i = j then (t-1) / G.w i else 0) (i : Fin k) :
    Tame P (fun x => ∑ j, row G T t i j * N x j) (43*c*t^(1/4:ℝ)) normalMoment ∧
    (∫ x, ∑ j, row G T t i j * N x j ∂P) = 0 ∧
    ∀ j, (∫ x, (∑ l, row G T t i l * N x l) * (∑ l, row G T t j l * N x l) ∂P) =
      (t-1) * kComp G.w (freeResolvent T t) (freeResolvent T t) i j := by
  obtain ⟨hb,h4,hq,_,_⟩ := quarter ht
  set b := t^(1/4:ℝ)
  have hc := constant_ge hs
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hl (j) : HasGaussianLaw (fun x => N x j) P :=
    hN.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j)
  have hm (j) : MemLp (fun x => N x j) 2 P := (hl j).memLp_two
  have hz : (∫ x, ∑ j, row G T t i j * N x j ∂P) = 0 := by
    rw [integral_finsetSum _ fun j _ => (hl j).integrable.const_mul _]
    exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul,h0,mul_zero]
  have hs₂ (i j) : (∫ x, (∑ l, row G T t i l * N x l) * (∑ l, row G T t j l * N x l) ∂P) =
      (t-1) * kComp G.w (freeResolvent T t) (freeResolvent T t) i j := by
    rw [bilinear hm]
    simp_rw [h2,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [kComp,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold row
    rw [freeResolvent_symm hs.heat t l j]
    have := (hs.heat.hω l).ne'
    field_simp
  refine ⟨gaussian_tame ?_ hz (by positivity) ?_,hz,hs₂ i⟩
  · have h := hN.map_fun (∑ j, row G T t i j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j)
    simpa using h
  · have h₁ : (∫ x, (∑ j, row G T t i j * N x j)^2 ∂P) =
        (t-1) * kComp G.w (freeResolvent T t) (freeResolvent T t) i i := by
      rw [← hs₂ i i]
      exact integral_congr_ae (ae_of_all _ fun x => sq _)
    rw [h₁]
    have h₂ := comp_le hs.heat ht le_rfl i i
    rw [hq] at h₂
    have h₃ := comp_nonneg hs.heat t t i i
    have hA := hs.heat_le
    have hA₀ := hs.heat.hA₀
    refine (mul_le_mul (by linarith : t-1 ≤ b^4) h₂ h₃ (by positivity)).trans ?_
    have h₅ : b^4*(7*A₀*(b^2)⁻¹) = 7*A₀*b^2 := by field_simp
    rw [h₅]
    have h₆ : (43*c*b)^2 = (43*c)*(43*c*b^2) := by ring
    rw [h₆]
    have h₇ : 7*A₀*b^2 ≤ 43*c*b^2 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    exact h₇.trans (le_mul_of_one_le_left (by positivity) (by linarith))

end Fixed

end Ordered.Profile.Built.RoughPath
end
