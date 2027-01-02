-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBackPartsSecond

/-! The bounds of the five parts of the drift at one time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical InnerProductSpace
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

theorem back_parts (c : ℝ) (c' : ℕ → ℝ) (d c₁ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {k : ℕ} (G : Collars.Grid (Fin k))
    {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {κ β a v : Fin k → ℝ} {A₀ M A : ℝ}
    (hs : Setting G L T κ β a v A₀ M A c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω},
    IsProbabilityMeasure P → ∀ t ≥ 1, BackKernel G T v t c₁ →
    ∀ x g : Ω → Fin k → ℝ, (∀ i, AEStronglyMeasurable (fun z => g z i) P) →
    Rough G T v P M t c' x →
    (∀ (q : ℕ) i, Integrable (fun z => |∑ j, G.w j * square G T t i j * g z j|^q) P ∧
      (∫ z, |∑ j, G.w j * square G T t i j * g z j|^q ∂P) ≤ c' q * t^(-3*(q:ℝ)/4)) →
    PolyBounds G a v P M t d (scaled G T κ β hs.heat.symm t) (square G T t) x →
    let S := scaled G T κ β hs.heat.symm t
    let H := square G T t
    BackSize G v P M 2 (fun z => backPr S H (x z)) (C*t^(-5/4:ℝ)*ell t) ∧
    BackSize G v P M 2 (fun z => backBad S H t (x z) (g z)) (C*t^(-3:ℝ)) ∧
    ∀ y, BackSize G v P M 2 (fun z => backRest S (x z) (g z)) y →
      BackSize G v P M 2 (fun z => backPe S H t (x z) (g z)) (C*t^(-11/8:ℝ)*y) ∧
      BackSize G v P M 2 (fun z => backDet S H (g z)) (C*t^(-2:ℝ)*ell t*(t^(3/4:ℝ)+y)) ∧
      BackSize G v P M 2 (fun z => backPoly S H t (x z) (g z)) (C*t^(-15/8:ℝ)*(t^(3/4:ℝ)+y)) := by
  let B := 1 + |c| + |c₁| + |d| + |c' 4|
  have b₁ : c ≤ B := by unfold B; linarith [le_abs_self c,abs_nonneg c₁,abs_nonneg d,abs_nonneg (c' 4)]
  have b₂ : c₁ ≤ B := by unfold B; linarith [le_abs_self c₁,abs_nonneg c,abs_nonneg d,abs_nonneg (c' 4)]
  have b₃ : d ≤ B := by unfold B; linarith [le_abs_self d,abs_nonneg c₁,abs_nonneg c,abs_nonneg (c' 4)]
  have b₄ : |c' 4| ≤ B := by unfold B; linarith [abs_nonneg c₁,abs_nonneg d,abs_nonneg c]
  have hB : 1 ≤ B := by unfold B; linarith [abs_nonneg c₁,abs_nonneg d,abs_nonneg c,abs_nonneg (c' 4)]
  clear_value B
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have z₁ := zero_le_one.trans (backZc_one c' 8)
  have z₂ := zero_le_one.trans (backZc_one c' 808)
  have z₃ := zero_le_one.trans (backZc_one c' 816)
  let C₁ := 26*B^4*backZc c' 8
  let C₂ := 2184*B^4*backZc c' 808 + 64000*B^5*(backZc c' 816 + B)
  let C₃ := 26*B^3
  let C₄ := 15360*B^5
  let C₅ := 640000*B^7
  have k₁ : 0 ≤ C₁ := by positivity
  have k₂ : 0 ≤ C₂ := by positivity
  have k₃ : 0 ≤ C₃ := by positivity
  have k₄ : 0 ≤ C₄ := by positivity
  have k₅ : 0 ≤ C₅ := by positivity
  refine ⟨C₁+C₂+C₃+C₄+C₅,by positivity,
    fun {k} G {L T κ β a v A₀ M A} hs {Ω} _ {P} hP t ht hk x g hg hr hu hp => ?_⟩
  intro S H
  have hp₀ : 0 < t := zero_lt_one.trans_le ht
  have hl : 1 ≤ ell t := by unfold ell; linarith [Real.log_nonneg ht]
  have hv (i) := (hs.weight.positive i).1
  have hw := hs.heat.hω
  have up {p : ℝ} : c₁*t^p ≤ B*t^p := mul_le_mul_of_nonneg_right b₂ (Real.rpow_nonneg hp₀.le _)
  have hsym (i j) : H j i = H i j :=
    back_square_symm G T t (fun i j => Thermal.freeResolvent_symm hs.heat t i j) i j
  have h : BackAt G v P M S H t B c' x g := {
    W := ⟨hw,hv,hs.weight.mass,hs.weight.mass_pos⟩
    prob := hP
    time := ht
    one := hB
    vol := rfl
    lam := fun i => by
      have h₁ : 0 < c := (hv i).trans_le (hs.weight.positive i).2
      have h₂ : 0 < κ i := (inv_pos.mpr h₁).trans_le (hs.quartic i).1
      change |κ i| ≤ B
      rw [abs_of_pos h₂]
      exact (hs.quartic i).2.trans b₁
    bare := fun i => (hs.bare i).trans b₁
    var := fun i => (hk.variance i).trans up
    posK := hk.nonneg
    row := fun i => (hk.row i).trans up
    col := fun i => (hk.col i).trans (mul_le_mul_of_nonneg_right up (hv i).le)
    row₂ := fun i => (hk.row₂ i).trans up
    col₂ := fun i => (hk.col₂ i).trans (mul_le_mul_of_nonneg_right up (hv i).le)
    posH := fun i j => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hw l).le (hk.nonneg i l)) (hk.nonneg l j)
    symH := hsym
    rowH := fun i => (hk.rowH i).trans up
    colH := fun i => (hk.colH i).trans (mul_le_mul_of_nonneg_right up (hv i).le)
    cube := fun i => ⟨(hk.cube i).1,(hk.cube i).2.trans
      (mul_le_mul_of_nonneg_right b₂ (zero_le_one.trans hl))⟩
    increment := fun f => (hk.increment f).trans (mul_le_mul_of_nonneg_right up
      (Weighted.energy_nonneg (fun i => (hw i).le) (fun i => (hv i).le) f))
    xm := hr.measurable
    gm := hg
    moments := hr.moments
    drift := fun i => by
      refine ⟨(hu 4 i).1,(hu 4 i).2.trans ?_⟩
      refine (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hp₀.le _)).trans ?_
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num))).trans b₄
    first := fun q hq => BackSize.weaken
      ⟨fun i => back_meas (F := fun y => Polynomial.p S y i) (back_continuous_p S i) hr.measurable,
        (hp.first q (by rcases hq with rfl | rfl <;> simp)).1⟩
      (mul_le_mul_of_nonneg_right b₃ (Real.rpow_nonneg hp₀.le _))
    second := fun q hq => BackSize.weaken
      ⟨fun i => back_meas (F := fun y => Polynomial.r S y i) (back_continuous_r S i) hr.measurable,
        (hp.second q (by rcases hq with rfl | rfl <;> simp)).1⟩
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b₃ (Real.rpow_nonneg hp₀.le _))
        (zero_le_one.trans hl)) }
  have l₁ : C₁ ≤ C₁+C₂+C₃+C₄+C₅ := by linarith
  have l₂ : C₂ ≤ C₁+C₂+C₃+C₄+C₅ := by linarith
  have l₃ : C₃ ≤ C₁+C₂+C₃+C₄+C₅ := by linarith
  have l₄ : C₄ ≤ C₁+C₂+C₃+C₄+C₅ := by linarith
  have l₅ : C₅ ≤ C₁+C₂+C₃+C₄+C₅ := by linarith
  have hl₀ : 0 ≤ ell t := zero_le_one.trans hl
  have hp' (r : ℝ) : 0 ≤ t^r := Real.rpow_nonneg hp₀.le r
  refine ⟨h.pr.weaken (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l₁ (hp' _)) hl₀),
    h.bad.weaken (mul_le_mul_of_nonneg_right l₂ (hp' _)),fun y hy => ?_⟩
  have hs : 0 ≤ t^(3/4:ℝ)+y := add_nonneg (hp' _) hy.nonneg
  exact ⟨(h.pe hy).weaken (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l₃ (hp' _)) hy.nonneg),
    (h.det hy).weaken (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right l₄ (hp' _)) hl₀) hs),
    (h.poly hy).weaken (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l₅ (hp' _)) hs)⟩

end Ordered.Profile.Built
end
