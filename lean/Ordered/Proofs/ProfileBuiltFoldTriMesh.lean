-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldLaw
public import Ordered.Proofs.ProfileBuiltScalarFoldFourLimit

/-! The triangle row at one point. In a small ball the lattice triangle is subtracted. The remaining summand lies below products of two inverse distances of order 5/2, except where both free vertices are far, and there it is below the square of the middle edge. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v)

/-- One plus the inverse distance, and its power 5/2. -/
def tri_near (x y : Coordinates) : ℝ := 1 + ‖P.place a y - P.place a x‖⁻¹
def tri_weight (x y : Coordinates) : ℝ := P.tri_near a x y^2*√(P.tri_near a x y)

theorem tri_near_one (x y : Coordinates) : 1 ≤ P.tri_near a x y := by unfold tri_near; linarith [inv_nonneg.mpr (norm_nonneg (P.place a y - P.place a x))]
theorem tri_near_symm (x y : Coordinates) : P.tri_near a x y = P.tri_near a y x := by unfold tri_near; rw [norm_sub_rev]
theorem tri_weight_symm (x y : Coordinates) : P.tri_weight a x y = P.tri_weight a y x := by unfold tri_weight; rw [tri_near_symm]
theorem tri_weight_nn (x y : Coordinates) : 0 ≤ P.tri_weight a x y := by unfold tri_weight; positivity

theorem tri_inv_le (s : Bool) (x y : Coordinates) : 1 + P.sf_inv s a x y ≤ P.tri_near a x y := by
  unfold sf_inv tri_near
  split_ifs
  · exact le_rfl
  · linarith [inv_nonneg.mpr (norm_nonneg (P.place a y - P.place a x))]

theorem tri_near_measurable : Measurable fun p : Coordinates × Coordinates => P.tri_near a p.1 p.2 := by
  have h1 := P.place_measurable a
  exact (((h1.comp measurable_snd).sub (h1.comp measurable_fst)).norm.inv).const_add 1

theorem tri_weight_measurable : Measurable fun p : Coordinates × Coordinates => P.tri_weight a p.1 p.2 :=
  ((P.tri_near_measurable a).pow_const 2).mul (P.tri_near_measurable a).sqrt

def tri_power (s : Bool) (x y : Coordinates) : ℝ := P.sf_inv s a x y^2*√(P.sf_inv s a x y)

theorem tri_power_nn (s x y) : 0 ≤ P.tri_power a s x y := by
  have := P.sf_inv_nn (a := a) s x y
  unfold tri_power; positivity

theorem tri_real {t : ℝ} (ht : 0 ≤ t) : (1+t)^2*√(1+t) ≤ 8*(1+t^2*√t) := by
  rcases le_total t 1 with h | h
  · have h3 : √(1+t) ≤ 2 := by rw [sqrt_le_iff]; constructor <;> linarith
    have h4 : (1+t)^2 ≤ 4 := by nlinarith
    have h5 : 0 ≤ t^2*√t := by positivity
    have h6 := mul_le_mul h4 h3 (sqrt_nonneg _) (by norm_num)
    linarith
  · have h3 : √(1+t) ≤ 2*√t := by
      rw [sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,sq_sqrt ht]; linarith
    have h4 : (1+t)^2 ≤ 4*t^2 := by nlinarith
    have h6 := mul_le_mul h4 h3 (sqrt_nonneg _) (by positivity)
    linarith

theorem tri_weight_le (x y : Coordinates) :
    P.tri_weight a x y ≤ 8*(1 + (P.tri_power a false x y + P.tri_power a true x y)) := by
  have ht : 0 ≤ ‖P.place a y - P.place a x‖⁻¹ := by positivity
  have he : (‖P.place a y - P.place a x‖⁻¹)^2*√(‖P.place a y - P.place a x‖⁻¹) ≤
      P.tri_power a false x y + P.tri_power a true x y := by
    have h0 := P.tri_power_nn a false x y
    have h1 := P.tri_power_nn a true x y
    rcases hs : P.arc y with _ | _
    · have e : P.tri_power a false x y = (‖P.place a y - P.place a x‖⁻¹)^2*√(‖P.place a y - P.place a x‖⁻¹) := by
        rw [tri_power,sf_inv,ite_eq_left hs]
      linarith
    · have e : P.tri_power a true x y = (‖P.place a y - P.place a x‖⁻¹)^2*√(‖P.place a y - P.place a x‖⁻¹) := by
        rw [tri_power,sf_inv,ite_eq_left hs]
      linarith
  have := tri_real ht
  unfold tri_weight tri_near
  linarith

theorem tri_power_int (F : Factor P) (s : Bool) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Coordinates,
    Integrable (P.tri_power a s x) (P.coordMeasure F) ∧ ∫ y, P.tri_power a s x y ∂P.coordMeasure F ≤ B := by
  obtain ⟨B,hB,h⟩ := P.sf_inv_uniform a s F
  refine ⟨B.toReal,ENNReal.toReal_nonneg,fun x => ?_⟩
  have hi : Integrable (P.tri_power a s x) (P.coordMeasure F) := (P.sf_major_integrable s a F x).1
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (P.tri_power_nn a s x)) hi.1]
  exact ENNReal.toReal_mono hB (h x)

theorem tri_abstract {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {W p q : X → ℝ} {B₀ B₁ : ℝ}
    (hm : Measurable W) (h0 : ∀ x, 0 ≤ W x) (hle : ∀ x, W x ≤ 8*(1+(p x+q x))) (hp : Integrable p ν)
    (hq : Integrable q ν) (h1 : ∫ x, p x ∂ν ≤ B₀) (h2 : ∫ x, q x ∂ν ≤ B₁) :
    Integrable W ν ∧ ∫ x, W x ∂ν ≤ 8*(ν.real univ + (B₀+B₁)) := by
  have hS : Integrable (fun x => p x + q x) ν := hp.add hq
  have hM : Integrable (fun x => 8*(1+(p x+q x))) ν := ((integrable_const (1:ℝ)).add hS).const_mul 8
  refine ⟨hM.mono' hm.aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact hle y),?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ h0) hM (ae_of_all _ hle)).trans ?_
  rw [integral_const_mul,integral_add (integrable_const (1:ℝ)) hS,integral_add hp hq,integral_const,smul_eq_mul,mul_one]
  linarith

/-- The weights have integrals bounded uniformly in the base point. -/
theorem tri_uniform (F : Factor P) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Coordinates,
    Integrable (P.tri_weight a x) (P.coordMeasure F) ∧ ∫ y, P.tri_weight a x y ∂P.coordMeasure F ≤ B := by
  obtain ⟨B₀,hB₀,h₀⟩ := P.tri_power_int a F false
  obtain ⟨B₁,hB₁,h₁⟩ := P.tri_power_int a F true
  have hm (x) : Measurable fun y => P.tri_weight a x y := by
    have h := P.place_measurable a
    unfold tri_weight tri_near
    fun_prop
  exact ⟨8*((P.coordMeasure F).real univ + (B₀ + B₁)),
    mul_nonneg (by norm_num) (add_nonneg measureReal_nonneg (add_nonneg hB₀ hB₁)),fun x =>
    tri_abstract (hm x) (P.tri_weight_nn a x) (P.tri_weight_le a x) (h₀ x).1 (h₁ x).1 (h₀ x).2 (h₁ x).2⟩

/-- The majorant of the triangle at the base point x. -/
def tri_major (x : Coordinates) (p : Coordinates × Coordinates) : ℝ :=
  P.tri_weight a x p.1*P.tri_weight a p.1 p.2 + P.tri_weight a x p.1*P.tri_weight a x p.2 +
    P.tri_weight a p.1 p.2*P.tri_weight a x p.2

theorem tri_major_nn (x p) : 0 ≤ P.tri_major a x p := by
  have h := P.tri_weight_nn a
  have := h x p.1; have := h p.1 p.2; have := h x p.2
  unfold tri_major; positivity

theorem tri_major_uniform (F : Factor P) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Coordinates,
    Integrable (P.tri_major a x) ((P.coordMeasure F).prod (P.coordMeasure F)) ∧
      ∫ p, P.tri_major a x p ∂(P.coordMeasure F).prod (P.coordMeasure F) ≤ B := by
  obtain ⟨B,hB,h⟩ := P.tri_uniform a F
  let ν := P.coordMeasure F
  have hW := P.tri_weight_measurable a
  have h0 := P.tri_weight_nn a
  have chain (x) : Integrable (fun p : Coordinates × Coordinates => P.tri_weight a x p.1*P.tri_weight a p.1 p.2) (ν.prod ν) ∧
      ∫ p, P.tri_weight a x p.1*P.tri_weight a p.1 p.2 ∂ν.prod ν ≤ B*B := by
    have hm : AEStronglyMeasurable (fun p : Coordinates × Coordinates => P.tri_weight a x p.1*P.tri_weight a p.1 p.2) (ν.prod ν) :=
      ((hW.comp (measurable_const.prodMk measurable_fst)).mul hW).aestronglyMeasurable
    have hv (y) : ∫ z, P.tri_weight a x y*P.tri_weight a y z ∂ν = P.tri_weight a x y*∫ z, P.tri_weight a y z ∂ν :=
      integral_const_mul _ _
    have hle (y) : P.tri_weight a x y*∫ z, P.tri_weight a y z ∂ν ≤ B*P.tri_weight a x y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h y).2 (h0 x y)
    have hnn (y) : 0 ≤ P.tri_weight a x y*∫ z, P.tri_weight a y z ∂ν :=
      mul_nonneg (h0 x y) (integral_nonneg (h0 y))
    have hi : Integrable (fun p : Coordinates × Coordinates => P.tri_weight a x p.1*P.tri_weight a p.1 p.2) (ν.prod ν) := by
      rw [integrable_prod_iff hm]
      refine ⟨ae_of_all _ fun y => show Integrable (fun z => P.tri_weight a x y*P.tri_weight a y z) ν from
        (h y).1.const_mul _,?_⟩
      have he : (fun y => ∫ z, ‖P.tri_weight a x y*P.tri_weight a y z‖ ∂ν) =
          fun y => P.tri_weight a x y*∫ z, P.tri_weight a y z ∂ν := by
        funext y
        rw [← hv]
        exact integral_congr_ae (ae_of_all _ fun z => Real.norm_of_nonneg (mul_nonneg (h0 x y) (h0 y z)))
      rw [he]
      refine ((h x).1.const_mul B).mono' ?_ (ae_of_all _ fun y => ?_)
      · have := hm.integral_prod_right'
        exact this.congr (ae_of_all _ hv)
      · rw [Real.norm_of_nonneg (hnn y)]; exact hle y
    refine ⟨hi,?_⟩
    rw [integral_prod _ hi]
    simp only [hv]
    refine (integral_mono_of_nonneg (ae_of_all _ hnn) ((h x).1.const_mul B) (ae_of_all _ hle)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h x).2 hB
  refine ⟨B*B+B*B+B*B,by positivity,fun x => ?_⟩
  obtain ⟨i1,b1⟩ := chain x
  have i2 : Integrable (fun p : Coordinates × Coordinates => P.tri_weight a x p.1*P.tri_weight a x p.2) (ν.prod ν) :=
    (h x).1.mul_prod (h x).1
  have b2 : ∫ p, P.tri_weight a x p.1*P.tri_weight a x p.2 ∂ν.prod ν ≤ B*B := by
    rw [integral_prod_mul (P.tri_weight a x) (P.tri_weight a x)]
    exact mul_le_mul (h x).2 (h x).2 (integral_nonneg (h0 x)) hB
  have hsw : (fun p : Coordinates × Coordinates => P.tri_weight a p.1 p.2*P.tri_weight a x p.2) =
      fun p => (fun p : Coordinates × Coordinates => P.tri_weight a x p.1*P.tri_weight a p.1 p.2) p.swap := by
    funext p
    simp only [Prod.fst_swap,Prod.snd_swap]
    rw [P.tri_weight_symm a p.2 p.1]; ring
  have i3 : Integrable (fun p : Coordinates × Coordinates => P.tri_weight a p.1 p.2*P.tri_weight a x p.2) (ν.prod ν) := by
    rw [hsw]; exact i1.swap
  have b3 : ∫ p, P.tri_weight a p.1 p.2*P.tri_weight a x p.2 ∂ν.prod ν ≤ B*B := by
    rw [hsw,integral_prod_swap (fun p : Coordinates × Coordinates => P.tri_weight a x p.1*P.tri_weight a p.1 p.2)]
    exact b1
  refine ⟨(i1.add i2).add i3,?_⟩
  have e1 := integral_add (i1.add i2) i3
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e1 e2
  change ∫ p, (P.tri_weight a x p.1*P.tri_weight a p.1 p.2 + P.tri_weight a x p.1*P.tri_weight a x p.2 +
    P.tri_weight a p.1 p.2*P.tri_weight a x p.2) ∂ν.prod ν ≤ _
  rw [e1,e2]
  linarith

/-- Weighted geometric mean of the three products. -/
theorem tri_mean {A B C : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) : A*B^2*C^2 ≤
    (A^2*√A)*(B^2*√B) + (A^2*√A)*(C^2*√C) + (B^2*√B)*(C^2*√C) := by
  let S := (A^2*√A)*(B^2*√B) + (A^2*√A)*(C^2*√C) + (B^2*√B)*(C^2*√C)
  have h0 : 0 ≤ (A^2*√A)*(B^2*√B) := by positivity
  have h1 : 0 ≤ (A^2*√A)*(C^2*√C) := by positivity
  have h2 : 0 ≤ (B^2*√B)*(C^2*√C) := by positivity
  have hS : 0 ≤ S := by positivity
  have e0 : (A^2*√A)*(B^2*√B) ≤ S := by simp only [S]; linarith
  have e1 : (A^2*√A)*(C^2*√C) ≤ S := by simp only [S]; linarith
  have e2 : (B^2*√B)*(C^2*√C) ≤ S := by simp only [S]; linarith
  have sA := sq_sqrt (by linarith : 0 ≤ A)
  have sB := sq_sqrt (by linarith : 0 ≤ B)
  have sC := sq_sqrt (by linarith : 0 ≤ C)
  have key : (A*B^2*C^2)^5 = ((A^2*√A)*(B^2*√B))*((A^2*√A)*(C^2*√C))*((B^2*√B)*(C^2*√C))^3 := by
    have e : ((A^2*√A)*(B^2*√B))*((A^2*√A)*(C^2*√C))*((B^2*√B)*(C^2*√C))^3 =
        A^4*(√A)^2*(B^8*((√B)^2)^2)*(C^8*((√C)^2)^2) := by ring
    rw [e,sA,sB,sC]; ring
  refine (pow_le_pow_iff_left₀ (by positivity) hS (by norm_num : (5:ℕ) ≠ 0)).mp ?_
  rw [key]
  calc
    _ ≤ S*S*S^3 := by gcongr
    _ = S^5 := by ring

/-- Change of the three squares, one at a time. -/
theorem tri_change {K c₁ c₂ c₃ e₁ e₂ e₃ q₁ q₂ q₃ : ℝ} (hK : 0 ≤ K) (h₁ : 1 ≤ q₁) (h₂ : 1 ≤ q₂) (h₃ : 1 ≤ q₃)
    (c1 : 0 ≤ c₁ ∧ c₁ ≤ K*q₁) (c2 : 0 ≤ c₂ ∧ c₂ ≤ K*q₂) (c3 : 0 ≤ c₃ ∧ c₃ ≤ K*q₃)
    (e1 : 0 ≤ e₁ ∧ e₁ ≤ K*q₁) (e2 : 0 ≤ e₂ ∧ e₂ ≤ K*q₂) (e3 : 0 ≤ e₃ ∧ e₃ ≤ K*q₃)
    (d1 : |c₁-e₁| ≤ K) (d2 : |c₂-e₂| ≤ K) (d3 : |c₃-e₃| ≤ K) :
    |c₁^2*c₂^2*c₃^2 - e₁^2*e₂^2*e₃^2| ≤ 2*K^6*(q₁*q₂^2*q₃^2 + q₂*q₁^2*q₃^2 + q₃*q₁^2*q₂^2) := by
  have sq {c e q : ℝ} (hc : 0 ≤ c ∧ c ≤ K*q) (he : 0 ≤ e ∧ e ≤ K*q) (hd : |c-e| ≤ K) : |c^2-e^2| ≤ 2*K^2*q := by
    rw [show c^2-e^2 = (c-e)*(c+e) by ring,abs_mul,abs_of_nonneg (add_nonneg hc.1 he.1)]
    calc
      _ ≤ K*(K*q+K*q) := mul_le_mul hd (add_le_add hc.2 he.2) (add_nonneg hc.1 he.1) hK
      _ = _ := by ring
  have pw {c q : ℝ} (hc : 0 ≤ c ∧ c ≤ K*q) : c^2 ≤ K^2*q^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hc.1 hc.2 2
  have t {x y z a b c : ℝ} (hx : |x| ≤ a) (hy : 0 ≤ y ∧ y ≤ b) (hz : 0 ≤ z ∧ z ≤ c) : |x*y*z| ≤ a*b*c := by
    rw [abs_mul,abs_mul,abs_of_nonneg hy.1,abs_of_nonneg hz.1]
    have ha := (abs_nonneg _).trans hx
    exact mul_le_mul (mul_le_mul hx hy.2 hy.1 ha) hz.2 hz.1 (mul_nonneg ha (hy.1.trans hy.2))
  have e : c₁^2*c₂^2*c₃^2 - e₁^2*e₂^2*e₃^2 = (c₁^2-e₁^2)*c₂^2*c₃^2 + (c₂^2-e₂^2)*e₁^2*c₃^2 + (c₃^2-e₃^2)*e₁^2*e₂^2 := by ring
  have t1 := t (sq c1 e1 d1) ⟨sq_nonneg c₂,pw c2⟩ ⟨sq_nonneg c₃,pw c3⟩
  have t2 := t (sq c2 e2 d2) ⟨sq_nonneg e₁,pw e1⟩ ⟨sq_nonneg c₃,pw c3⟩
  have t3 := t (sq c3 e3 d3) ⟨sq_nonneg e₁,pw e1⟩ ⟨sq_nonneg e₂,pw e2⟩
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t1 t2) t3).trans_eq ?_)
  ring

section one
variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) (s : Bool) {a}
  {n : ℕ} {C : ℝ} (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C)

/-- The two free vertices lie in the comparison ball. -/
def tri_inside (r : ℝ) (i : Y.I) (j : Y.I) : Prop :=
  CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) i r j

/-- The summand of the triangle row after subtraction in the ball. -/
def tri_cell (r : ℝ) (i j l : Y.I) : ℝ := Y.valid.C i j^2*Y.valid.C j l^2*Y.valid.C l i^2 -
  if P.tri_inside hℓ hT s Y r i j ∧ P.tri_inside hℓ hT s Y r i l then
    CubicWindow.E (mesh n) (Y.site j - Y.site i)^2*CubicWindow.E (mesh n) (Y.site l - Y.site j)^2*
      CubicWindow.E (mesh n) (Y.site l - Y.site i)^2 else 0

/-- The part with both free vertices outside the ball. -/
def tri_outside (r : ℝ) (i j l : Y.I) : ℝ :=
  if ¬P.tri_inside hℓ hT s Y r i j ∧ ¬P.tri_inside hℓ hT s Y r i l then
    Y.valid.C i j^2*Y.valid.C l i^2 else 0

/-- One constant for all bounds of the kernels. -/
def triConst (A₀ : ℝ) : ℝ := 174960 + CubicWindow.Flat.compareConst A₀ (1/50) + CubicWindow.Flat.compareConst A₀ (1/160)

variable {A₀ : ℝ} (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀)
include hY

theorem triConst_parts : 0 ≤ triConst A₀ ∧ 174960 + CubicWindow.Flat.compareConst A₀ (1/50) ≤ triConst A₀ ∧
    CubicWindow.Flat.compareConst A₀ (1/50) ≤ triConst A₀ ∧ CubicWindow.Flat.compareConst A₀ (1/160) ≤ triConst A₀ := by
  have h1 := CubicWindow.Flat.compare_nn hY (by norm_num : (0:ℝ) < 1/50)
  have h2 := CubicWindow.Flat.compare_nn hY (by norm_num : (0:ℝ) < 1/160)
  unfold triConst
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem tri_far (hℓ' : 20*ℓ ≤ 1/5) (hm : 4*mesh n ≤ 1/1000) {x u : Coordinates}
    (hx : Y.InnerOf (1/4) s (Y.vertex x)) (hu : ¬P.tri_inside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex u)) :
    Y.valid.C (Y.vertex x) (Y.vertex u) ≤ triConst A₀ :=
  (P.sf_outside hℓ hT s Y hY (ρ := 1/4) (r := 1/160) hℓ' (by norm_num) (by norm_num) (by linarith) (by linarith) hx
    fun h => hu ((P.sf_near_iff hℓ hT s Y (by norm_num) x u).mpr h)).trans (triConst_parts P hℓ hT Y hY).2.2.2

theorem tri_outside_bound (hℓ' : 20*ℓ ≤ 1/5) (hm : 4*mesh n ≤ 1/1000) {x : Coordinates}
    (hx : Y.InnerOf (1/4) s (Y.vertex x)) (y z : Coordinates) :
    |P.tri_outside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex y) (Y.vertex z)| ≤ triConst A₀^4 := by
  have nn (i j) : 0 ≤ Y.valid.C i j := CubicWindow.Flat.green_nn hY Y.valid i j
  have hK := (triConst_parts P hℓ hT Y hY).1
  unfold tri_outside
  split_ifs with h
  · have h1 := pow_le_pow_left₀ (nn _ _) (P.tri_far hℓ hT s Y hY hℓ' hm hx h.1) 2
    have h2 := pow_le_pow_left₀ (nn _ _) (P.tri_far hℓ hT s Y hY hℓ' hm hx h.2) 2
    rw [Y.valid.C_symm (Y.vertex x) (Y.vertex z),abs_of_nonneg (by positivity)]
    calc
      _ ≤ triConst A₀^2*triConst A₀^2 := by gcongr
      _ = _ := by ring
  · rw [abs_zero]; positivity

/-- Bound of the summand at distinct places. -/
theorem tri_cell_bound (hℓ' : 20*ℓ ≤ 1/5) (hm : 4*mesh n ≤ 1/1000) {x y z : Coordinates}
    (hx : Y.InnerOf (1/4) s (Y.vertex x)) (hy : P.place a y ≠ P.place a x) (hz : P.place a z ≠ P.place a x)
    (hyz : P.place a z ≠ P.place a y) :
    |P.tri_cell hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex y) (Y.vertex z) -
      P.tri_outside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex y) (Y.vertex z)*
        Y.valid.C (Y.vertex y) (Y.vertex z)^2| ≤ 6*triConst A₀^6*P.tri_major a x (y,z) := by
  let K := triConst A₀
  have hr : (0:ℝ) < 1/50 := by norm_num
  let M := CubicWindow.Flat.compareConst A₀ (1/50)
  obtain ⟨hK,hK1,hMK,-⟩ := triConst_parts P hℓ hT Y hY
  have hh := mesh_pos n
  have nn (i j) : 0 ≤ Y.valid.C i j := CubicWindow.Flat.green_nn hY Y.valid i j
  let q₁ := P.tri_near a x y
  let q₂ := P.tri_near a y z
  let q₃ := P.tri_near a x z
  have o₁ : 1 ≤ q₁ := P.tri_near_one a x y
  have o₂ : 1 ≤ q₂ := P.tri_near_one a y z
  have o₃ : 1 ≤ q₃ := P.tri_near_one a x z
  have m₁ : q₁*q₂^2*q₃^2 ≤ P.tri_major a x (y,z) := by
    have := tri_mean o₁ o₂ o₃
    unfold tri_major tri_weight; exact this
  have m₂ : q₂*q₁^2*q₃^2 ≤ P.tri_major a x (y,z) := by
    have := tri_mean o₂ o₁ o₃
    unfold tri_major tri_weight
    refine this.trans (le_of_eq ?_); simp only [q₁,q₂,q₃]; ring
  have m₃ : q₃*q₁^2*q₂^2 ≤ P.tri_major a x (y,z) := by
    have := tri_mean o₃ o₁ o₂
    unfold tri_major tri_weight
    refine this.trans (le_of_eq ?_); simp only [q₁,q₂,q₃]; ring
  have mo := P.tri_major_nn a x (y,z)
  have hK6 : 0 ≤ K^6 := by positivity
  have hKm : 0 ≤ K^6*P.tri_major a x (y,z) := mul_nonneg hK6 mo
  have green {ρ : ℝ} (hρ : 1/5 + 2*(1/50) ≤ ρ) {u w : Coordinates} (hu : Y.InnerOf ρ s (Y.vertex u))
      (h : P.place a w ≠ P.place a u) : Y.valid.C (Y.vertex u) (Y.vertex w) ≤ K*P.tri_near a u w :=
    (P.sf_green hℓ hT s Y hY hℓ' hr hρ (by linarith) (by linarith) hu fun _ => h).trans
      (mul_le_mul hK1 (P.tri_inv_le a s u w) (by have := P.sf_inv_nn (a := a) s u w; positivity) hK)
  have c₁ : Y.valid.C (Y.vertex x) (Y.vertex y) ≤ K*q₁ := green (by norm_num) hx hy
  have c₃ : Y.valid.C (Y.vertex z) (Y.vertex x) ≤ K*q₃ := by
    rw [Y.valid.C_symm]; exact green (by norm_num) hx hz
  have move {u : Coordinates} (hu : P.tri_inside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex u)) :
      Y.InnerOf (39/160) s (Y.vertex u) :=
    ⟨hu.1,P.sf_room hℓ hT s Y (ρ := 1/4) (ρ₁ := 39/160) (by norm_num) (by norm_num) hx _ hu.2⟩
  have dist {u : Coordinates} (hu : P.tri_inside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex u)) :=
    (P.sf_near_iff hℓ hT s Y (by norm_num) x u).mp hu
  have one' {A B : ℝ} (hA : 0 ≤ A ∧ A ≤ K^2) (hB : 0 ≤ B ∧ B ≤ K^4*(q₁^2*q₂^2)) :
      A*B ≤ K^6*P.tri_major a x (y,z) := by
    have h1 : q₁^2*q₂^2 ≤ P.tri_major a x (y,z) := by
      refine le_trans ?_ m₃
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) o₃
    calc
      _ ≤ K^2*(K^4*(q₁^2*q₂^2)) := mul_le_mul hA.2 hB.2 hB.1 (by positivity)
      _ = K^6*(q₁^2*q₂^2) := by ring
      _ ≤ _ := by gcongr
  have one'' {A B : ℝ} (hA : 0 ≤ A ∧ A ≤ K^2) (hB : 0 ≤ B ∧ B ≤ K^4*(q₂^2*q₃^2)) :
      A*B ≤ K^6*P.tri_major a x (y,z) := by
    have h1 : q₂^2*q₃^2 ≤ P.tri_major a x (y,z) := by
      refine le_trans ?_ m₁
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) o₁
    calc
      _ ≤ K^2*(K^4*(q₂^2*q₃^2)) := mul_le_mul hA.2 hB.2 hB.1 (by positivity)
      _ = K^6*(q₂^2*q₃^2) := by ring
      _ ≤ _ := by gcongr
  have sq {c q : ℝ} (h0 : 0 ≤ c) (h : c ≤ K*q) : c^2 ≤ K^2*q^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h0 h 2
  have n1 := nn (Y.vertex x) (Y.vertex y)
  have n2 := nn (Y.vertex y) (Y.vertex z)
  have n3 := nn (Y.vertex z) (Y.vertex x)
  by_cases hy' : P.tri_inside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex y) <;>
    by_cases hz' : P.tri_inside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex z)
  · have c₂ : Y.valid.C (Y.vertex y) (Y.vertex z) ≤ K*q₂ := green (by norm_num) (move hy') hyz
    obtain ⟨ay,dy⟩ := dist hy'
    obtain ⟨az,dz⟩ := dist hz'
    have dyz : ‖CubicWindow.pt (mesh n) (P.cubic_shift Y y z)‖ < 1/50 := by
      have he : CubicWindow.pt (mesh n) (P.cubic_shift Y y z) =
          CubicWindow.pt (mesh n) (P.cubic_shift Y x z) - CubicWindow.pt (mesh n) (P.cubic_shift Y x y) := by
        ext k
        change mesh n*((Y.site (Y.vertex z) k - Y.site (Y.vertex y) k : ℤ):ℝ) =
          mesh n*((Y.site (Y.vertex z) k - Y.site (Y.vertex x) k : ℤ):ℝ) -
            mesh n*((Y.site (Y.vertex y) k - Y.site (Y.vertex x) k : ℤ):ℝ)
        push_cast; ring
      rw [he]
      refine (norm_sub_le _ _).trans_lt ?_
      linarith
    have comp {ρ : ℝ} (hρ : 1/5 + 2*(1/50) ≤ ρ) {u w : Coordinates} (hu : Y.InnerOf ρ s (Y.vertex u)) (hw : P.arc w = s)
        (hd : ‖CubicWindow.pt (mesh n) (P.cubic_shift Y u w)‖ < 1/50) :
        |Y.valid.C (Y.vertex u) (Y.vertex w) - CubicWindow.E (mesh n) (P.cubic_shift Y u w)| ≤ K :=
      (P.sf_compare hℓ hT s Y hY hℓ' hr hρ (by linarith) (by linarith) hu hw hd).trans hMK
    have eb {u w : Coordinates} (hw : P.arc w = s) (h : P.place a w ≠ P.place a u) :
        0 ≤ CubicWindow.E (mesh n) (P.cubic_shift Y u w) ∧
          CubicWindow.E (mesh n) (P.cubic_shift Y u w) ≤ K*P.tri_near a u w := by
      refine ⟨CubicWindow.E_nn hh _,(P.sf_E_inv hℓ hT s Y u w hw h).trans ?_⟩
      have h1 := P.tri_inv_le a s u w
      have h2 := P.sf_inv_nn (a := a) s u w
      have h3 : 174960 ≤ K := by
        have := CubicWindow.Flat.compare_nn hY hr
        linarith
      exact mul_le_mul h3 (by linarith) h2 hK
    have d3 := comp (by norm_num) hx az (by linarith)
    rw [← Y.valid.C_symm] at d3
    have key := tri_change hK o₁ o₂ o₃ ⟨n1,c₁⟩ ⟨n2,c₂⟩ ⟨n3,c₃⟩ (eb ay hy) (eb az hyz) (eb az hz)
      (comp (by norm_num) hx ay (by linarith)) (comp (by norm_num) (move hy') az dyz) d3
    have e1 : P.tri_outside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex y) (Y.vertex z) = 0 :=
      ite_eq_right fun h => h.1 hy'
    rw [e1,zero_mul,sub_zero,tri_cell,ite_eq_left ⟨hy',hz'⟩]
    refine key.trans ?_
    have : q₁*q₂^2*q₃^2 + q₂*q₁^2*q₃^2 + q₃*q₁^2*q₂^2 ≤ 3*P.tri_major a x (y,z) := by linarith
    calc
      _ ≤ 2*K^6*(3*P.tri_major a x (y,z)) := by gcongr
      _ = _ := by ring
  · have c₂ : Y.valid.C (Y.vertex y) (Y.vertex z) ≤ K*q₂ := green (by norm_num) (move hy') hyz
    have e1 : P.tri_outside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex y) (Y.vertex z) = 0 :=
      ite_eq_right fun h => h.1 hy'
    have f3 : Y.valid.C (Y.vertex z) (Y.vertex x)^2 ≤ K^2 := by
      rw [Y.valid.C_symm]; exact pow_le_pow_left₀ (nn _ _) (P.tri_far hℓ hT s Y hY hℓ' hm hx hz') 2
    rw [e1,zero_mul,sub_zero,tri_cell,ite_eq_right (fun h => hz' h.2),sub_zero,abs_of_nonneg (by positivity)]
    have := one' ⟨by positivity,f3⟩ ⟨by positivity,(mul_le_mul (sq n1 c₁) (sq n2 c₂) (by positivity) (by positivity)).trans_eq (by ring)⟩
    rw [mul_comm]
    linarith
  · have c₂ : Y.valid.C (Y.vertex y) (Y.vertex z) ≤ K*q₂ := by
      rw [Y.valid.C_symm]
      have := green (by norm_num) (move hz') hyz.symm
      rwa [P.tri_near_symm] at this
    have e1 : P.tri_outside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex y) (Y.vertex z) = 0 :=
      ite_eq_right fun h => h.2 hz'
    have f1 : Y.valid.C (Y.vertex x) (Y.vertex y)^2 ≤ K^2 :=
      pow_le_pow_left₀ (nn _ _) (P.tri_far hℓ hT s Y hY hℓ' hm hx hy') 2
    rw [e1,zero_mul,sub_zero,tri_cell,ite_eq_right (fun h => hy' h.1),sub_zero,abs_of_nonneg (by positivity)]
    have := one'' ⟨by positivity,f1⟩ ⟨by positivity,(mul_le_mul (sq n2 c₂) (sq n3 c₃) (by positivity) (by positivity)).trans_eq (by ring)⟩
    rw [mul_assoc]
    linarith
  · have e1 : P.tri_outside hℓ hT s Y (1/160) (Y.vertex x) (Y.vertex y) (Y.vertex z) =
        Y.valid.C (Y.vertex x) (Y.vertex y)^2*Y.valid.C (Y.vertex z) (Y.vertex x)^2 := ite_eq_left ⟨hy',hz'⟩
    rw [e1,tri_cell,ite_eq_right (fun h => hy' h.1)]
    have e2 : Y.valid.C (Y.vertex x) (Y.vertex y)^2*Y.valid.C (Y.vertex y) (Y.vertex z)^2*Y.valid.C (Y.vertex z) (Y.vertex x)^2 - 0 -
      Y.valid.C (Y.vertex x) (Y.vertex y)^2*Y.valid.C (Y.vertex z) (Y.vertex x)^2*Y.valid.C (Y.vertex y) (Y.vertex z)^2 = 0 := by ring
    rw [e2,abs_zero]
    linarith

end one

end Ordered.Charts.Physical
end
