-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarFoldTail

/-! The fourth channel at one point. The regular part of the Green function is Lipschitz at the diagonal, so the corrected fourth row has an integrable majorant and its limit is an absolutely convergent integral. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} {a : Motion.Axes v} {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  (s : Bool)

/-- The corrected fourth row C − E at a vertex. The diagonal correction uses the lattice cube. -/
def Folded.sf_row4 {P : Physical} {a : Motion.Axes v} {F : Factor P} {n : ℕ} {C : ℝ} (Y : P.Folded a F n C)
    (i : Y.I) : ℝ :=
  (∑ j, Y.G.w j*Y.valid.C i j^4) - mesh n^3*∑' z, QuarticField.green n z^4 -
    4*(Y.valid.C i i - QuarticField.green n 0)*(mesh n^3*∑' z, QuarticField.green n z^3)

/-- The integrand of the corrected row inside and outside the comparison ball. -/
def sf_four (r : ℝ) {n : ℕ} {C : ℝ} (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C) (x y : Coordinates) : ℝ :=
  if CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) (Y.vertex x) r (Y.vertex y) then
    Y.valid.C (Y.vertex x) (Y.vertex y)^4 - CubicWindow.E (mesh n) (P.cubic_shift Y x y)^4 -
      4*Y.delta x*CubicWindow.E (mesh n) (P.cubic_shift Y x y)^3
  else Y.valid.C (Y.vertex x) (Y.vertex y)^4

variable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT))

/-- The limiting integrand, with diagonal value D. -/
def sf_fourLimit (a : Motion.Axes v) (r D : ℝ) (x y : Coordinates) : ℝ :=
  if P.arc y = s ∧ ‖P.place a y - P.place a x‖ < r then
    P.resolvent S (x,y)^4 - P.flatPair a x y^4 - 4*D*P.flatPair a x y^3
  else P.resolvent S (x,y)^4

section one
variable {n : ℕ} {C : ℝ} (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C) {r : ℝ}

theorem sf_four_measurable (x : Coordinates) : Measurable (P.sf_four hℓ hT s r Y x) :=
  Y.cells.step fun j => if CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) (Y.vertex x) r j then
    Y.valid.C (Y.vertex x) j^4 - CubicWindow.E (mesh n) (Y.site j - Y.site (Y.vertex x))^4 -
      4*Y.delta x*CubicWindow.E (mesh n) (Y.site j - Y.site (Y.vertex x))^3
    else Y.valid.C (Y.vertex x) j^4

variable {A₀ ρ ρ₁ : ℝ} (hρ₁ : 20*ℓ ≤ ρ₁) (hr : 0 < r) (hroom : ρ₁ + 2*r ≤ ρ)
  (hn : 4*mesh n ≤ ρ₁) (hh : 4*mesh n ≤ r)

include hρ₁ hr hroom hn hh in
theorem sf_four_mesh (h1 : mesh n ≤ 1) {x : Coordinates} (hx : Y.InnerOf ρ s (Y.vertex x)) :
    Y.sf_row4 (Y.vertex x) = (∫ y, P.sf_four hℓ hT s r Y x y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) -
      CubicWindow.sf_tail4 (mesh n) r - 4*Y.delta x*CubicWindow.cubeTail (mesh n) r := by
  have hm := mesh_pos n
  have X := P.sf_flat hℓ hT hρ₁ s Y hn
  have hR := P.sf_room hℓ hT s Y (r := r) (ρ₁ := ρ₁) (by linarith) hr.le hx
  let N := Finset.univ.filter (CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) (Y.vertex x) r)
  let e (j : Y.I) := CubicWindow.E (mesh n) (Y.site j - Y.site (Y.vertex x))
  have h4 := CubicWindow.sf_split4 hm h1 hr (by linarith)
  have h3 := CubicWindow.cube_split hm h1 hr (by linarith)
  rw [X.ball_sum hR fun z => mesh n^3*CubicWindow.E (mesh n) z^4] at h4
  rw [X.ball_sum hR fun z => mesh n^3*CubicWindow.E (mesh n) z^3] at h3
  have hint := Y.cells.sum_eq fun j =>
    if CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) (Y.vertex x) r j then
      Y.valid.C (Y.vertex x) j^4 - e j^4 - 4*Y.delta x*e j^3 else Y.valid.C (Y.vertex x) j^4
  simp only [Y.exact,one_mul] at hint
  have hsum : (∑ j, Y.G.w j*(if CubicWindow.Flat.Near (mesh n) Y.site (fun i => Y.copy i = s) (Y.vertex x) r j then
      Y.valid.C (Y.vertex x) j^4 - e j^4 - 4*Y.delta x*e j^3 else Y.valid.C (Y.vertex x) j^4)) =
      (∑ j, Y.G.w j*Y.valid.C (Y.vertex x) j^4) - (∑ j ∈ N, mesh n^3*e j^4) -
        4*Y.delta x*∑ j ∈ N, mesh n^3*e j^3 := by
    rw [Finset.mul_sum,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [X.weight j hj.1 (hR _ hj.2)]; ring
    · ring
  have hI : (∫ y, P.sf_four hℓ hT s r Y x y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) =
      (∑ j, Y.G.w j*Y.valid.C (Y.vertex x) j^4) - (∑ j ∈ N, mesh n^3*e j^4) -
        4*Y.delta x*∑ j ∈ N, mesh n^3*e j^3 := hint.trans hsum
  rw [hI,Folded.sf_row4,CubicWindow.green_eq,h4,h3]
  rw [P.cubic_delta_eq Y x]
  ring

/-- Constant of the majorant. -/
def sf_fourConst (A₀ r : ℝ) : ℝ :=
  let M := CubicWindow.Flat.compareConst A₀ r
  4*(174960^2*(96*M/r*(174960+46656) + 2*M*(8*174960/r))) + 6*M^2*174960^2 + 4*M^3*174960 + M^4 + 4*M^3*174960

variable (hY : Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀)
include hY hρ₁ hr hroom hn hh

theorem sf_four_bound {x y : Coordinates} (hx : Y.InnerOf ρ s (Y.vertex x))
    (hne : P.arc y = s → P.place a y ≠ P.place a x) :
    ‖P.sf_four hℓ hT s r Y x y‖ ≤ sf_fourConst A₀ r*(1 + P.sf_inv s a x y^2) := by
  have hm := mesh_pos n
  let M := CubicWindow.Flat.compareConst A₀ r
  have hM : 0 ≤ M := CubicWindow.Flat.compare_nn hY hr
  have hC := CubicWindow.Flat.green_nn hY Y.valid (Y.vertex x) (Y.vertex y)
  let q := P.sf_inv s a x y
  have hq : 0 ≤ q := P.sf_inv_nn s x y
  have hK0 : 0 ≤ 4*(174960^2*(96*M/r*(174960+46656) + 2*M*(8*174960/r))) + 6*M^2*174960^2 +
      4*M^3*174960 + 4*M^3*174960 := by positivity
  have hKe : sf_fourConst A₀ r = 4*(174960^2*(96*M/r*(174960+46656) + 2*M*(8*174960/r))) + 6*M^2*174960^2 +
      4*M^3*174960 + M^4 + 4*M^3*174960 := rfl
  rw [Real.norm_eq_abs]
  unfold sf_four
  split
  · rename_i hnear
    obtain ⟨hy,hd⟩ := (P.sf_near_iff hℓ hT s Y hr.le x y).mp hnear
    let c := Y.valid.C (Y.vertex x) (Y.vertex y)
    let e := CubicWindow.E (mesh n) (P.cubic_shift Y x y)
    let t := ‖P.place a y - P.place a x‖
    have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr (hne hy))
    have he0 : 0 ≤ e := CubicWindow.E_nn hm _
    have heq : e ≤ 174960*q := P.sf_E_inv hℓ hT s Y x y hy (hne hy)
    have het : e*t ≤ 174960 := P.cubic_shift_bound Y x y
    have heh : e*(4*mesh n) ≤ 46656 := by
      have h1 := CubicWindow.E_mesh hm (P.cubic_shift Y x y)
      rw [le_div_iff₀ hm] at h1
      change e*mesh n ≤ 11664 at h1
      linarith
    have hcM : |c - e| ≤ M := P.sf_compare hℓ hT s Y hY hρ₁ hr hroom hn hh hx hy hd
    have hdM : |Y.delta x| ≤ M := P.sf_delta hℓ hT s Y hY hρ₁ hr hroom hn hh hx
    have hreg : e*|c - e - Y.delta x| ≤ 96*M/r*(174960+46656) + 2*M*(8*174960/r) := by
      by_cases hs : ‖CubicWindow.pt (mesh n) (P.cubic_shift Y x y)‖ < r/4
      · have h1 := P.sf_regular hℓ hT s Y hY hρ₁ hr hroom hn hh hx hy hs
        have h2 := mul_le_mul_of_nonneg_left h1 he0
        have h3 : 0 ≤ 96*M/r := by positivity
        have h5 : e*(96*M/r*(t + 4*mesh n)) ≤ 96*M/r*(174960+46656) := by
          calc _ = 96*M/r*(e*t + e*(4*mesh n)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add het heh) h3
        have h6 : 0 ≤ 2*M*(8*174960/r) := by positivity
        change e*|c - e - Y.delta x| ≤ e*(96*M/r*(t + 4*mesh n)) at h2
        linarith
      · have h1 : |c - e - Y.delta x| ≤ 2*M := (abs_sub _ _).trans (by linarith)
        have h2 : r/4 ≤ t + 4*mesh n := by
          have := norm_sub_norm_le (CubicWindow.pt (mesh n) (P.cubic_shift Y x y)) (P.place a y - P.place a x)
          linarith [P.cubic_shift_near Y x y,not_lt.mp hs]
        have h3 : e*(r/4) ≤ 174960+46656 := by
          have := mul_le_mul_of_nonneg_left h2 he0
          linarith
        have h4 : e ≤ 8*174960/r := by
          rw [le_div_iff₀ hr]; linarith
        have h5 : 0 ≤ 96*M/r*(174960+46656) := by positivity
        have h6 := mul_le_mul h4 h1 (abs_nonneg _) (by positivity)
        linarith
    let W := 96*M/r*(174960+46656) + 2*M*(8*174960/r)
    have hW : 0 ≤ W := by positivity
    have hid : c^4 - e^4 - 4*Y.delta x*e^3 = 4*e^3*(c - e - Y.delta x) + 6*e^2*(c-e)^2 +
        4*e*(c-e)^3 + (c-e)^4 := by ring
    have t1 : |4*e^3*(c - e - Y.delta x)| ≤ 4*(174960^2*W)*q^2 := by
      rw [show 4*e^3*(c - e - Y.delta x) = 4*(e^2*(e*(c - e - Y.delta x))) by ring,abs_mul,abs_mul,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_nonneg he0,abs_of_nonneg (sq_nonneg e)]
      have h1 : e^2 ≤ (174960*q)^2 := pow_le_pow_left₀ he0 heq 2
      have h2 := mul_le_mul h1 hreg (mul_nonneg he0 (abs_nonneg _)) (by positivity)
      calc _ ≤ 4*((174960*q)^2*W) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = _ := by ring
    have t2 : |6*e^2*(c-e)^2| ≤ 6*M^2*174960^2*q^2 := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : e^2 ≤ (174960*q)^2 := pow_le_pow_left₀ he0 heq 2
      have h2 : (c-e)^2 ≤ M^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcM 2
      have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      nlinarith
    have hq1 : q ≤ 1 + q^2 := by nlinarith [sq_nonneg (q-1)]
    have t3 : |4*e*(c-e)^3| ≤ 4*M^3*174960*(1+q^2) := by
      rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_nonneg he0]
      have h2 : |c-e|^3 ≤ M^3 := pow_le_pow_left₀ (abs_nonneg _) hcM 3
      have h3 := mul_le_mul (heq.trans (mul_le_mul_of_nonneg_left hq1 (by norm_num))) h2
        (by positivity) (by positivity)
      nlinarith
    have t4 : |(c-e)^4| ≤ M^4 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hcM 4
    change |c^4 - e^4 - 4*Y.delta x*e^3| ≤ _
    rw [hid,hKe]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4).trans ?_)
    change _ ≤ (4*(174960^2*W) + 6*M^2*174960^2 + 4*M^3*174960 + M^4 + 4*M^3*174960)*(1+q^2)
    have e1 : 0 ≤ 4*(174960^2*W) + 6*M^2*174960^2 := by positivity
    have e2 : 0 ≤ M^4*q^2 := by positivity
    have e3 : 0 ≤ 4*M^3*174960*(1+q^2) := by positivity
    nlinarith
  · rename_i hnear
    have h1 := P.sf_outside hℓ hT s Y hY hρ₁ hr hroom hn hh hx fun h =>
      hnear ((P.sf_near_iff hℓ hT s Y hr.le x y).mpr h)
    have h2 := pow_le_pow_left₀ hC h1 4
    rw [abs_of_nonneg (by positivity),hKe]
    refine h2.trans ?_
    change M^4 ≤ _*(1+q^2)
    have e2 : 0 ≤ M^4*q^2 := by positivity
    have e3 : 0 ≤ q^2 := sq_nonneg q
    nlinarith [mul_nonneg hK0 (by positivity : 0 ≤ 1+q^2)]

end one

end Ordered.Charts.Physical
end
