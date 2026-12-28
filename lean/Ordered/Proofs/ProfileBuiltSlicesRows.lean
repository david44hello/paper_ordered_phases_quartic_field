-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSlicesImages

/-! Weighted sums over triangles with one edge of power one, from the square row and the row of power 8/3. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Profile.Built.SlicesTriangle
open Longitude Thermal Thermal.Varying Charts.Latitude RingModes SlicesImages

theorem balance {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y^2*z^2 ≤ (x^2*y^((8:ℝ)/3)+x^2*z^((8:ℝ)/3)+2*(y^((8:ℝ)/3)*z^((8:ℝ)/3)))/4 := by
  have hp (a : ℝ) (ha : 0 ≤ a) : 0 ≤ a^((8:ℝ)/3) := Real.rpow_nonneg ha _
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/4) (w₂ := 1/4) (w₃ := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
    (mul_nonneg (sq_nonneg x) (hp y hy)) (mul_nonneg (sq_nonneg x) (hp z hz))
    (mul_nonneg (hp y hy) (hp z hz)) (by norm_num)
  have e : (x^2*y^((8:ℝ)/3))^((1:ℝ)/4)*(x^2*z^((8:ℝ)/3))^((1:ℝ)/4)*
      (y^((8:ℝ)/3)*z^((8:ℝ)/3))^((1:ℝ)/2) = x*y^2*z^2 := by
    rw [Real.mul_rpow (sq_nonneg _) (hp y hy),Real.mul_rpow (sq_nonneg _) (hp z hz),
      Real.mul_rpow (hp y hy) (hp z hz),← Real.rpow_mul hy,← Real.rpow_mul hz,← Real.rpow_mul hy,
      ← Real.rpow_mul hz]
    have ex : (x^2)^((1:ℝ)/4)*(x^2)^((1:ℝ)/4) = x := by
      rw [← Real.rpow_add_of_nonneg (sq_nonneg _) (by norm_num) (by norm_num),← Real.rpow_natCast,
        ← Real.rpow_mul hx]
      norm_num
    have ey (a : ℝ) (ha : 0 ≤ a) : a^((8:ℝ)/3*(1/4))*a^((8:ℝ)/3*(1/2)) = a^2 := by
      rw [← Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num),← Real.rpow_natCast]
      norm_num
    calc _ = ((x^2)^((1:ℝ)/4)*(x^2)^((1:ℝ)/4))*(y^((8:ℝ)/3*(1/4))*y^((8:ℝ)/3*(1/2)))*
          (z^((8:ℝ)/3*(1/4))*z^((8:ℝ)/3*(1/2))) := by ring
      _ = _ := by rw [ex,ey y hy,ey z hz]
  rw [e] at h
  linarith

section Rows
variable {I : Type} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {C : I → I → ℝ}
  (h0 : ∀ i j, 0 ≤ C i j) (hs : ∀ i j, C j i = C i j) {S T : ℝ} (hS : ∀ i, ∑ j, w j*C i j^2 ≤ S)
  (hT : ∀ i, ∑ j, w j*C i j^((8:ℝ)/3) ≤ T)
include hw h0 hs hS hT

/-- The three sums with one edge of power one. -/
theorem rows_bound (i : I) : ∑ j, ∑ l, w j*w l*(C i j*C j l^2*C i l^2+C j l*C i j^2*C i l^2+
    C i l*C i j^2*C j l^2) ≤ 3*(S+T)*T := by
  let E (a b : I) := C a b^((8:ℝ)/3)
  have hE a b : 0 ≤ E a b := Real.rpow_nonneg (h0 a b) _
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)).trans (hS i)
  have hT0 : 0 ≤ T := (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hE i j)).trans (hT i)
  -- products along the three trees
  have t1 {f h : I → I → ℝ} {a b : ℝ} (hf : ∀ x y, 0 ≤ f x y) (hb : 0 ≤ b)
      (h1 : ∑ j, w j*f i j ≤ a) (h2 : ∑ l, w l*h i l ≤ b) :
      ∑ j, ∑ l, w j*w l*(f i j*h i l) ≤ a*b := by
    have e : ∑ j, ∑ l, w j*w l*(f i j*h i l) = (∑ j, w j*f i j)*∑ l, w l*h i l := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h3 : 0 ≤ ∑ j, w j*f i j := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hf _ _)
    rw [e]
    exact (mul_le_mul_of_nonneg_left h2 h3).trans (mul_le_mul_of_nonneg_right h1 hb)
  have t2 {f h : I → I → ℝ} {a b : ℝ} (hf : ∀ x y, 0 ≤ f x y) (hb : 0 ≤ b)
      (h1 : ∑ j, w j*f i j ≤ a) (h2 : ∀ j, ∑ l, w l*h j l ≤ b) :
      ∑ j, ∑ l, w j*w l*(f i j*h j l) ≤ a*b := by
    calc _ = ∑ j, w j*f i j*∑ l, w l*h j l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ j, w j*f i j*b := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h2 j) (mul_nonneg (hw j) (hf _ _))
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h1 hb
  have t3 {f h : I → I → ℝ} {a b : ℝ} (hf : ∀ x y, 0 ≤ f x y) (hb : 0 ≤ b)
      (hh : ∀ x y, h y x = h x y)
      (h1 : ∑ j, w j*f i j ≤ a) (h2 : ∀ j, ∑ l, w l*h j l ≤ b) :
      ∑ j, ∑ l, w j*w l*(f i l*h j l) ≤ a*b := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) (t2 (f := f) (h := h) hf hb h1 h2)
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by rw [hh l j]; ring
  let Q (a b : I) := C a b^2
  have hQ a b : 0 ≤ Q a b := sq_nonneg _
  have hEs a b : E b a = E a b := by unfold E; rw [hs]
  have hQs a b : Q b a = Q a b := by unfold Q; rw [hs]
  have b1 := t2 (f := Q) (h := E) hQ hT0 (hS i) hT
  have b2 := t1 (f := Q) (h := E) hQ hT0 (hS i) (hT i)
  have b3 := t3 (f := E) (h := E) hE hT0 hEs (hT i) hT
  have b4 := t2 (f := E) (h := Q) hE hS0 (hT i) hS
  have b5 := t3 (f := E) (h := Q) hE hS0 hQs (hT i) hS
  have b6 := t1 (f := E) (h := E) hE hT0 (hT i) (hT i)
  have b7 := t1 (f := E) (h := Q) hE hS0 (hT i) (hS i)
  have b8 := t3 (f := Q) (h := E) hQ hT0 hEs (hS i) hT
  have b9 := t2 (f := E) (h := E) hE hT0 (hT i) hT
  calc _ ≤ ∑ j, ∑ l, (w j*w l*(Q i j*E j l)+w j*w l*(Q i j*E i l)+2*(w j*w l*(E i l*E j l))+
        (w j*w l*(E i j*Q j l)+w j*w l*(E i l*Q j l)+2*(w j*w l*(E i j*E i l)))+
        (w j*w l*(E i j*Q i l)+w j*w l*(Q i l*E j l)+2*(w j*w l*(E i j*E j l))))/4 := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
        have k1 := balance (h0 i j) (h0 j l) (h0 i l)
        have k2 := balance (h0 j l) (h0 i j) (h0 i l)
        have k3 := balance (h0 i l) (h0 i j) (h0 j l)
        have k4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add k1 k2) k3)
          (mul_nonneg (hw j) (hw l))
        refine k4.trans_eq ?_
        simp only [Q,E]
        ring
    _ ≤ (S*T+S*T+2*(T*T)+(T*S+T*S+2*(T*T))+(T*S+S*T+2*(T*T)))/4 := by
        simp only [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum]
        linarith
    _ ≤ _ := by nlinarith [mul_nonneg hS0 hT0,mul_nonneg hT0 hT0]

end Rows

/-- One changed edge at a time. -/
theorem edges {x y z a b d c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hax : a ≤ x) (hby : b ≤ y)
    (hdz : d ≤ z) (h1 : x-a ≤ c) (h2 : y-b ≤ c) (h3 : z-d ≤ c) :
    x^2*y^2*z^2-a^2*b^2*d^2 ≤ 2*c*(x*y^2*z^2+y*x^2*z^2+z*x^2*y^2) := by
  have hx := ha.trans hax
  have hy := hb.trans hby
  have hz := hd.trans hdz
  have k {u v : ℝ} (hv : 0 ≤ v) (huv : v ≤ u) (h : u-v ≤ c) : u^2-v^2 ≤ 2*c*u := by
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ u+v),
      mul_nonneg ((sub_nonneg.mpr huv).trans h) (sub_nonneg.mpr huv)]
  have e : x^2*y^2*z^2-a^2*b^2*d^2 = (x^2-a^2)*(y^2*z^2)+(y^2-b^2)*(a^2*z^2)+(z^2-d^2)*(a^2*b^2) := by
    ring
  have hc : 0 ≤ c := (sub_nonneg.mpr hax).trans h1
  have m1 := mul_le_mul_of_nonneg_right (k ha hax h1) (show 0 ≤ y^2*z^2 by positivity)
  have m2 : (y^2-b^2)*(a^2*z^2) ≤ 2*c*y*(x^2*z^2) :=
    mul_le_mul (k hb hby h2) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hax 2) (sq_nonneg _))
      (by positivity) (by positivity)
  have m3 : (z^2-d^2)*(a^2*b^2) ≤ 2*c*z*(x^2*y^2) :=
    mul_le_mul (k hd hdz h3) (mul_le_mul (pow_le_pow_left₀ ha hax 2) (pow_le_pow_left₀ hb hby 2)
      (sq_nonneg _) (sq_nonneg _)) (by positivity) (by positivity)
  rw [e]
  linarith

section Winding
variable {N : ℕ} [NeZero N]

/-- Every integer once as a displacement and a winding. -/
def lifts (t : Fin N) : Fin N × ℤ ≃ ℤ :=
  (Equiv.prodShear (Equiv.refl _) fun s => Equiv.addLeft (Winding.offset t s)).trans (Winding.all t)

theorem lifts_apply (t s : Fin N) (m : ℤ) : lifts t (s,m) = Winding.delta t s+m*N := by
  change (Winding.offset t s+m)*N + (s.val:ℤ) - t.val = _
  unfold Winding.delta
  ring

end Winding

end Ordered.Profile.Built.SlicesTriangle
end
