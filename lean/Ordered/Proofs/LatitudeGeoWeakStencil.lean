-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatStencil
public import Ordered.Proofs.LatitudeGeoWeakPolar

/-! Consistency of the latitude graph on polynomials of a height function, up to the poles. The error is explicit in the two mesh angles. -/
@[expose] public section
noncomputable section
open Polynomial Real Set Filter
open scoped Topology NNReal
namespace Ordered.Charts.Zonal
open Latitude RingHeat

/-- One constant bounds and controls all increments on a fixed square. -/
theorem square_bound {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) : ∃ K : ℝ, 0 ≤ K ∧
    (∀ y ∈ Icc (-10:ℝ) 15 ×ˢ Icc (-10:ℝ) 15, |g y| ≤ K) ∧
    ∀ y ∈ Icc (-10:ℝ) 15 ×ˢ Icc (-10:ℝ) 15, ∀ z ∈ Icc (-10:ℝ) 15 ×ˢ Icc (-10:ℝ) 15,
      |g y - g z| ≤ K * dist y z := by
  have hc : IsCompact (Icc (-10:ℝ) 15 ×ˢ Icc (-10:ℝ) 15) := isCompact_Icc.prod isCompact_Icc
  have hv : Convex ℝ (Icc (-10:ℝ) 15 ×ˢ Icc (-10:ℝ) 15) := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨L,hL⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero hv hc
  refine ⟨max |M| L, le_max_of_le_left (abs_nonneg _), fun y hy =>
    (hM y hy).trans ((le_abs_self M).trans (le_max_left _ _)), fun y hy z hz => ?_⟩
  rw [← Real.dist_eq]
  exact (hL.dist_le_mul y hy z hz).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem mid_range {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    π/n/2 ≤ midAngle i ∧ midAngle i ≤ π - π/n/2 := by
  have h0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  have h2 : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hd : 0 < π/n := by positivity
  have e : midAngle i = (i.val + 1/2) * (π/n) := by unfold midAngle angle; push_cast; ring
  have e2 : π = n * (π/n) := by field_simp
  rw [e]
  constructor
  · nlinarith
  · nth_rewrite 2 [e2]
    nlinarith

theorem mid_sin {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : 1/(n:ℝ) ≤ sin (midAngle i) := by
  have h0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h1,h2⟩ := mid_range hn i
  have h3 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp := pi_pos
  have hb : π/n/2 ≤ π/2 := by
    apply div_le_div_of_nonneg_right (div_le_self hp.le (by linarith)) two_pos.le
  have hd : 0 < π/n := by positivity
  have low (x : ℝ) (hx : π/n/2 ≤ x) (hx' : x ≤ π/2) : 1/(n:ℝ) ≤ sin x := by
    refine le_trans ?_ (mul_le_sin (by linarith) hx')
    calc 1/(n:ℝ) = 2/π*(π/n/2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  rcases le_total (midAngle i) (π/2) with h | h
  · exact low _ h1 h
  · rw [← sin_pi_sub]
    exact low _ (by linarith) (by linarith)

/-- The exact stencil on samples. -/
theorem lap_split_eq {R : ℝ} (hR : 0 < R) {n m : ℕ} [NeZero m] (hn : 2 ≤ n) (A B C : ℝ)
    (p : ℝ[X]) (i : Fin n) (j : ZMod m) :
    let g (y : ℝ) := p.eval (arcHeight A B C (midAngle i) y)
    let u (x : ℝ) := p.eval (arcHeight A B C x (j.val * (2*π/m)))
    (sphere R n m).lap (fun x => p.eval (arcHeight A B C (midAngle x.1)
        (x.2.val * (2*π/m)))) (i,j) =
      (shape n * ((2*u (midAngle i) - u (midAngle i + π/n) - u (midAngle i - π/n))/(π/n)^2) -
        cos (midAngle i) / sin (midAngle i) *
          ((u (midAngle i + π/n) - u (midAngle i - π/n))/(2*(π/n)))) / R^2 +
      (2*g (j.val * (2*π/m)) - g ((j+1).val * (2*π/m)) - g ((j-1).val * (2*π/m)))/(2*π/m)^2/
        (R*sin (midAngle i))^2 := by
  intro g u
  rw [RingModes.lap_split hR hn]
  have h := meridian_lap hR hn u i
  exact congrArg₂ (· + ·) h rfl

/-- Consistency of the round graph with an explicit error. -/
theorem sphere_zonal {R : ℝ} (hR : 1 ≤ R) (A B C : ℝ) (h1 : A^2 + B^2 + C^2 = 1) (p : ℝ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n m : ℕ) [NeZero m], 2 ≤ n → ∀ (i : Fin n) (j : ZMod m),
      |(sphere R n m).lap (fun x => p.eval (arcHeight A B C (midAngle x.1)
          (x.2.val * (2*π/m)))) (i,j) +
        (legendre p).eval (arcHeight A B C (midAngle i) (j.val * (2*π/m)))/R^2| ≤
      K * (|shape n - 1| + (π/n + 2*π/m)/sin (midAngle i)) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨K1,k1,-,l1⟩ := square_bound (first_smooth A B C p)
  obtain ⟨K2,k2,b2,l2⟩ := square_bound (second_smooth A B C p)
  obtain ⟨K3,k3,-,l3⟩ := square_bound (around_smooth A B C p)
  refine ⟨K1+K2+K3, by positivity, fun n m _ hn i j => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp4 := pi_le_four
  have hp := pi_pos
  let h := π/n
  let δ := 2*π/m
  let s := midAngle i
  let θ := j.val * δ
  have hh : 0 < h := div_pos hp hn0
  have hh4 : h ≤ 4 := (div_le_self hp.le hn1).trans hp4
  have hδ : 0 < δ := by positivity
  have hδ4 : δ ≤ 2*π := div_le_self (by positivity) hm1
  obtain ⟨m1,m2⟩ := mid_range hn i
  change h/2 ≤ s at m1
  change s ≤ π - h/2 at m2
  have hS : 0 < sin s := lt_of_lt_of_le (by positivity) (mid_sin hn i)
  have hS1 := sin_le_one s
  have hθ : θ ∈ Icc 0 (2*π) := by
    refine ⟨by positivity, ?_⟩
    calc (j.val:ℝ) * δ ≤ m * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (ZMod.val_lt j).le) hδ.le
      _ = 2*π := by simp only [δ]; field_simp
  have box {x y : ℝ} (hx : |x - s| ≤ h) (hy : |y - θ| ≤ δ) :
      (x,y) ∈ Icc (-10:ℝ) 15 ×ˢ Icc (-10:ℝ) 15 := by
    rw [abs_le] at hx hy
    have := pi_lt_d2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
  have z1 : |s - s| ≤ h := by rw [sub_self, abs_zero]; exact hh.le
  have z2 : |θ - θ| ≤ δ := by rw [sub_self, abs_zero]; exact hδ.le
  let u (x : ℝ) := p.eval (arcHeight A B C x θ)
  let g (y : ℝ) := p.eval (arcHeight A B C s y)
  obtain ⟨y2,hy2,e2⟩ := central_difference (fun x => eval_first A B C p x θ)
    (fun x => eval_second A B C p x θ) s hh
  obtain ⟨y1,hy1,e1⟩ := exists_hasDerivAt_eq_slope u (fun x => first A B C p (x,θ))
    (show s-h < s+h by linarith) (continuous_iff_continuousAt.mpr fun x =>
      (eval_first A B C p x θ).continuousAt).continuousOn (fun x _ => eval_first A B C p x θ)
  obtain ⟨y3,hy3,e3⟩ := central_difference (fun x => eval_around A B C p s x)
    (fun x => eval_around2 A B C p s x) θ hδ
  have hy1' : |y1 - s| ≤ h := by rw [abs_le]; constructor <;> linarith [hy1.1, hy1.2]
  have pg : Function.Periodic g (2*π) := fun y => by simp [g, arcHeight]
  have n1 : g ((j+1).val * (2*π/m)) = g (θ + δ) := cyclic_next pg j
  have n2 : g ((j-1).val * (2*π/m)) = g (θ - δ) := cyclic_prev pg j
  rw [lap_split_eq hR0 hn A B C p i j]
  change |((shape n * ((2*u s - u (s+h) - u (s-h))/h^2) - cos s/sin s *
    ((u (s+h) - u (s-h))/(2*h)))/R^2 + (2*g θ - g ((j+1).val * (2*π/m)) -
      g ((j-1).val * (2*π/m)))/δ^2/(R*sin s)^2) +
    (legendre p).eval (arcHeight A B C s θ)/R^2| ≤ _
  rw [n1, n2]
  have e1' : (u (s+h) - u (s-h))/(2*h) = first A B C p (y1,θ) := by
    rw [e1]; congr 1; ring
  change (2*u s - u (s+h) - u (s-h))/h^2 = _ at e2
  change (2*g θ - g (θ+δ) - g (θ-δ))/δ^2 = _ at e3
  rw [e1', e2, e3, ← polar_equation A B C p h1 hS.ne' θ]
  have key : (shape n * -second A B C p (y2,θ) - cos s/sin s * first A B C p (y1,θ))/R^2 +
      -(sin s * around A B C p (s,y3))/(R*sin s)^2 +
      (second A B C p (s,θ) + cos s/sin s * first A B C p (s,θ) + around A B C p (s,θ)/sin s)/R^2 =
      ((1 - shape n) * second A B C p (y2,θ) + (second A B C p (s,θ) - second A B C p (y2,θ)) +
        cos s * (first A B C p (s,θ) - first A B C p (y1,θ))/sin s +
        (around A B C p (s,θ) - around A B C p (s,y3))/sin s)/R^2 := by
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (show 0 < R^2 by positivity)]
  refine (div_le_self (abs_nonneg _) (one_le_pow₀ hR)).trans ?_
  have hdiv {x : ℝ} (hx : 0 ≤ x) : x ≤ x/sin s := le_div_self hx hS hS1
  have d1 : dist (s,θ) (y1,θ) ≤ h := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm, Real.dist_eq]; exact hy1'
  have d2 : dist (s,θ) (y2,θ) ≤ h := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm, Real.dist_eq]; exact hy2.le
  have d3 : dist (s,θ) (s,y3) ≤ δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, Real.dist_eq]; exact hy3.le
  have t1 : |(1 - shape n) * second A B C p (y2,θ)| ≤ |shape n - 1| * K2 := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (b2 _ (box hy2.le z2)) (abs_nonneg _)
  have t2 : |second A B C p (s,θ) - second A B C p (y2,θ)| ≤ K2*h/sin s :=
    (l2 _ (box z1 z2) _ (box hy2.le z2)).trans
      ((mul_le_mul_of_nonneg_left d2 k2).trans (hdiv (by positivity)))
  have t3 : |cos s * (first A B C p (s,θ) - first A B C p (y1,θ))/sin s| ≤ K1*h/sin s := by
    rw [abs_div, abs_of_pos hS, abs_mul]
    apply div_le_div_of_nonneg_right _ hS.le
    calc _ ≤ 1 * (K1*h) := mul_le_mul (abs_cos_le_one _)
          ((l1 _ (box z1 z2) _ (box hy1' z2)).trans (mul_le_mul_of_nonneg_left d1 k1))
          (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have t4 : |(around A B C p (s,θ) - around A B C p (s,y3))/sin s| ≤ K3*δ/sin s := by
    rw [abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right ((l3 _ (box z1 z2) _ (box z1 hy3.le)).trans
      (mul_le_mul_of_nonneg_left d3 k3)) hS.le
  have s1 := abs_add_le ((1 - shape n) * second A B C p (y2,θ) +
    (second A B C p (s,θ) - second A B C p (y2,θ)) +
    cos s * (first A B C p (s,θ) - first A B C p (y1,θ))/sin s)
    ((around A B C p (s,θ) - around A B C p (s,y3))/sin s)
  have s2 := abs_add_le ((1 - shape n) * second A B C p (y2,θ) +
    (second A B C p (s,θ) - second A B C p (y2,θ)))
    (cos s * (first A B C p (s,θ) - first A B C p (y1,θ))/sin s)
  have s3 := abs_add_le ((1 - shape n) * second A B C p (y2,θ))
    (second A B C p (s,θ) - second A B C p (y2,θ))
  change _ ≤ (K1+K2+K3) * (|shape n - 1| + (h + δ)/sin s)
  have q1 : 0 ≤ h/sin s := by positivity
  have q2 : 0 ≤ δ/sin s := by positivity
  have q3 := abs_nonneg (shape n - 1)
  have r1 : (K1+K2+K3) * (|shape n - 1| + (h + δ)/sin s) = |shape n - 1| * K2 + K2*h/sin s +
      K1*h/sin s + K3*δ/sin s + ((K1+K3)*|shape n - 1| + K3*(h/sin s) + (K1+K2)*(δ/sin s)) := by
    ring
  rw [r1]
  have r2 : 0 ≤ (K1+K3)*|shape n - 1| + K3*(h/sin s) + (K1+K2)*(δ/sin s) := by positivity
  linarith

end Ordered.Charts.Zonal
end
