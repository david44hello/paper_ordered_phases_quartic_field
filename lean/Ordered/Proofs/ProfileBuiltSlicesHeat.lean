-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWindowJump
public import Ordered.Proofs.ScaleWindowEnergy
public import Ordered.Proofs.ScaleWindowSize
public import Ordered.Proofs.ScaleWindowSeries
public import Ordered.Proofs.CollarsSlices

/-! Integrate bounds at one heat time over a dyadic window, and the localized increment of the covariance rows. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Ordered.Profile.Built.SlicesHeat
open Thermal ScaleEvolution

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
  {p : ℝ → I → I → ℝ} {A : ℝ} (h : MarkovHeatSemigroup w L p A)
include h

/-- A first absolute moment of order √t gives the third power of the radius. -/
theorem first (n : ℕ) {f : I → I → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ t > 0, Scale.pair w (fun i j => p t i j * f i j) ≤ K * Real.sqrt (2*t)) :
    Scale.pair w (fun i j => Windows.slice p n i j * f i j) ≤ 18*K*Scale.radius n^3 := by
  obtain ⟨hi,he⟩ := Windows.Dirichlet.weighted h n f
  obtain ⟨hm,hs⟩ := Windows.Dirichlet.moment n
  have hr := Scale.radius_pos n
  have h0 := Windows.Size.exp_integrable n
  have hle := Windows.Size.mass n
  set r := Scale.radius n
  have hg : IntegrableOn (fun t : ℝ => K*(r/2)*Real.exp (-t) + K/r*(t*Real.exp (-t)))
      (Windows.window n) := (h0.const_mul _).add (hm.const_mul _)
  rw [he]
  calc _ ≤ ∫ t in Windows.window n, (K*(r/2)*Real.exp (-t) + K/r*(t*Real.exp (-t))) := by
        refine setIntegral_mono_on hi hg (Windows.measurable n) fun t ht => ?_
        have hp : 0 < t := Windows.subset n ht
        have hq : Real.sqrt (2*t) ≤ r/2 + t/r := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity,?_⟩
          have : (r/2+t/r)^2 = (r/2-t/r)^2 + 2*t := by field_simp; ring
          rw [this]
          linarith [sq_nonneg (r/2-t/r)]
        calc _ ≤ Real.exp (-t)*(K*(r/2+t/r)) := mul_le_mul_of_nonneg_left
              ((hb t hp).trans (mul_le_mul_of_nonneg_left hq hK)) (Real.exp_pos _).le
          _ = _ := by ring
    _ = K*(r/2)*(∫ t in Windows.window n, Real.exp (-t)) +
        K/r*∫ t in Windows.window n, t*Real.exp (-t) := by
        rw [integral_add (h0.const_mul _) (hm.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ K*(r/2)*(4*r^2) + K/r*(16*r^4) := by gcongr
    _ = _ := by field_simp; ring

/-- A second moment of order t gives the fourth power of the radius. -/
theorem second (n : ℕ) {f : I → I → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ t > 0, Scale.pair w (fun i j => p t i j * f i j) ≤ K * t) :
    Scale.pair w (fun i j => Windows.slice p n i j * f i j) ≤ 16*K*Scale.radius n^4 := by
  obtain ⟨hi,he⟩ := Windows.Dirichlet.weighted h n f
  obtain ⟨hm,hs⟩ := Windows.Dirichlet.moment n
  rw [he]
  calc _ ≤ ∫ t in Windows.window n, K*(t*Real.exp (-t)) := by
        refine setIntegral_mono_on hi (hm.const_mul _) (Windows.measurable n) fun t ht => ?_
        calc _ ≤ Real.exp (-t)*(K*t) := mul_le_mul_of_nonneg_left
              (hb t (Windows.subset n ht)) (Real.exp_pos _).le
          _ = _ := by ring
    _ ≤ K*(16*Scale.radius n^4) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hs hK
    _ = _ := by ring

omit h in
/-- One row as a double sum. -/
theorem row_pair (hw : ∀ i, 0 < w i) (H : I → I → ℝ) (f : I → ℝ) (i : I) :
    Scale.pair w (fun a j => H a j * (if a = i then f j/w i else 0)) =
      Scale.single w (fun j => H i j * f j) := by
  unfold Scale.pair Scale.single
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have := (hw i).ne'
    dsimp only
    rw [ite_eq_left rfl]
    field_simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun j _ => by dsimp only; rw [ite_eq_right ha]; ring
  · simp

theorem first_row (n : ℕ) (i : I) {f : I → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ t > 0, Scale.single w (fun j => p t i j * f j) ≤ K * Real.sqrt (2*t)) :
    Scale.single w (fun j => Windows.slice p n i j * f j) ≤ 18*K*Scale.radius n^3 := by
  rw [← row_pair h.hω]
  exact first h n hK fun t ht => by rw [row_pair h.hω]; exact hb t ht

/-- The resolvent commutes with the heat kernel. -/
theorem commute {t : ℝ} (ht : 0 ≤ t) (i k : I) :
    ∑ j, w j * p t i j * freeResolvent p 1 j k = ∑ j, w j * freeResolvent p 1 i j * p t j k := by
  have hi (a b : I) := h.integrableOn_exp_p (v := 1) zero_lt_one a b (le_refl (0:ℝ))
  have e1 : ∑ j, w j * p t i j * freeResolvent p 1 j k =
      ∫ s in Ioi (0:ℝ), Real.exp (-1*s) * p (t+s) i k := by
    simp only [freeResolvent,← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => (hi j k).const_mul _]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [← h.semi t ht s (le_of_lt hs),Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, w j * freeResolvent p 1 i j * p t j k =
      ∫ s in Ioi (0:ℝ), Real.exp (-1*s) * p (t+s) i k := by
    have e (j : I) : w j * freeResolvent p 1 i j * p t j k =
        (w j * p t j k) * freeResolvent p 1 i j := by ring
    simp only [e]
    simp only [freeResolvent,← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => (hi i j).const_mul _]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [add_comm t s,← h.semi s (le_of_lt hs) t ht,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1,e2]

theorem slice_commute (n : ℕ) (i k : I) :
    ∑ j, w j * Windows.slice p n i j * freeResolvent p 1 j k =
      ∑ j, w j * freeResolvent p 1 i j * Windows.slice p n j k := by
  have hi (a b : I) := Windows.integrable h n a b
  have e1 (j : I) : w j * Windows.slice p n i j * freeResolvent p 1 j k =
      ∫ t in Windows.window n, Real.exp (-t)*(w j * p t i j * freeResolvent p 1 j k) := by
    unfold Windows.slice
    rw [← integral_const_mul,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have e2 (j : I) : w j * freeResolvent p 1 i j * Windows.slice p n j k =
      ∫ t in Windows.window n, Real.exp (-t)*(w j * freeResolvent p 1 i j * p t j k) := by
    unfold Windows.slice
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  simp only [e1,e2]
  rw [← integral_finsetSum _ fun j _ => ?_,← integral_finsetSum _ fun j _ => ?_]
  · refine setIntegral_congr_fun (Windows.measurable n) fun t ht => ?_
    rw [← Finset.mul_sum,← Finset.mul_sum,commute h (le_of_lt (Windows.subset n ht))]
  · exact ((hi j k).const_mul (w j * freeResolvent p 1 i j)).congr (ae_of_all _ fun t => by ring)
  · exact (((hi i j).const_mul (w j)).mul_const (freeResolvent p 1 j k)).congr
      (ae_of_all _ fun t => by ring)

/-- Localized form of the increment estimate. The weight is moved to the vertex of the row. -/
theorem increments (n : ℕ) {f : I → ℝ} {S K : ℝ} (hf : ∀ i, 0 ≤ f i) (hS0 : 0 ≤ S)
    (hS : ∀ i, Scale.single w (fun j => freeResolvent p 1 i j^2) ≤ S)
    (hK : Scale.pair w (fun i j => Windows.slice p n i j * |f i - f j|) ≤ K) :
    Scale.pair w (fun i j => f i * Scale.single w (fun m =>
        (freeResolvent p 1 m i - freeResolvent p 1 m j)^2) * Windows.slice p n i j) ≤
      100*A*Scale.radius n^3 * Scale.single w f + S*K := by
  let C := freeResolvent p 1
  let H := Windows.slice p n
  let D (i : I) := Scale.single w (fun j => C i j^2)
  have hw i := (h.hω i).le
  have hC (i j : I) : C i j = C j i := freeResolvent_symm h 1 i j
  have hH (i j : I) : H i j = H j i := (Windows.symm h n i j).symm
  have hD i : 0 ≤ D i := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  let m := Scale.single w (fun _ => (1:ℝ))
  let R (i : I) := Scale.single w (H i)
  have hR (i j : I) : R i = R j := by
    change Scale.single w (Windows.slice p n i) = Scale.single w (Windows.slice p n j)
    rw [Windows.Size.row_eq h n i,Windows.Size.row_eq h n j]
  -- the mixed term as a diagonal entry
  let X (i : I) := ∑ j, ∑ l, w j * w l * (C i j * H j l * C i l)
  have hX (i : I) : ∑ j, ∑ l, w j * w l * (H i j * C l i * C l j) = X i := by
    have e1 : ∑ j, ∑ l, w j * w l * (H i j * C l i * C l j) =
        ∑ l, w l * C l i * ∑ j, w j * H i j * C j l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hC j l]; ring
    have e2 : X i = ∑ l, w l * C l i * ∑ j, w j * C i j * H j l := by
      unfold X
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hC i l]; ring
    rw [e1,e2]
    exact Finset.sum_congr rfl fun l _ => congrArg _ (slice_commute h n i l)
  have hJ (x : I) : 2*(R x * D x) - 2*X x ≤ 100*A*Scale.radius n^3 := by
    refine le_trans (le_of_eq ?_) (Windows.jump h n x)
    have e (j k : I) : w j*w k*(H j k*(C x j-C x k)^2) =
        w j*C x j^2*(w k*H j k) + w k*C x k^2*(w j*H k j) - 2*(w j*w k*(C x j*H j k*C x k)) := by
      rw [hH k j]; ring
    change _ = ∑ j, ∑ k, w j*w k*(H j k*(C x j-C x k)^2)
    simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
    have e3 : ∑ j, w j*C x j^2*(∑ k, w k*H j k) = R x * D x := by
      unfold D Scale.single
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (∑ k, w k*H j k) = R x from hR j x]
      ring
    have e4 : ∑ j, ∑ k, w k*C x k^2*(w j*H k j) = R x * D x := by
      rw [Finset.sum_comm,← e3]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    rw [e3,e4]
    ring
  have hL : Scale.pair w (fun i j => f i * Scale.single w (fun m => (C m i-C m j)^2) * H i j) =
      ∑ i, w i*f i*(2*(R i*D i) - 2*X i) + ∑ j, w j*D j*∑ i, w i*H i j*(f i-f j) := by
    have e (i j : I) : w i*w j*(f i*Scale.single w (fun m => (C m i-C m j)^2)*H i j) =
        w i*f i*D i*(w j*H i j) + w j*D j*(w i*H i j*f i) -
          2*(w i*f i*∑ l, w j*w l*(H i j*C l i*C l j)) := by
      have e5 : Scale.single w (fun m => (C m i-C m j)^2) =
          D i + D j - 2*∑ l, w l*(C l i*C l j) := by
        unfold D Scale.single
        rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by dsimp only; rw [hC i l,hC j l]; ring
      have e6 : ∑ l, w j*w l*(H i j*C l i*C l j) = w j*H i j*∑ l, w l*(C l i*C l j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e5,e6]
      ring
    unfold Scale.pair
    simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hX]
    have e7 : ∑ i, ∑ j, w j*D j*(w i*H i j*f i) = ∑ j, w j*D j*∑ i, w i*H i j*f i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have e8 (j : I) : ∑ i, w i*H i j*(f i-f j) = (∑ i, w i*H i j*f i) - f j*R j := by
      unfold R Scale.single
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hH j i]; ring
    have e9 (i : I) : ∑ j, w j*H i j = R i := rfl
    simp only [e7,e8,e9]
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  change Scale.pair w (fun i j => f i * Scale.single w (fun m => (C m i-C m j)^2) * H i j) ≤ _
  rw [hL]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ i, w i*f i*(100*A*Scale.radius n^3) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hJ i) (mul_nonneg (hw i) (hf i))
      _ = _ := by
          rw [← Finset.sum_mul,mul_comm]
          rfl
  · calc _ ≤ ∑ j, w j*S*∑ i, w i*H i j*|f i-f j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          have k1 : ∑ i, w i*H i j*(f i-f j) ≤ ∑ i, w i*H i j*|f i-f j| :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _)
              (mul_nonneg (hw i) (Windows.nonneg h n i j))
          have k2 : 0 ≤ ∑ i, w i*H i j*|f i-f j| := Finset.sum_nonneg fun i _ =>
            mul_nonneg (mul_nonneg (hw i) (Windows.nonneg h n i j)) (abs_nonneg _)
          exact (mul_le_mul_of_nonneg_left k1 (mul_nonneg (hw j) (hD j))).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS j) (hw j)) k2)
      _ = S*Scale.pair w (fun i j => H i j*|f i-f j|) := by
          unfold Scale.pair
          rw [Finset.sum_comm,Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum,Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hK hS0

end Ordered.Profile.Built.SlicesHeat
end
