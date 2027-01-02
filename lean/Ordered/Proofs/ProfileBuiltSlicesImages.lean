-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSlicesModes
public import Ordered.Proofs.ProfileBuiltSlicesTime

/-! The omitted images between two sites of the ring graph, their increment at the second site, and the fourth row in terms of them. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.Profile.Built.SlicesImages
open Longitude Thermal Thermal.Varying Charts.Latitude RingModes SlicesScalar SlicesModes

/-- Powers of a summable nonnegative family. -/
theorem power_sum {W : ℤ → ℝ} (h0 : ∀ m, 0 ≤ W m) {s : ℝ} (hs : HasSum W s) (k : ℕ) :
    Summable (fun m => W m^(k+1)) ∧ (∑' m, W m^(k+1)) ≤ s^(k+1) := by
  have hle (m : ℤ) : W m ≤ s := le_hasSum hs m fun j _ => h0 j
  have hb (m : ℤ) : W m^(k+1) ≤ s^k*W m := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 m) (hle m) k) (h0 m)
  have hsum := Summable.of_nonneg_of_le (fun m => pow_nonneg (h0 m) (k+1)) hb (hs.summable.mul_left _)
  refine ⟨hsum,(hsum.tsum_le_tsum hb (hs.summable.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left,hs.tsum_eq,pow_succ]

/-- The part of a family without index zero. -/
theorem tail_sum {W : ℤ → ℝ} (h0 : ∀ m, 0 ≤ W m) {s : ℝ} (hs : HasSum W s) (k : ℕ) :
    W 0 ≤ s ∧ 0 ≤ (∑' m, W m^(k+1)) - W 0^(k+1) ∧
      (∑' m, W m^(k+1)) - W 0^(k+1) ≤ (s-W 0)^(k+1) := by
  let V (m : ℤ) := if m = 0 then 0 else W m
  have hV (m : ℤ) : 0 ≤ V m := by unfold V; split_ifs <;> simp [h0]
  have h1 : HasSum V (s-W 0) := by
    have := hs.summable.tsum_eq_add_tsum_ite 0
    rw [hs.tsum_eq] at this
    have hsV : Summable V := .of_nonneg_of_le hV (fun m => by
      unfold V; split_ifs <;> simp [h0]) hs.summable
    rw [show s-W 0 = ∑' m, V m by linarith]
    exact hsV.hasSum
  have h2 := (power_sum h0 hs k).1.tsum_eq_add_tsum_ite 0
  have h3 : (∑' m : ℤ, if m = 0 then 0 else W m^(k+1)) = ∑' m, V m^(k+1) :=
    tsum_congr fun m => by unfold V; split_ifs <;> simp
  rw [h3] at h2
  have h4 : 0 ≤ ∑' m, V m^(k+1) := tsum_nonneg fun m => pow_nonneg (hV m) _
  exact ⟨le_hasSum hs 0 fun j _ => h0 j,by linarith,by linarith [(power_sum hV h1 k).2]⟩

/-- The combined fourth and cube defect at one pair. -/
theorem fourth_pair {W : ℤ → ℝ} (h0 : ∀ m, 0 ≤ W m) {C c d : ℝ} (hs : HasSum W C)
    (hc : C-W 0 ≤ c) (hd : 0 ≤ d) (hdc : d ≤ c) :
    |C^4-(∑' m, W m^4)-4*d*(∑' m, W m^3)| ≤ 4*C^3*|C-W 0-d| + 16*c^2*C^2 := by
  obtain ⟨a0,a1,a2⟩ := tail_sum h0 hs 3
  obtain ⟨-,b1,b2⟩ := tail_sum h0 hs 2
  set D := C-W 0
  set r := (∑' m, W m^(3+1)) - W 0^(3+1)
  set q := (∑' m, W m^(2+1)) - W 0^(2+1)
  have hD : 0 ≤ D := sub_nonneg.mpr a0
  have hw := h0 0
  have hC : C = W 0+D := by unfold D; ring
  have hc0 : 0 ≤ c := hD.trans hc
  have hDC : D ≤ C := by linarith
  have hWC : W 0 ≤ C := a0
  have hC0 : 0 ≤ C := hw.trans a0
  have e : C^4-(∑' m, W m^4)-4*d*(∑' m, W m^3) =
      4*W 0^3*(D-d)+(6*W 0^2*D^2+4*W 0*D^3+(D^4-r)-4*d*q) := by
    have e1 : (∑' m, W m^4) = r+W 0^4 := by unfold r; norm_num
    have e2 : (∑' m, W m^3) = q+W 0^3 := by unfold q; norm_num
    rw [e1,e2,hC]; ring
  have hD2 : D^2 ≤ c^2 := pow_le_pow_left₀ hD hc 2
  have k1 : 6*W 0^2*D^2 ≤ 6*(c^2*C^2) := by
    have := mul_le_mul (pow_le_pow_left₀ hw hWC 2) hD2 (sq_nonneg _) (sq_nonneg _)
    linarith
  have k2 : 4*W 0*D^3 ≤ 4*(c^2*C^2) := by
    have h1 : W 0*D ≤ C*C := mul_le_mul hWC hDC hD hC0
    have h2 := mul_le_mul h1 hD2 (sq_nonneg _) (by positivity)
    calc _ = 4*(W 0*D*D^2) := by ring
      _ ≤ 4*(C*C*c^2) := by linarith
      _ = _ := by ring
  have k3 : D^4 ≤ c^2*C^2 := by
    calc D^4 = D^2*D^2 := by ring
      _ ≤ _ := mul_le_mul hD2 (pow_le_pow_left₀ hD hDC 2) (sq_nonneg _) (sq_nonneg _)
  have k4 : 4*d*q ≤ 4*(c^2*C^2) := by
    have h1 : d*q ≤ c*D^3 := mul_le_mul hdc b2 b1 hc0
    have h2 : c*D^3 ≤ c^2*C^2 := by
      calc c*D^3 = c*D*D^2 := by ring
        _ ≤ c*c*C^2 := mul_le_mul (mul_le_mul_of_nonneg_left hc hc0)
            (pow_le_pow_left₀ hD hDC 2) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    linarith
  have k5 : 0 ≤ 6*W 0^2*D^2 ∧ 0 ≤ 4*W 0*D^3 ∧ 0 ≤ 4*d*q := ⟨by positivity,by positivity,by positivity⟩
  have k6 : |4*W 0^3*(D-d)| ≤ 4*C^3*|D-d| := by
    rw [abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ hw hWC 3]) (abs_nonneg _)
  have k7 : |6*W 0^2*D^2+4*W 0*D^3+(D^4-r)-4*d*q| ≤ 16*c^2*C^2 := by
    have : 0 ≤ c^2*C^2 := by positivity
    have a3 : 0 ≤ r := a1
    have a4 : r ≤ D^4 := a2
    rw [abs_le]
    constructor <;> linarith [k5.1,k5.2.1,k5.2.2]
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add k6 k7)

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Longitude.Grid b R) [NeZero g.m] [NeZero g.N]

/-- Covariance on the cycle. -/
abbrev cov (i j : Model.IndexAt n g) := freeResolvent (P.time g) 1 i j
/-- The images without the nearest one. -/
def omitted (i j : Model.IndexAt n g) := cov P g i j - P.wrap g i j 0

theorem omitted_range (hb : 1 ≤ b) (i j : Model.IndexAt n g) :
    0 ≤ omitted P g i j ∧ omitted P g i j ≤ Model.imageCost := by
  have h := P.wrap_split g i j
  have h1 : 0 ≤ ∑' m, P.nonzero g i j m := tsum_nonneg fun m => P.nonzero_nonneg g i j m
  have h2 := P.nonzero_total g hb i j
  unfold omitted cov
  constructor <;> linarith

/-- Distance of two times along the shorter arc. -/
def lag (i j : Model.IndexAt n g) : ℝ := |(Winding.delta i.1 j.1:ℝ)| * g.e

theorem lag_range (i j : Model.IndexAt n g) : 0 ≤ lag g i j ∧ lag g i j ≤ (g.N*g.e)/2 := by
  have h : 2 * |(Winding.delta i.1 j.1:ℝ)| ≤ g.N := by exact_mod_cast Winding.nearest i.1 j.1
  have he := g.he
  exact ⟨by unfold lag; positivity,by unfold lag; nlinarith⟩

theorem lag_circle (i j : Model.IndexAt n g) :
    lag g i j ≤ TimeWalk.circle g.e (SlicesTime.clock i) (SlicesTime.clock j) := by
  have hd := LineWalk.delta_cast i.1 j.1
  have h := ZMod.natAbs_min_of_le_div_two g.N (Winding.delta i.1 j.1)
    ((SlicesTime.clock j - SlicesTime.clock i).valMinAbs) (by
      rw [hd,ZMod.coe_valMinAbs]; rfl) (by
      have h := Winding.nearest i.1 j.1
      rw [Int.abs_eq_natAbs] at h
      omega)
  unfold lag TimeWalk.circle
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ g.he.le
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr h

/-- Sum over all images of one oscillator. -/
theorem oscillator {ω : ℝ} (hω : 0 < ω) (d : ℤ) (hd : 2*|d| ≤ (g.N:ℤ)) :
    HasSum (fun m : ℤ => line g.e ω (((d+m*g.N:ℤ):ℝ)*g.e))
      (loop (eta g.e ω) (amplitude g.e ω) (g.N*g.e) (|(d:ℝ)| * g.e)) := by
  have he := g.he
  have hN : (0:ℝ) < g.N := Nat.cast_pos.mpr g.hN
  have hd' : 2 * |(d:ℝ)| ≤ g.N := by exact_mod_cast hd
  have h := hasSum_images (amplitude g.e ω) (eta_pos he hω) (mul_pos hN he)
    (t := |(d:ℝ)| * g.e) ⟨by positivity,by nlinarith [abs_nonneg (d:ℝ)]⟩
  rcases le_total 0 (d:ℝ) with h0 | h0
  · refine h.congr_fun fun m => ?_
    rw [abs_of_nonneg h0]
    unfold line
    congr 1
    push_cast; ring
  · have h1 := (Equiv.neg ℤ).hasSum_iff.mpr h
    refine h1.congr_fun fun m => ?_
    rw [abs_of_nonpos h0,← line_even]
    unfold line
    simp only [Function.comp_apply,Equiv.neg_apply]
    congr 1
    push_cast; ring

theorem wrap_modes (i j : Model.IndexAt n g) (m : ℤ) : P.wrap g i j m =
    ∑ α, line g.e (P.freq g α) (((Winding.delta i.1 j.1+m*g.N:ℤ):ℝ)*g.e)*P.mode g α i.2*P.mode g α j.2 :=
  P.line_eq g i.2 j.2 _

theorem omitted_modes (i j : Model.IndexAt n g) : omitted P g i j =
    ∑ α, rest g.e (P.freq g α) (g.N*g.e) (lag g i j)*P.mode g α i.2*P.mode g α j.2 := by
  have h1 : HasSum (P.wrap g i j) (∑ α, loop (eta g.e (P.freq g α)) (amplitude g.e (P.freq g α))
      (g.N*g.e) (lag g i j)*P.mode g α i.2*P.mode g α j.2) := by
    have : P.wrap g i j = fun m => ∑ α, line g.e (P.freq g α)
        (((Winding.delta i.1 j.1+m*g.N:ℤ):ℝ)*g.e)*P.mode g α i.2*P.mode g α j.2 :=
      funext fun m => wrap_modes P g i j m
    rw [this]
    exact hasSum_sum fun α _ => ((oscillator g (P.freq_pos g α) _
      (Winding.nearest i.1 j.1)).mul_right _).mul_right _
  have h2 := h1.unique (P.wrap_sum g i j)
  unfold omitted cov
  rw [← h2,wrap_modes,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [zero_mul,add_zero]
  have : line g.e (P.freq g α) ((Winding.delta i.1 j.1:ℝ)*g.e) =
      line g.e (P.freq g α) (lag g i j) := by
    unfold line Longitude.profile lag
    rw [abs_mul,abs_mul |(Winding.delta i.1 j.1:ℝ)|,abs_abs]
  rw [this]
  unfold rest
  ring

/-- The increment at the second site. -/
theorem omitted_step (hN : 16 ≤ g.N) (h16 : 16 ≤ (g.N:ℝ)*g.e) (i j : Model.IndexAt n g) :
    |omitted P g i j - omitted P g i i| ≤ 2*spatialConstant*lag g i j +
      |drift P g (g.N*g.e) i.2 j.2| := by
  have hl := lag_range g i j
  have h0 : lag g i i = 0 := by simp [lag,Winding.self]
  have e : omitted P g i j - omitted P g i i =
      (∑ α, (rest g.e (P.freq g α) (g.N*g.e) (lag g i j)-rest g.e (P.freq g α) (g.N*g.e) 0)*
        (P.mode g α i.2*P.mode g α j.2)) + drift P g (g.N*g.e) i.2 j.2 := by
    rw [omitted_modes,omitted_modes,h0,drift,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  calc _ ≤ ∑ α, lag g i j/2*(P.mode g α i.2^2/P.freq g α^4+P.mode g α j.2^2/P.freq g α^4) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hf := P.freq_pos g α
        have h1 := rest_step g.he (freq_one P g α) hN rfl h16 hl.1 hl.2
        have h2 : |P.mode g α i.2*P.mode g α j.2| ≤ (P.mode g α i.2^2+P.mode g α j.2^2)/2 := by
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (P.mode g α i.2+P.mode g α j.2),
            sq_nonneg (P.mode g α i.2-P.mode g α j.2)]
        rw [abs_mul]
        calc _ ≤ lag g i j/P.freq g α^4*((P.mode g α i.2^2+P.mode g α j.2^2)/2) :=
              mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg hl.1 (by positivity))
          _ = _ := by ring
    _ = lag g i j/2*(square P g i.2+square P g j.2) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib]; rfl
    _ ≤ lag g i j/2*(2*spatialConstant+2*spatialConstant) :=
        mul_le_mul_of_nonneg_left (add_le_add (square_le P g _) (square_le P g _))
          (div_nonneg hl.1 zero_le_two)
    _ = _ := by ring

/-- The fourth row of the line in terms of the images on the cycle. -/
theorem line_fourth (i : Model.IndexAt n g) :
    (∑' p : ℤ, ∑ y, g.e*(P.S g).weight y*P.lineKernel g p i.2 y^4) =
      ∑ j, P.volumeCell g j*∑' m, P.wrap g i j m^4 := by
  let f (p : ℤ) := ∑ y, g.e*(P.S g).weight y*P.lineKernel g p i.2 y^4
  have hk (p : ℤ) (y) : 0 ≤ P.lineKernel g p i.2 y := by
    rw [← P.line_eq]; exact Fold.line_nonneg _ _ _ _
  have hs (y) : Summable fun p => P.lineKernel g p i.2 y^4 :=
    (power_sum (fun p => hk p y) (summable_green P.pos P.rings g.he
      (Model.enumeration n g i.2) (Model.enumeration n g y)).hasSum 3).1
  have hf : Summable f := summable_sum fun y _ => (hs y).mul_left _
  change ∑' p, f p = _
  rw [Winding.sum f hf i.1,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw (y) : Summable fun m => P.wrap g i (s,y) m^4 :=
    (power_sum (P.wrap_nonneg g i (s,y)) (P.wrap_sum g i (s,y)) 3).1
  have e (m : ℤ) : f (Winding.delta i.1 s+m*g.N) =
      ∑ y, g.e*(P.S g).weight y*P.wrap g i (s,y) m^4 :=
    Finset.sum_congr rfl fun y _ => by rw [← P.line_eq]; rfl
  simp only [e]
  rw [Summable.tsum_finsetSum fun y _ => (hw y).mul_left _]
  exact Finset.sum_congr rfl fun y _ => tsum_mul_left

end Ordered.Profile.Built.SlicesImages
end
