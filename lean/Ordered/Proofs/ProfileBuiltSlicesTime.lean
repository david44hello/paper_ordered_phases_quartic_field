-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalLong
public import Ordered.Proofs.TimeWalkMoment
public import Ordered.Proofs.CollarsWeight

/-! Functions of time under the product heat on a cycle times a finite space. Translation, squared translation and one-row bounds. -/
@[expose] public section
noncomputable section
open Filter Set
namespace Ordered.Profile.Built.SlicesTime
open Thermal Thermal.Varying TimeWalk
open LineWalk (periodHeat)

section Cycle
variable {N : ℕ} [NeZero N] (a : ZMod N → ℝ)

/-- Total variation around the cycle. -/
def variation := ∑ u, |a (u+1) - a u|

theorem variation_nonneg : 0 ≤ variation a := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem shift_nat (m : ℕ) : ∑ u, |a (u+(m:ZMod N)) - a u| ≤ m * variation a := by
  have hi (u : ZMod N) : (Equiv.addRight (1 : ZMod N))^[m] u = u + m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply',ih]; simp [add_assoc]
  have h := Collars.Weighted.translation (Equiv.addRight (1 : ZMod N)) a m
  simp only [hi] at h
  exact h

theorem shift_le (d : ZMod N) : ∑ u, |a (u+d) - a u| ≤ (d.valMinAbs.natAbs:ℝ) * variation a := by
  obtain ⟨m,hm⟩ := Int.eq_nat_or_neg d.valMinAbs
  have hd : (d.valMinAbs : ZMod N) = d := d.coe_valMinAbs
  rcases hm with hm | hm
  · rw [hm] at hd
    rw [hm,Int.natAbs_natCast,← hd,Int.cast_natCast]
    exact shift_nat a m
  · rw [hm] at hd
    rw [hm,Int.natAbs_neg,Int.natAbs_natCast,← hd,Int.cast_neg,Int.cast_natCast]
    refine le_trans (le_of_eq ?_) (shift_nat a m)
    rw [← Equiv.sum_comp (Equiv.addRight (m:ZMod N))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_addRight,add_neg_cancel_right]
    exact abs_sub_comm _ _

variable {a} {M : ℝ}

theorem step_nat (hM : ∀ u, |a (u+1) - a u| ≤ M) (u : ZMod N) (m : ℕ) :
    |a (u+(m:ZMod N)) - a u| ≤ m * M := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := abs_sub_le (a (u+((m+1:ℕ):ZMod N))) (a (u+m)) (a u)
    have h1 := hM (u+m)
    rw [add_assoc] at h1
    push_cast at h ⊢
    linarith

theorem step_le (hM : ∀ u, |a (u+1) - a u| ≤ M) (u d : ZMod N) :
    |a (u+d) - a u| ≤ (d.valMinAbs.natAbs:ℝ) * M := by
  obtain ⟨m,hm⟩ := Int.eq_nat_or_neg d.valMinAbs
  have hd : (d.valMinAbs : ZMod N) = d := d.coe_valMinAbs
  rcases hm with hm | hm
  · rw [hm] at hd
    rw [hm,Int.natAbs_natCast,← hd,Int.cast_natCast]
    exact step_nat hM u m
  · rw [hm] at hd
    rw [hm,Int.natAbs_neg,Int.natAbs_natCast,← hd,Int.cast_neg,Int.cast_natCast]
    have h := step_nat hM (u + -(m:ZMod N)) m
    rwa [neg_add_cancel_right,abs_sub_comm] at h

variable {ε s : ℝ} (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s)
include hN he hs

/-- Sum over both times, by the displacement. -/
theorem double (F : ZMod N → ZMod N → ℝ) :
    ∑ u, ∑ v, ε*ε*(heat ε s u v * F u v) =
      ∑ d, ε*(ε*heat ε s 0 d) * ∑ u, F u (u+d) := by
  have h1 (u : ZMod N) : ∑ v, ε*ε*(heat ε s u v * F u v) =
      ∑ d, ε*ε*(heat ε s 0 d * F u (u+d)) := by
    rw [← Equiv.sum_comp (Equiv.addLeft u)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [trans_inv hN he s u (u+d),add_sub_cancel_left]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

theorem translation : ∑ u, ∑ v, ε*ε*(heat ε s u v * |a u - a v|) ≤
    variation a * Real.sqrt (2*s) := by
  rw [double hN he hs]
  have hV := variation_nonneg a
  calc _ ≤ ∑ d, ε*(ε*heat ε s 0 d) * ((d.valMinAbs.natAbs:ℝ) * variation a) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_
          (mul_nonneg he.le (mul_nonneg he.le (heat_nonneg he hs _ _)))
        refine le_trans (le_of_eq ?_) (shift_le a d)
        exact Finset.sum_congr rfl fun u _ => abs_sub_comm _ _
    _ = variation a * ∑ d, ε*heat ε s 0 d*circle ε 0 d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [circle,sub_zero]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (first_moment hN he hs 0) hV

theorem squares {ℓ : ℝ} (hM : ∀ u, |a (u+1) - a u| ≤ ℓ*ε) :
    ∑ u, ∑ v, ε*ε*(heat ε s u v * (a u - a v)^2) ≤ ℓ * variation a * (2*s) := by
  rw [double hN he hs]
  have hV := variation_nonneg a
  have hl : 0 ≤ ℓ := by
    have := (abs_nonneg _).trans (hM 0)
    exact nonneg_of_mul_nonneg_left this he
  calc _ ≤ ∑ d, ε*(ε*heat ε s 0 d) *
        ((d.valMinAbs.natAbs:ℝ)*(ℓ*ε) * ((d.valMinAbs.natAbs:ℝ) * variation a)) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_
          (mul_nonneg he.le (mul_nonneg he.le (heat_nonneg he hs _ _)))
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (shift_le a d) (by positivity))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← sq_abs,abs_sub_comm,sq]
        exact mul_le_mul_of_nonneg_right (step_le hM u d) (abs_nonneg _)
    _ = ℓ * variation a * ∑ d, ε*heat ε s 0 d*circle ε 0 d^2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [circle,sub_zero]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (second_moment hN he hs 0) (mul_nonneg hl hV)

theorem one_row {ℓ : ℝ} (hM : ∀ u, |a (u+1) - a u| ≤ ℓ*ε) (u : ZMod N) :
    ∑ v, ε*(heat ε s u v * |a u - a v|) ≤ ℓ * Real.sqrt (2*s) := by
  have hl : 0 ≤ ℓ := by
    have := (abs_nonneg _).trans (hM 0)
    exact nonneg_of_mul_nonneg_left this he
  calc _ ≤ ∑ v, ℓ*(ε*heat ε s u v*circle ε u v) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have h := step_le hM u (v-u)
        rw [add_sub_cancel,abs_sub_comm] at h
        have hp := mul_nonneg he.le (heat_nonneg he hs u v)
        calc _ = ε*heat ε s u v*|a u - a v| := by ring
          _ ≤ ε*heat ε s u v*((((v-u).valMinAbs.natAbs:ℕ):ℝ)*(ℓ*ε)) :=
            mul_le_mul_of_nonneg_left h hp
          _ = _ := by rw [circle]; ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (first_moment hN he hs u) hl

end Cycle

section Product
variable {N : ℕ} [NeZero N] {Y : Type} [Fintype Y] [DecidableEq Y] {ω : Y → ℝ} {L : Y → Y → ℝ}
  {σ : ℝ → Y → Y → ℝ} {C : ℝ} (h : SpatialGraphHeat ω L σ C) {ε s : ℝ}
  (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s)

/-- Volume of a site and heat between two sites. -/
def vol (ω : Y → ℝ) (ε : ℝ) (x : Fin N × Y) := ε*ω x.2
abbrev clock (x : Fin N × Y) : ZMod N := cyclicIndex N x.1

include h hs in
/-- A function of the two times. -/
theorem pair_time (F : ZMod N → ZMod N → ℝ) :
    Scale.pair (vol ω ε) (fun x y : Fin N × Y => periodHeat N ε σ s x y * F (clock x) (clock y)) =
      (∑ y, ω y) * ∑ u, ∑ v, ε*ε*(heat ε s u v * F u v) := by
  have e1 (x : Fin N × Y) : ∑ y : Fin N × Y, vol ω ε x * vol ω ε y *
      (periodHeat N ε σ s x y * F (clock x) (clock y)) =
      ω x.2 * ∑ v, ε*ε*(heat ε s (clock x) v * F (clock x) v) := by
    rw [Fintype.sum_prod_type,← Equiv.sum_comp (cyclicIndex N) (fun v => ε*ε*(heat ε s (clock x) v *
      F (clock x) v)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e2 (y : Y) : vol ω ε x * vol ω ε (v,y) * (periodHeat N ε σ s x (v,y) *
        F (clock x) (clock (v,y))) = ω x.2 * (ε*ε*(heat ε s (clock x) (cyclicIndex N v) *
          F (clock x) (cyclicIndex N v))) * (ω y*σ s x.2 y) := by
      change ε*ω x.2*(ε*ω y)*(heat ε s (cyclicIndex N x.1) (cyclicIndex N v)*σ s x.2 y*_) = _
      ring
    simp only [e2]
    rw [← Finset.mul_sum,h.markov s hs,mul_one]
  unfold Scale.pair
  simp only [e1]
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (cyclicIndex N) (fun u => ∑ v, ε*ε*(heat ε s u v *
      F u v)),Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]

include hN he in
/-- A weight in time at the first vertex and a function of the two places. -/
theorem pair_space (ρ : ZMod N → ℝ) (E : Y → Y → ℝ) :
    Scale.pair (vol ω ε) (fun x y : Fin N × Y => periodHeat N ε σ s x y *
        (ρ (clock x) * E x.2 y.2)) =
      (∑ u, ε*ρ u) * Scale.pair ω (fun x y => σ s x y * E x y) := by
  have e1 (x : Fin N × Y) : ∑ y : Fin N × Y, vol ω ε x * vol ω ε y *
      (periodHeat N ε σ s x y * (ρ (clock x) * E x.2 y.2)) =
      ε*ρ (clock x) * ∑ y, ω x.2*ω y*(σ s x.2 y*E x.2 y) := by
    rw [Fintype.sum_prod_type_right,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e2 (v : Fin N) : vol ω ε x * vol ω ε (v,y) * (periodHeat N ε σ s x (v,y) *
        (ρ (clock x) * E x.2 y)) = ε*ρ (clock x)*(ω x.2*ω y*(σ s x.2 y*E x.2 y)) *
          (ε*heat ε s (clock x) (cyclicIndex N v)) := by
      change ε*ω x.2*(ε*ω y)*(heat ε s (cyclicIndex N x.1) (cyclicIndex N v)*σ s x.2 y*_) = _
      ring
    simp only [e2]
    rw [← Finset.mul_sum,Equiv.sum_comp (cyclicIndex N) (fun v => ε*heat ε s (clock x) v),
      markov hN he s,mul_one]
  unfold Scale.pair
  simp only [e1]
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (cyclicIndex N) (fun u => ε*ρ u),Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]

include h hs in
/-- One row of a function of time. -/
theorem row_time (F : ZMod N → ℝ) (x : Fin N × Y) :
    Scale.single (vol ω ε) (fun y : Fin N × Y => periodHeat N ε σ s x y * F (clock y)) =
      ∑ v, ε*(heat ε s (clock x) v * F v) := by
  unfold Scale.single
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (cyclicIndex N) (fun v => ε*(heat ε s (clock x) v * F v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e2 (y : Y) : vol ω ε (v,y) * (periodHeat N ε σ s x (v,y) * F (clock (v,y))) =
      ε*(heat ε s (clock x) (cyclicIndex N v) * F (cyclicIndex N v)) * (ω y*σ s x.2 y) := by
    change ε*ω y*(heat ε s (cyclicIndex N x.1) (cyclicIndex N v)*σ s x.2 y*_) = _
    ring
  simp only [e2]
  rw [← Finset.mul_sum,h.markov s hs,mul_one]

/-- The mass of a function of time. -/
theorem single_time (F : ZMod N → ℝ) :
    Scale.single (vol ω ε) (fun y : Fin N × Y => F (clock y)) = (∑ y, ω y) * ∑ u, ε*F u := by
  unfold Scale.single vol
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (cyclicIndex N) (fun u => ε*F u),Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

end Product

end Ordered.Profile.Built.SlicesTime
end
