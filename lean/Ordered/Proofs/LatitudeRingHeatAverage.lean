-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatDirections

/-! Product averages on the ring graph and their total error. -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ordered.Charts.RingHeat
open Latitude

variable {n m N : ℕ} [NeZero m] [NeZero N] (P : Physical) {η : ℝ}

theorem size_l2 (u : Ring n m N → ℝ) :
    (P.ring n m N).L2sq u = P.dt N * longitude m * size P u := by
  simp only [Physical.ring, Mesh.product, Mesh.L2sq, Mesh.mass, Fintype.sum_prod_type, sphere,
    size, mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change P.dt N * _ * _ = _
  ring

theorem size_three (u v w : Ring n m N → ℝ) :
    size P (u + v + w) ≤ 3 * (size P u + size P v + size P w) := by
  simp only [size, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have := weight_pos P.radius_pos i
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg this.le (sq_nonneg (u (t,i,j) - v (t,i,j))),
    mul_nonneg this.le (sq_nonneg (u (t,i,j) - w (t,i,j))),
    mul_nonneg this.le (sq_nonneg (v (t,i,j) - w (t,i,j)))]

def meshError (n m N : ℕ) (η : ℝ) :=
  3 * ((η + P.dt N)^2 + (η + width P.R n)^2 + (P.R * (η + longitude m))^2)

/-- A function constant on the product blocks close to the given one. -/
theorem average_error (hη : 0 < η) (hn : 2 ≤ n) (u : Ring n m N → ℝ) {S : ℝ}
    (hS : ∀ x, |u x| ≤ S) :
    ∃ v : ℕ × ℕ × ℕ → ℝ, (∀ z, |v z| ≤ S) ∧
      (P.ring n m N).L2sq (fun x => u x - v (cell P η x)) ≤
        meshError P n m N η * (P.ring n m N).energy u := by
  have hR := P.radius_pos
  let V := avgT P η (avgR P η (avgL η u))
  have hV : ∀ x, |V x| ≤ S := fun x =>
    avg_bound _ _ (fun _ => one_pos) (fun a => avg_bound _ _ (fun i => weight_pos hR i)
      (fun b => avg_bound _ _ (fun _ => one_pos) (fun c => hS _) _) _) _
  have hc : ∀ x y : Ring n m N, cell P η x = cell P η y → V x = V y := by
    rintro ⟨t,i,j⟩ ⟨t',i',j'⟩ h
    simp only [cell, Prod.mk.injEq] at h
    obtain ⟨h1,h2,h3⟩ := h
    calc V (t,i,j) = V (t,i',j') := by
          have hf : (fun a : ZMod N => avgR P η (avgL η u) (a,i,j)) =
              fun a => avgR P η (avgL η u) (a,i',j') := by
            funext a
            have hg : (fun b : Fin n => avgL η u (a,b,j)) = fun b => avgL η u (a,b,j') :=
              funext fun b => avg_eq (fun _ => 1) (lonBlock η m) _ h3
            change avg _ _ (fun b : Fin n => avgL η u (a,b,j)) i =
              avg _ _ (fun b : Fin n => avgL η u (a,b,j')) i'
            rw [hg]
            exact avg_eq _ (rowBlock P η n) _ h2
          change avg _ _ (fun a : ZMod N => avgR P η (avgL η u) (a,i,j)) t =
            avg _ _ (fun a : ZMod N => avgR P η (avgL η u) (a,i',j')) t
          rw [hf]
      _ = V (t',i',j') := avg_eq (fun _ => 1) (tickBlock P η N) _ h1
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS (0,⟨0,by omega⟩,0))
  refine ⟨fun z => if h : ∃ x : Ring n m N, cell P η x = z then V h.choose else 0, ?_, ?_⟩
  · intro z
    dsimp only
    split
    · exact hV _
    · simpa using hS0
  · have he : (fun x : Ring n m N => u x - (if h : ∃ y : Ring n m N, cell P η y = cell P η x then
        V h.choose else 0)) = (u - avgT P η u) + avgT P η (u - avgR P η u) +
        avgT P η (avgR P η (u - avgL η u)) := by
      funext x
      have h1 : ∃ y : Ring n m N, cell P η y = cell P η x := ⟨x,rfl⟩
      rw [dite_eq_left h1, hc _ _ h1.choose_spec, avgR_sub, avgT_sub, avgT_sub]
      simp only [Pi.add_apply, Pi.sub_apply, V]
      ring
    rw [he, size_l2]
    have hp : 0 ≤ P.dt N * longitude m := (mul_pos (P.dt_pos N) (longitude_pos m)).le
    refine (mul_le_mul_of_nonneg_left (size_three P _ _ _) hp).trans ?_
    have e1 := errorT P hη hn u
    have e2 := (mul_le_mul_of_nonneg_left (avgT_le P η (u - avgR P η u)) hp).trans
      (errorR P hη hn u)
    have e3 := (mul_le_mul_of_nonneg_left ((avgT_le P η (avgR P η (u - avgL η u))).trans
      (avgR_le P η _)) hp).trans (errorL P hη hn u)
    unfold meshError
    linarith

end Ordered.Charts.RingHeat
end
