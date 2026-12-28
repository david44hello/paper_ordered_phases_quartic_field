-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TimeWalk
public import Ordered.Proofs.TimeWalkMoment

@[expose] public section
noncomputable section

namespace Ordered.LineWalk

open Filter Topology Finset Real

/-! ## Lifting a finite cyclic row to the shortest representatives

All sums are densities relative to step mass ε. The lifted probability
has finite support. Its second moment is bounded uniformly in the number
of sites. Projecting from any multiple recovers exactly the smaller row.
-/

open TimeWalk

variable {N L : ℕ} [NeZero N] [NeZero L] {ε s : ℝ}

/-- The cyclic row read at integer offsets, repeated periodically. -/
def cyclic (N : ℕ) [NeZero N] (ε s : ℝ) (m : ℤ) : ℝ :=
  heat ε s (0 : ZMod N) (m : ZMod N)

/-- The same row, restricted to one centered system of representatives. -/
def lifted (N : ℕ) [NeZero N] (ε s : ℝ) (m : ℤ) : ℝ :=
  if (m : ZMod N).valMinAbs = m then cyclic N ε s m else 0

theorem lifted_at (ε s : ℝ) (t : ZMod N) :
    lifted N ε s t.valMinAbs = heat ε s 0 t := by
  simp [lifted, cyclic]

theorem cyclic_nonneg (N : ℕ) [NeZero N] (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    0 ≤ cyclic N ε s m := heat_nonneg he hs 0 _

theorem lifted_nonneg (N : ℕ) [NeZero N] (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    0 ≤ lifted N ε s m := by
  unfold lifted
  split
  · exact cyclic_nonneg N he hs m
  · exact le_rfl

theorem lifted_le (N : ℕ) [NeZero N] (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    lifted N ε s m ≤ cyclic N ε s m := by
  unfold lifted
  split
  · exact le_rfl
  · exact cyclic_nonneg N he hs m

/-- Change of variables on the finite support. -/
theorem lifted_sum (N : ℕ) [NeZero N] (ε s : ℝ) (f : ℤ → ℝ) :
    HasSum (fun m => lifted N ε s m * f m)
      (∑ t : ZMod N, heat ε s 0 t * f t.valMinAbs) := by
  apply (ZMod.injective_valMinAbs (n := N)).hasSum_iff ?_ |>.mp
  · simpa only [Function.comp_def, lifted_at] using!
      hasSum_fintype (fun t : ZMod N => heat ε s 0 t * f t.valMinAbs)
  · intro m hm
    have h : (m : ZMod N).valMinAbs ≠ m := fun e => hm ⟨_,e⟩
    simp [lifted,h]

theorem lifted_mass (hN : 2 ≤ N) (he : 0 < ε) (s : ℝ) :
    HasSum (lifted N ε s) ε⁻¹ := by
  have hh : ∑ t : ZMod N, heat ε s 0 t = ε⁻¹ := by
    have h := markov hN he s 0
    rw [← mul_sum] at h
    exact (eq_inv_of_mul_eq_one_right h)
  simpa only [mul_one, hh] using! lifted_sum N ε s (fun _ => 1)

theorem lifted_moment (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s) :
    Summable (fun k : ℤ => ((k:ℝ)*ε)^2 * lifted N ε s k) ∧
    ε * (∑' k : ℤ, ((k:ℝ)*ε)^2 * lifted N ε s k) ≤ 2*s := by
  let f (k : ℤ) := ((k:ℝ)*ε)^2
  have hh : HasSum (fun k => f k * lifted N ε s k)
      (∑ t : ZMod N, heat ε s 0 t * f t.valMinAbs) :=
    (lifted_sum N ε s f).congr_fun (fun k => mul_comm _ _)
  refine ⟨hh.summable,?_⟩
  change ε * (∑' k, f k * lifted N ε s k) ≤ _
  rw [hh.tsum_eq, mul_sum]
  refine le_trans (sum_le_sum (fun t _ => ?_)) (second_moment hN he hs 0)
  rw [circle_sq, sub_zero]
  unfold f
  exact le_of_eq (by ring)

def residue (N : ℕ) (m : ℤ) (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  if (k : ZMod N) = (m : ZMod N) then f k else 0

/-- Exact projection for every divisor. The target may have just one site. -/
theorem project (hL : 2 ≤ L) (he : 0 < ε) (h : N ∣ L) (s : ℝ) (m : ℤ) :
    HasSum (residue N m (lifted L ε s)) (cyclic N ε s m) := by
  let pr := ZMod.castHom h (ZMod N)
  have hu : Evolves ε (fun r i => heat ε r (pr i) (m : ZMod N)) := by
    intro r i
    simpa only [generator_apply, map_add, map_sub, map_one] using!
      heat_evolves ε (m : ZMod N) r (pr i)
  have hh := hu.repr hL he s 0
  rw [map_zero] at hh
  unfold cyclic
  rw [hh]
  let f (k : ℤ) := if (k : ZMod N) = (m : ZMod N) then (1:ℝ) else 0
  have hr : residue N m (lifted L ε s) = fun k => lifted L ε s k * f k := by
    ext k
    simp [residue,f,mul_ite]
  rw [hr]
  convert lifted_sum L ε s f using 1
  refine sum_congr rfl fun i _ => ?_
  have hp : (i.valMinAbs : ZMod N) = pr i := by
    rw [← map_intCast pr, ZMod.coe_valMinAbs]
  rw [heat_zero]
  unfold f
  rw [hp]
  split
  · field_simp
  · simp

theorem residue_le {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k) (N : ℕ) (m : ℤ) (k : ℤ) :
    residue N m f k ≤ f k := by
  unfold residue
  split
  · exact le_rfl
  · exact hf k

theorem residue_nonneg {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k) (N : ℕ) (m : ℤ) (k : ℤ) :
    0 ≤ residue N m f k := by
  unfold residue
  split
  · exact hf k
  · exact le_rfl

omit [NeZero N] in
theorem remote {m k : ℤ} (hm : 2 * m.natAbs ≤ N)
    (heq : (k:ZMod N) = (m:ZMod N)) (hne : k ≠ m) :
    (N:ℝ)^2 ≤ 4 * (k:ℝ)^2 := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
  have h₁ := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hne.symm)
  have h₂ := Int.natAbs_sub_le m k
  have h₃ : N ≤ 2 * k.natAbs := by omega
  have h₄ : (N:ℝ) ≤ 2 * |(k:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h₃
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) h₄ 2
  rw [mul_pow, sq_abs] at ht
  linarith

/-- All noncentral lifts in the congruence class have displacement
at least N/2. Apply the second moment in a common finite cover. -/
theorem compare {K : ℕ} [NeZero K] (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s)
    (m : ℤ) (hm : 2 * m.natAbs ≤ N) :
    cyclic N ε s m ≤ cyclic K ε s m + 8 * s / ((N:ℝ)^2 * ε^3) := by
  have hL : 2 ≤ N*K := hN.trans (Nat.le_mul_of_pos_right N (NeZero.pos K))
  let p := lifted (N*K) ε s
  let f (k : ℤ) := ((k:ℝ)*ε)^2 * p k
  have h₀ (k) : 0 ≤ p k := lifted_nonneg _ he hs _
  have h₁ := project hL he (dvd_mul_right N K) s m
  have h₂ := project hL he (dvd_mul_left K N) s m
  obtain ⟨hi,hb⟩ := lifted_moment hL he hs
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hpoint (k : ℤ) :
      residue N m p k - residue K m p k ≤ 4 / ((N:ℝ)^2 * ε^2) * f k := by
    have hf : 0 ≤ f k := mul_nonneg (sq_nonneg _) (h₀ k)
    by_cases hk : k = m
    · subst k
      simp only [residue, ↓reduceIte, sub_self]
      positivity
    by_cases hnk : (k : ZMod N) = (m : ZMod N)
    · refine (sub_le_self _ (residue_nonneg h₀ K m k)).trans ?_
      rw [residue, ite_eq_left hnk, show f k = _ from rfl, ← mul_assoc]
      apply le_mul_of_one_le_left (h₀ k)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (remote hm hnk hk) (sq_nonneg ε)]
    · rw [residue, ite_eq_right hnk]
      exact (sub_nonpos.mpr (residue_nonneg h₀ K m k)).trans (by positivity)
  have hle := hasSum_le hpoint (h₁.sub h₂) (hi.hasSum.mul_left (4 / ((N:ℝ)^2 * ε^2)))
  rw [← sub_le_iff_le_add']
  refine hle.trans ?_
  generalize ∑' k : ℤ, ((k:ℝ)*ε)^2 * lifted (N*K) ε s k = z at hb ⊢
  field_simp
  linarith

end Ordered.LineWalk
