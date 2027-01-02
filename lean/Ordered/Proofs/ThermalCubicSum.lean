-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalCubicError

/-! Section 21. The central-cell reindexing is a true bijection,
also for an even side where a tie has to be broken. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace Ordered.Thermal.Rectangular
open Varying Ordered.LineWalk Ordered.FiniteParts

variable {N M L : ℕ} [NeZero N] [NeZero M] [NeZero L] {ε : ℝ}

theorem axis_unique (z : ℤ) : ∃! p : ZMod N × ℤ, axis p.1 p.2 = z := by
  let x : ZMod N := z
  have h : ((x.valMinAbs:ℤ) : ZMod N) = (z : ZMod N) := ZMod.coe_valMinAbs x
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.valMinAbs z N).mp h
  refine ⟨(x,j),?_,?_⟩
  · change x.valMinAbs + j*N = z
    linarith
  · rintro ⟨y,k⟩ he
    change y.valMinAbs + k*N = z at he
    have hy : y = x := by
      have hk := congrArg (fun t : ℤ => (t:ZMod N)) he
      simpa [x,ZMod.coe_valMinAbs] using hk
    subst y
    have hh : k = j := mul_right_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N)) (by
      linarith : k*(N:ℤ) = j*N)
    rw [hh]

def points (N M L : ℕ) [NeZero N] [NeZero M] [NeZero L] :
    Cell N M L × Triple ≃ Triple := by
  refine Equiv.ofBijective (fun v => lift v.1 v.2) ((Function.bijective_iff_existsUnique _).mpr ?_)
  rintro ⟨x,y,z⟩
  obtain ⟨⟨a,i⟩,ha,hia⟩ := axis_unique (N := N) x
  obtain ⟨⟨b,j⟩,hb,hib⟩ := axis_unique (N := M) y
  obtain ⟨⟨c,k⟩,hc,hic⟩ := axis_unique (N := L) z
  refine ⟨((a,b,c),i,j,k),Prod.ext ha (Prod.ext hb hc),?_⟩
  rintro ⟨⟨d,e,f⟩,r,s,t⟩ he
  change (axis d r,axis e s,axis f t) = (x,y,z) at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hia (d,r) he.1)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hib (e,s) he.2.1)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hic (f,t) he.2.2)
  rfl

def row (ε : ℝ) (x : Cell N M L) := ∑' j, green ε (lift x j)^3

namespace Shape
variable (P : Shape N M L ε)
include P

theorem row_sum : HasSum (fun v => green ε v ^ 3)
    (∑ x : Cell N M L, row ε x) := by
  let f (p : Cell N M L × Triple) := green ε (lift p.1 p.2)^3
  have h (x : Cell N M L) : Summable (fun j => f (x,j)) :=
    (cube_tsum_sub_tsum_cube_le 0 (fun _ => green_nn P.step _) (P.sum_green x).summable).1
  have hs : Summable f :=
    (summable_prod_of_nonneg (fun _ => pow_nonneg (green_nn P.step _) 3)).mpr
      ⟨h,(hasSum_fintype _).summable⟩
  rw [← (points N M L).hasSum_iff]
  change HasSum f _
  exact (hs.tsum_prod.trans (tsum_fintype _)) ▸ hs.hasSum

theorem row_error (x : Cell N M L) :
    |periodic ε x ^ 3 - row ε x| ≤ 3 * bound * periodic ε x ^ 2 := by
  let a (i : Triple) := green ε (lift x i)
  have hs : HasSum a (periodic ε x) := P.sum_green x
  have hn (i) : 0 ≤ a i := green_nn P.step _
  obtain ⟨h3,_,hg⟩ := cube_tsum_sub_tsum_cube_le 0 hn hs.summable
  have h₀ : HasSum (fun i => if i = 0 then 0 else a i) (periodic ε x - a 0) := by
    apply (hs.sub (hasSum_ite_eq (0:Triple) (a 0))).congr_fun
    intro i
    by_cases hi : i = 0 <;> simp [hi]
  have le : row ε x ≤ periodic ε x ^ 3 := by
    calc
      _ ≤ ∑' j, a j * periodic ε x ^ 2 := by
        apply h3.tsum_le_tsum _ (hs.summable.mul_right _)
        intro j
        have hj := le_hasSum hs j (fun i _ => hn i)
        rw [show a j ^ 3 = a j * a j ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn _) hj _) (hn _)
      _ = _ := by rw [tsum_mul_right,hs.tsum_eq]; ring
  rw [abs_of_nonneg (sub_nonneg.mpr le)]
  rw [hs.tsum_eq,h₀.tsum_eq] at hg
  exact hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_le.mp (P.central x)).2 (by norm_num)) (sq_nonneg _))

end Shape
end Ordered.Thermal.Rectangular
end
