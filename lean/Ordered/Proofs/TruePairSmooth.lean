-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairDisplacement
public import Ordered.Proofs.TruePairResolvent

/-! Free resolvent calculus in the weighted graph. The second-power rows
and the resolvent increment suffice for both families of signed smears. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
variable {I : Type} [Fintype I] {g : Model I} {p : Heat g} {s a u M : ℝ}

theorem assoc (w : I → ℝ) (F G H : Kernel I) (i j : I) :
    comp w (comp w F G) H i j = comp w F (comp w G H) i j := by
  simp only [comp,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem row_comp (w : I → ℝ) (F G : Kernel I) (i : I) :
    row w (comp w F G i) = ∑ k, w k * F i k * row w (G k) := by
  simp only [row,comp,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem diff_comp (w : I → ℝ) (H T : Kernel I) (i j : I) :
    diff w H (comp w T T) i j = comp w (diff w H T) T i j := by
  rw [diff,← assoc]
  simp only [comp,diff,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem abs_comp (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (T H : Kernel I) (i : I) :
    absRow w (comp w T H i) ≤ ∑ k, w k * |T i k| * absRow w (H k) := by
  unfold absRow comp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j => w k * |T i k| * (w j * |H k j|))]
  refine Finset.sum_le_sum fun j _ =>
    (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (hw j)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hw k)]
  ring

theorem abs_diff_sum {F G : Kernel I} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (H : Kernel I) (c d : ℝ) (i : I) :
    absRow w (diff w H (fun j k => c * F j k - d * G j k) i) ≤
      |c| * absRow w (diff w H F i) + |d| * absRow w (diff w H G i) := by
  rw [absRow,absRow,absRow,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : diff w H (fun j k => c * F j k - d * G j k) i j =
      c * diff w H F i j - d * diff w H G i j := by
    simp only [diff,comp,mul_sub,Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (w _ * H _ _) c,mul_left_comm (w _ * H _ _) d,← Finset.mul_sum]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (hw j)).trans_eq ?_
  rw [abs_mul,abs_mul]; ring

namespace Path
variable (b : Path g)

def sqC (s : ℝ) := comp g.w (b.C s) (b.C s)
def major (s : ℝ) : Kernel I := fun i j => s * b.C s i j + s^2 * b.sqC s i j

theorem sq_pos (hs : 1 ≤ s) (i j : I) : 0 ≤ b.sqC s i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg
    (mul_nonneg (g.volume k).le (b.cpos hs i k)) (b.cpos hs k j)

theorem sq_row (hs : 1 ≤ s) (i : I) :
    s * row g.w (b.sqC s i) ≤ row g.w (b.C s i) := by
  rw [sqC,row_comp,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (mul_nonneg (g.volume k).le (b.cpos hs i k)) (b.c_small hs k)

theorem major_pos (hs : 1 ≤ s) (i j : I) : 0 ≤ b.major s i j :=
  add_nonneg (mul_nonneg (by linarith) (b.cpos hs i j)) (mul_nonneg (sq_nonneg _) (b.sq_pos hs i j))

theorem major_row (hs : 1 ≤ s) (i : I) : row g.w (b.major s i) ≤ 2 := by
  have h := b.c_small hs i
  have h' := mul_le_mul_of_nonneg_left (b.sq_row hs i) (by linarith : 0 ≤ s)
  unfold row at *
  simp only [major,mul_add,mul_left_comm (g.w _) s,mul_left_comm (g.w _) (s^2),
    Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [h,h']

theorem sq_disp (h : HeatEquation p) (hs : 1 ≤ s) (hu : 0 < u) (i : I) :
    s * absRow g.w (diff g.w (p.H u) (b.sqC s) i) ≤ 2*u := by
  have hs0 : 0 ≤ s := by linarith
  have he : diff g.w (p.H u) (b.sqC s) =
      comp g.w (diff g.w (p.H u) (b.C s)) (b.C s) :=
    funext fun i => funext fun j => diff_comp _ _ _ _ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_comp _ (fun i => (g.volume i).le) _ _ i) hs0).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (b.displacement h hs hu i)
  refine Finset.sum_le_sum fun k _ => ?_
  have hh : absRow g.w (b.C s k) = row g.w (b.C s k) := by
    simp only [absRow,row,abs_of_nonneg (b.cpos hs _ _)]
  rw [hh,mul_left_comm]
  exact mul_le_of_le_one_right (mul_nonneg (g.volume k).le (abs_nonneg _)) (b.c_small hs k)

/-- (sc:rows), mass-one increment and squared resolvent row. -/
structure Regular (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  change : ∀ s ≥ 1, ∀ i j, g.C i j - b.C s i j ≤ M * Real.sqrt s
  square : ∀ s ≥ 1, ∀ i, TruePair.square g.w (b.C s i) ≤ M / Real.sqrt s

variable {b}

theorem mixed_id (b : Path g) (hs : 1 ≤ s) (i j : I) :
    s * comp g.w (b.C s) g.C i j = g.C i j - b.C s i j := by
  have h := Model.resolvent_diff (g := g) (v := 1+s) (b.solves s hs) j i
  rw [g.symmetric j i,b.sym s hs j i,add_sub_cancel_left] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [g.symmetric j k,b.sym s hs k i]
  ring

theorem Regular.energy (h : b.Regular M) (hs : 1 ≤ s) (i j : I) :
    comp g.w (b.major s) g.C i j ≤ 2 * (M * Real.sqrt s) := by
  have he : comp g.w (b.major s) g.C i j =
      s * comp g.w (b.C s) g.C i j + s^2 * comp g.w (b.sqC s) g.C i j := by
    simp only [comp,major,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,sqC,assoc,b.mixed_id hs,two_mul]
  refine add_le_add (h.change s hs i j) (le_trans ?_
    (mul_le_of_le_one_left (mul_nonneg h.nonneg (Real.sqrt_nonneg _)) (b.c_small hs i)))
  rw [comp,Finset.mul_sum,row,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hh := (b.mixed_id hs k j).le.trans (h.change s hs k j)
  have hp := g.volume k
  have hp' := b.cpos hs i k
  have hs0 : 0 ≤ s := by linarith
  linear_combination s * g.w k * b.C s i k * hh

end Path
end Block
end Ordered.TruePair
end
