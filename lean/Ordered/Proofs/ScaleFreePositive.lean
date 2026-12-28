-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSecond

/-! Strict positivity of the free resolvent by the graph energy identity. -/
@[expose] public section
noncomputable section
open scoped Classical
namespace Ordered.ScaleEvolution

namespace FreePositive

variable {I : Type} [Fintype I] (g : TruePair.Model I)

lemma column (x : I → ℝ) (i : I) :
    Modes.columnOp g i (fun k => ∑ j, g.C k j * x j) = x i := by
  let C := fun j k => g.C k j
  have hc (j) : Modes.columnOp g i (C j) = Bulk.Pair.delta i j := by
    rw [Modes.column_apply]
    exact g.free i j
  have he : (fun k => ∑ j, g.C k j * x j) = ∑ j, x j • C j := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,C]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [he,map_sum]
  simp only [map_smul,hc,smul_eq_mul,Bulk.Pair.delta,mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

lemma bond_energy (y : I → ℝ) :
    (∑ i, (∑ j, g.J i j * (y i-y j)) * y i) =
      (∑ i, ∑ j, g.J i j * (y i-y j)^2) / 2 := by
  simp only [Finset.sum_mul]
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g.sym j i]
  ring

end FreePositive

theorem FreePositive.positive {I : Type} [Fintype I] (g : TruePair.Model I) :
    ∀ x : I → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * g.C i j * x j := by
  intro x hx
  let y (i : I) := ∑ j, g.C i j * x j
  have he (i : I) : x i = g.w i * y i + ∑ j, g.J i j * (y i-y j) := by
    have hi : Modes.columnOp g i y = x i := FreePositive.column g x i
    rw [← hi,Modes.column_apply,add_mul,Finset.sum_mul]
    simp only [mul_sub,Finset.sum_sub_distrib,add_sub_assoc]
  have hy : y ≠ 0 := by
    intro h
    apply hx
    funext i
    simpa [h] using he i
  have hw : 0 < ∑ i, g.w i * y i ^ 2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    change y i ≠ 0 at hi
    exact Finset.sum_pos' (fun j _ => mul_nonneg (g.volume j).le (sq_nonneg _))
      ⟨i,Finset.mem_univ i,mul_pos (g.volume i) (sq_pos_of_ne_zero hi)⟩
  have hr (i : I) : (∑ j, x i * g.C i j * x j) =
      g.w i * y i ^ 2 + (∑ j, g.J i j * (y i-y j)) * y i := by
    calc
      _ = x i * y i := by simp only [y,Finset.mul_sum,mul_assoc]
      _ = _ := by rw [he i,add_mul,mul_assoc,pow_two]
  simp only [hr,Finset.sum_add_distrib,FreePositive.bond_energy]
  refine add_pos_of_pos_of_nonneg hw (div_nonneg ?_ (by norm_num))
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (g.bonds i j) (sq_nonneg _)

end Ordered.ScaleEvolution
end
