-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionResolvent
public import Ordered.Proofs.TruePair
public import Ordered.Proofs.PhysicalSpinGaussian

/-! Identification of the action in weighted coordinates with the
counting-measure log weight, up to a field-independent constant. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open TruePair Bulk LatticeGibbs.Quartic
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

namespace Modes

variable {M : Modes (I → ℝ) I} {g : TruePair.Model I}

def precision (M : Modes (I → ℝ) I) (y : I → ℝ) (j : I) := M.mass j * y j

lemma synth_inverse (ho : M.Orthonormal g.w) (hC : M.kernel 0 = g.C)
    (y : I → ℝ) (i : I) :
    smear g.w (g.C i) (M.synth (M.precision y)) = M.synth y i := by
  rw [← hC,M.smear_synth, ← M.synth_row 0 i]
  change _ = (∑ l, y l • M.b l) i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : smear g.w (M.synth (M.rowCoord 0 i)) (M.b k) = M.rowCoord 0 i k := by
    rw [← M.project ho (M.rowCoord 0 i) k]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  simp only [precision,rowCoord,r,add_zero,Pi.smul_apply,smul_eq_mul]
  field_simp [(M.pos k).ne']

lemma column_synth (ho : M.Orthonormal g.w) (hC : M.kernel 0 = g.C)
    (y : I → ℝ) (i : I) :
    columnOp g i (M.synth y) = g.w i * M.synth (M.precision y) i := by
  let x := M.synth (M.precision y)
  let C := fun i j => g.C j i
  have hc (j) : columnOp g i (C j) = Pair.delta i j := by
    rw [column_apply]
    exact g.free i j
  have he : M.synth y = ∑ j, (g.w j * x j) • C j := by
    funext k
    rw [Finset.sum_apply,← synth_inverse ho hC]
    refine Finset.sum_congr rfl fun j _ => ?_
    change g.w j * g.C k j * x j = g.w j * x j * g.C k j
    ring
  rw [he,map_sum]
  simp only [map_smul,hc,smul_eq_mul,Pair.delta,mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem energy (ho : M.Orthonormal g.w) (hC : M.kernel 0 = g.C) (y : I → ℝ) :
    PhysicalSpin.Noise.energy M.mass y =
      (1/2:ℝ) * ∑ i, M.synth y i * columnOp g i (M.synth y) := by
  have he : (∑ i, M.synth y i * columnOp g i (M.synth y)) =
      smear g.w (M.synth y) (M.synth (M.precision y)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [column_synth ho hC]
    ring
  rw [he,M.smear_synth,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : smear g.w (M.synth y) (M.b k) = y k := by
    rw [← M.project ho y k]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h,precision]; ring

end Modes

namespace ReferenceGraph
variable {d : ℝ} (a : TruePair.Reference.Data I d)

def constantTerm :=
  ∑ i, a.ref.w i * (3 * a.ref.lam i * a.ref.C i i ^ 2 -
    Action.totalB a.ref i * a.ref.C i i)

lemma totalB (i : I) :
    Action.totalB a.ref i = a.ref.b i +
      48 * a.ref.lam i * Scale.single a.ref.w (fun j => a.ref.lam j * a.ref.C i j ^ 3) := by
  unfold Action.totalB Scale.single
  rw [Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  unfold Scale.Graph.wCoeff
  ring

theorem site_log (x : I → ℝ) :
    logWeight a.J 0 a.r a.l x =
      -(1/2:ℝ) * (∑ i, x i * Modes.columnOp a.model i x) -
      ((Action.sites a.ref).U x + (Action.sites a.ref).W x) + constantTerm a := by
  unfold Action.sites
  rw [Action.terminal_sum]
  unfold logWeight constantTerm
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Modes.column_apply,a.quadratic,a.quartic,totalB]
  simp only [bare,TruePair.Reference.Data.model, Scale.wick, Bool.false_eq_true,
    ite_false,ite_true,Pi.zero_apply,ContinuousLinearMap.proj_apply]
  have hj : (∑ j, (1/2:ℝ)*(a.J i j * x i * x j)) =
      (1/2:ℝ) * x i * ∑ j, a.J i j * x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hj]
  ring

lemma combined {M : Modes (I → ℝ) I} (ho : M.Orthonormal a.model.w)
    (hC : M.kernel 0 = a.model.C) (y : I → ℝ) :
    -PhysicalSpin.Noise.energy M.mass y -
      ((Action.sites a.ref).U (M.synth y) + (Action.sites a.ref).W (M.synth y)) =
    logWeight a.J 0 a.r a.l (M.synth y) - constantTerm a := by
  rw [Modes.energy ho hC,site_log]
  ring

end ReferenceGraph
end Ordered.ScaleEvolution
end
