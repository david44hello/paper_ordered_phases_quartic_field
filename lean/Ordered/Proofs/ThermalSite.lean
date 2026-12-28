-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalMirrorBound
public import Ordered.Proofs.ThermalBoundary

/-! Reflection through a plane containing both fixed endpoints. The
mirror distance of a time t is twice its distance to the nearer plane.
This controls both boundary projections without a bond reflection. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.ThermalTrace
open Thermal

variable {I : Type} [Fintype I] [DecidableEq I] {N M : ℕ} [NeZero N]
    {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}

theorem two_planes (a : TimeAction N ε w lam L) (r : I → ℝ) (hN : N = 2*M)
    (j : Fin (M-1)) (i : I) :
    let t := TimeWalk.embedT N j
    (system a r).reflects (t,i) (-t,i) (fun z => (0,z)) ∧
    (system a r).reflects (t,i) (-t,i) (fun z => ((M:ZMod N),z)) := by
  cases M with
  | zero => exact Fin.elim0 j
  | succ m =>
    have hn : N = m+1+(m+1) := by omega
    have he : -TimeWalk.embedT N (M := m+1) j = (((m+1)+(j.rev.val+1):ℕ):ZMod N) := by
      rw [neg_eq_iff_add_eq_zero]
      unfold TimeWalk.embedT
      rw [← Nat.cast_add]
      have hj : j.rev.val = m - (j.val+1) := by
        change (Fin.rev (n := m) j).val = _
        rw [Fin.val_rev]
      rw [show j.val + 1 + (m + 1 + (j.rev.val+1)) = N by have := j.isLt; omega]
      exact ZMod.natCast_self N
    dsimp only
    rw [he]
    exact ⟨reflected a r hn j i Prod.fst measurable_fst (fun z => (0,z)) (fun _ _ => rfl),
      reflected a r hn j i Prod.snd measurable_snd (fun z => ((m+1:ℕ),z)) (fun _ _ => rfl)⟩

theorem separation (hN : N = 2*M) (j : Fin (M-1)) (he : 0 < ε) :
    let t := TimeWalk.embedT N j
    min (stripTime M ε j) ((M:ℝ)*ε - stripTime M ε j) ≤ TimeWalk.circle ε t (-t) := by
  let k := j.val+1
  have hk : k ≤ M := by unfold k; have := j.isLt; omega
  change min ((k:ℝ)*ε) ((M:ℝ)*ε - (k:ℝ)*ε) ≤
    TimeWalk.circle ε (k:ZMod N) (-(k:ZMod N))
  by_cases h : k+k ≤ M
  · rw [TimeWalk.circle_symm,TimeWalk.circle,sub_neg_eq_add,← Nat.cast_add,
      ZMod.valMinAbs_natCast_of_le_half (show k+k ≤ N/2 by omega),Int.natAbs_natCast]
    apply le_trans (min_le_left _ _)
    push_cast
    nlinarith [(Nat.cast_nonneg (α := ℝ) k)]
  · have hh : -(k:ZMod N) - (k:ZMod N) = (((N-(k+k)):ℕ):ZMod N) := by
      rw [Nat.cast_sub (show k+k ≤ N by omega),ZMod.natCast_self,Nat.cast_add k k]
      abel
    rw [TimeWalk.circle,hh,
      ZMod.valMinAbs_natCast_of_le_half (show N-(k+k) ≤ N/2 by omega),Int.natAbs_natCast,
      Nat.cast_sub (show k+k ≤ N by omega),Nat.cast_add k k]
    apply le_trans (min_le_right _ _)
    have ht : (N:ℝ) = 2*M := by exact_mod_cast hN
    rw [ht]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) he.le]

end Ordered.ThermalTrace

namespace Ordered.Thermal.Geometry
open ThermalTrace Skeleton

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
    {ε b : ℝ} {w : I → ℝ} {c : Uniform} (g : Geometry N ε b w c)

/-- The precise use of [Z] (A.4) with a single nonnegative source
on the strip, measured in counting coordinates on the two faces. -/
def zhao : Prop :=
  ∀ x : Strip.Site g.M I, g.periodic.predicts g.pinned (g.row x) x
    (fun i => (0,i)) (fun i => ((g.M:ZMod N),i))

theorem strip (hz : g.zhao) (x : Strip.Site g.M I) :
    g.reference N c.v 1 (g.row x) (g.row x) - g.pinned.entry x x ≤
      2 * (c.C_free + 1) / g.depth x := by
  let a : TimeAction N ε w g.lam g.space.lap :=
    ⟨g.hN,g.step,g.space.heat.hw,g.pos,g.space.heat.hLx⟩
  have hr := two_planes a g.start g.even x.1 x.2
  have hd := g.range x
  have he : g.depth x ≤ TimeWalk.circle ε (g.row x).1 (-(g.row x).1) := by
    unfold depth
    rw [g.time_eq]
    exact separation g.even x.1 g.step
  have hu := g.off (g.row x) (-(g.row x).1,x.2) hd.1 he hd.2
  rw [← g.periodic_eq,mul_div_assoc]
  exact g.periodic.loss g.pinned (hz x) hr.1 hr.2 hu hu

def dataOfPlanes (hz : g.zhao) : GraphData N ε b w c := g.assembled (g.strip hz)

end Ordered.Thermal.Geometry
end
