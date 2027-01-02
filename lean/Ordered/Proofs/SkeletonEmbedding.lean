-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonDelete
public import Ordered.Proofs.SkeletonInputs

/-!
# The Dirichlet strip is an induced subgraph of the period

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

namespace Strip

variable {I : Type} [Fintype I] [DecidableEq I]
    {M N : ℕ} [NeZero N] {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}

/-- Interior time labels start at one, so the two deleted planes
are labelled 0 and M. -/
def label (N : ℕ) (i : Fin (M-1)) : ZMod N := ((i.val+1:ℕ) : ZMod N)

omit [NeZero N] in
theorem label_injective (hM : 2 ≤ M) (hn : N = 2*M) :
    Function.Injective (label (M := M) N) := by
  intro i j he
  have hh := congrArg ZMod.val he
  rw [label,label,ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hh
  ext; omega

def embed (I : Type) (hM : 2 ≤ M) (hn : N = 2*M) : Site M I ↪ ZMod N × I where
  toFun x := (label N x.1,x.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have ht : (label N i,x) = (label N j,y) := he
    simp only [Prod.mk.injEq] at ht
    exact Prod.ext (label_injective hM hn ht.1) ht.2

omit [NeZero N] in
theorem step_iff (hM : 2 ≤ M) (hn : N = 2*M) (i j : Fin (M-1)) :
    label N j = label N i + 1 ↔ i.val+1 = j.val := by
  rw [label,label,← Nat.cast_succ]
  constructor
  · intro he
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hh
    omega
  · intro he
    congr 1
    omega

theorem pinned_time (hM : 2 ≤ M) (hn : N = 2*M) (i j : Fin (M-1)) :
    timeLapMat N ε (label N i) (label N j) = time ε i j := by
  have hm : label N j = label N i - 1 ↔ j.val+1 = i.val := by
    rw [eq_sub_iff_add_eq,eq_comm]
    exact step_iff hM hn j i
  simp only [timeLapMat,time,(label_injective hM hn).eq_iff,hm,step_iff hM hn,sub_add_eq_sub_sub]

omit [Fintype I] in
theorem pinned_lap (hM : 2 ≤ M) (hn : N = 2*M) :
    (fun x y => prodLapMat N ε L (embed I hM hn x) (embed I hM hn y)) =
       lap M ε L := by
  funext x y
  change prodLapMat N ε L (label N x.1,x.2) (label N y.1,y.2) = _
  simp only [prodLapMat,lap,
    (label_injective hM hn).eq_iff,pinned_time hM hn]

theorem deletion (hM : 2 ≤ M) (hn : N = 2*M) (he : 0 < ε)
    (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hl : ∀ i, 0 < lam i)
    (r : I → ℝ) (x y : Site M I) :
    G M ε w L r lam x y ≤
      pair (prodWeight N ε w) (prodLapMat N ε L) (fun z => r z.2) (fun z => lam z.2)
        (label N x.1,x.2) (label N y.1,y.2) := by
  have H := pinning (prodWeight_pos (N := N) he hw)
    (prodLapMat_is_GraphLaplacian (by omega) hL)
    (l := fun z => lam z.2) (fun z => hl z.2) (fun z => r z.2)
    (embed I hM hn) x y
  rw [pinned_lap hM hn] at H
  exact H

variable {q : ℝ → ZMod N → ZMod N → ℝ} {p : ℝ → I → I → ℝ}

omit [DecidableEq I] in
theorem stationary (w lam : I → ℝ) (p : ℝ → I → I → ℝ) (v ε : ℝ)
    (h : ∀ s ≥ 0, ∀ t u, q s t u = q s 0 (u-t)) (t : ZMod N) (i : I) :
    prodRefBareMass N ε w lam q p v (t,i) = prodRefBareMass N ε w lam q p v (0,i) := by
  have hc (u t : ZMod N) (i j : I) :
      freeResolvent (prodHeat q p) v (t,i) (u,j) =
      freeResolvent (prodHeat q p) v (0,i) (u-t,j) := by
    unfold freeResolvent prodHeat
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [h s hs.out.le t u,h s hs.out.le 0 (u-t),sub_zero]
  unfold prodRefBareMass refBareMass prodWeight
  dsimp only
  rw [hc t t i i,sub_self]
  congr 3
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_bij (fun u _ => u-t) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => sub_left_injective h)
    (fun u _ => ⟨u+t,Finset.mem_univ _,add_sub_cancel_right u t⟩) ?_
  intro u _
  exact Finset.sum_congr rfl fun j _ => by rw [hc u t i j]

/-- The order comparison used at period b, with the same mass as in
Product.reference at t=1. -/
theorem le_reference (hM : 2 ≤ M) (hn : N = 2*M) (he : 0 < ε)
    (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hl : ∀ i, 0 < lam i)
    (h : ∀ s ≥ 0, ∀ t u, q s t u = q s 0 (u-t)) (p : ℝ → I → I → ℝ)
    (v : ℝ) (x y : Site M I) :
    G M ε w L (fun i => prodRefBareMass N ε w lam q p v (0,i)) lam x y ≤
      Product.reference N ε w lam L q p v 1 (label N x.1,x.2) (label N y.1,y.2) := by
  rw [Product.one]
  have hm : prodRefBareMass N ε w lam q p v =
      (fun z : ZMod N × I => prodRefBareMass N ε w lam q p v (0,z.2)) :=
    funext fun z => stationary w lam p v ε h z.1 z.2
  exact (deletion hM hn he hw hL hl _ x y).trans_eq
    (by rw [← hm])

end Strip
end Ordered.Skeleton
