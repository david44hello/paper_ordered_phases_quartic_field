-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsSize
public import Ordered.Proofs.ThermalBoxRotate

/-! Section 21. The three pressure comparisons at a fixed lattice
spacing have identical mass subtractions and identical scalar
terms per volume. The intermediate sizes are evaluated directly. -/
@[expose] public section
noncomputable section
open Real Set
namespace Ordered.Collars
open Thermal

structure PairGas (lo hi D : ℝ) where
  k : ℝ
  d : ℝ
  base : ℝ
  origin : ℝ
  pos : 0 < lo
  test : k ∈ Icc lo hi
  unit : base ∈ Icc lo hi
  test_d : |d| ≤ D
  unit_d : |origin| ≤ D

namespace PairGas

variable {lo hi D : ℝ} (F : PairGas lo hi D)

def charge (lo hi D : ℝ) :=
  max 0 (Box.budget lo hi (Box.tolerance hi D)).cost

def value (N M L : ℕ) [NeZero N] [NeZero M] [NeZero L] (ε s : ℝ) :=
  (log (Box.partition N M L ε F.k F.d) - log (Box.partition N M L ε F.base F.origin)) /
    (((M:ℝ)*ε)*(L*ε)*(N*ε)) + s

theorem rotate (N M L : ℕ) [NeZero N] [NeZero M] [NeZero L] (ε s : ℝ) :
    F.value N M L ε s = F.value M L N ε s := by
  rw [value,value,Box.partition_rotate N M L,Box.partition_rotate N M L]
  ring_nf

variable {n N : ℕ} [NeZero n] [NeZero N] {H : ℝ} {m : ℕ}

theorem witness (P : Box) (hm : P.M ≤ m+1) (he : N = 2*(m+1))
    (z : Geometry.Prediction) (t : ThermalInfo.Signed)
    {k d : ℝ} (hl : 0 < lo) (hk : k ∈ Icc lo hi) (hd : |d| ≤ D) :
    Nonempty (Box.Witness P n m (Box.partition N P.X P.Y P.ε k d)
      (Box.partition (n*N) P.X P.Y P.ε k d) (charge lo hi D * P.area)) := by
  have hn : 0 < n := NeZero.pos n
  have he' : n*N = 2*(ThermalTrace.Action.index m (n-1) + 1) := by
    have h : n = n-1+1 := (Nat.sub_add_cancel hn).symm
    rw [he]
    conv_lhs => rw [h]
    unfold ThermalTrace.Action.index
    ring
  exact ⟨⟨lo,hi,D,k,d,hl,hk,hd,hm,z,t,
    mul_le_mul_of_nonneg_right (le_max_right _ _) P.positive.le,
    (P.profile_partition hl hk hd he).symm,(P.profile_partition hl hk hd he').symm⟩⟩

theorem change (P : Box) (hm : P.M ≤ m+1) (he : N = 2*(m+1)) (hH : H = N*P.ε)
    (z : Geometry.Prediction) (t : ThermalInfo.Signed) (s : ℝ) :
    Nonempty (Rectangle n H (charge lo hi D)
      (F.value N P.X P.Y P.ε s) (F.value (n*N) P.X P.Y P.ε s)) := by
  obtain ⟨A⟩ := witness (n := n) P hm he z t F.pos F.test F.test_d
  obtain ⟨B⟩ := witness (n := n) P hm he z t F.pos F.unit F.unit_d
  refine ⟨⟨P,m,by rw [← he,hH],P.area,rfl,_,_,_,_,s,A,B,?_,?_⟩⟩
  · rw [hH]; rfl
  · rw [hH,value,Nat.cast_mul,mul_assoc (n:ℝ)]
    rfl

end PairGas
end Ordered.Collars
end
