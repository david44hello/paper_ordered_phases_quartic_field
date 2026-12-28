-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalExpansion
public import Ordered.Proofs.ThermalCubicSum
public import Ordered.Proofs.ThermalTorus

/-! The finite graph used to compare two rectangular pressures in
Section 21. The target mass only has to lie within a fixed distance
of the one-mass periodic reference over the short period. -/
@[expose] public section
noncomputable section
open Real Set
namespace Ordered.Thermal

structure Box where
  X : ℕ
  Y : ℕ
  M : ℕ
  ε : ℝ
  nx : 2 ≤ X
  ny : 2 ≤ Y
  nm : 2 ≤ M
  step : 0 < ε
  x : 1 ≤ (X:ℝ)*ε
  y : 1 ≤ (Y:ℝ)*ε
  range : ((2*M:ℕ):ℝ)*ε ∈ Icc 1 2

namespace Box
variable (P : Box)

instance : NeZero P.X := ⟨by have := P.nx; omega⟩
instance : NeZero P.Y := ⟨by have := P.ny; omega⟩
instance : NeZero P.M := ⟨by have := P.nm; omega⟩

abbrev I := ZMod P.X × ZMod P.Y
def w := prodWeight P.X P.ε (fun _ : ZMod P.Y => P.ε)
def area := ((P.X:ℝ)*P.ε)*(P.Y*P.ε)
def length := ((2*P.M:ℕ):ℝ)*P.ε
def space : Spatial P.w 512 := Spatial.rectangle P.nx P.ny P.step P.x P.y

theorem total : ∑ i, P.w i = P.area := Spatial.rectangle_area P.X P.Y P.ε
theorem positive : 0 < P.area := mul_pos (zero_lt_one.trans_le P.x) (zero_lt_one.trans_le P.y)

def reference (k : ℝ) (i : P.I) :=
  prodRefBareMass (2*P.M) P.ε P.w (fun _ => k) (TimeWalk.heat (N := 2*P.M) P.ε)
    P.space.kernel 1 (0,i)

def budget (lo hi D : ℝ) : Uniform := ⟨16,512,lo,hi,Skeleton.cost hi,1,D⟩

structure Coeff (lo hi D : ℝ) where
  k : ℝ
  r : ℝ
  pos : 0 < lo
  range : k ∈ Icc lo hi
  mass : ∀ i, |r - P.reference k i| ≤ D

variable {P} {lo hi D : ℝ}

def Coeff.geometry (q : P.Coeff lo hi D) :
    Geometry (2*P.M) P.ε P.length P.w (budget lo hi D) where
  M := P.M
  hM := P.nm
  even := rfl
  lam := fun _ => q.k
  r := fun _ => q.r
  space := P.space
  step := P.step
  base := P.range
  period := rfl
  constant := le_rfl
  hlam_min_pos := q.pos
  hlam_lo _ := q.range.1
  hlam_hi _ := q.range.2
  cap := q.pos.le.trans (q.range.1.trans q.range.2)
  budget := le_rfl
  hv₀ := le_rfl
  hr_diff := q.mass

def Coeff.Z (q : P.Coeff lo hi D) (m : ℕ) := q.geometry.axial.trace m

theorem Coeff.loss (q : P.Coeff lo hi D) (z : Geometry.Prediction) (d : ThermalInfo.Signed)
    {m : ℕ} (hm : P.M ≤ m+1) {n : ℕ} (hn : 0 < n) :
    log (q.Z m) - log (q.Z (ThermalTrace.Action.index m (n-1))) / n ∈
      Icc 0 ((budget lo hi D).cost * P.area) := by
  have h := q.geometry.multiple z d hm (n-1)
  rw [P.total,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel] at h
  exact h

end Box
end Ordered.Thermal
end
