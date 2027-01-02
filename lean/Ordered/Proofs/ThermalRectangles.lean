-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalBoxMass

/-! Rectangular trace data for the two homogeneous profiles in
Section 21. Both sizes have the same coefficient and bare mass. -/
@[expose] public section
noncomputable section
open Real Set
namespace Ordered.Thermal.Box

structure Witness (P : Box) (n m : ℕ) (Z Z' cost : ℝ) where
  lo : ℝ
  hi : ℝ
  D : ℝ
  k : ℝ
  d : ℝ
  pos : 0 < lo
  range : k ∈ Icc lo hi
  residual : |d| ≤ D
  short : P.M ≤ m+1
  prediction : Geometry.Prediction
  signed : ThermalInfo.Signed
  bound : (budget lo hi (tolerance hi D)).cost * P.area ≤ cost
  first : Z = (P.profile pos range residual).Z m
  second : Z' = (P.profile pos range residual).Z (ThermalTrace.Action.index m (n-1))

theorem Witness.loss {P : Box} {n m : ℕ} {Z Z' cost : ℝ} (W : Witness P n m Z Z' cost) (hn : 0 < n) :
    log Z - log Z' / n ∈ Icc 0 cost := by
  obtain ⟨lo,hi,D,k,d,hp,hk,hr,hm,hz,hd,hb,rfl,rfl⟩ := W
  have hx := (P.profile hp hk hr).loss hz hd hm hn
  exact ⟨hx.1,hx.2.trans hb⟩

end Ordered.Thermal.Box
end
