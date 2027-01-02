-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalLong
public import Ordered.Proofs.ThermalSpatial

/-! Section 21. The spatial heat budget of the transverse rectangle
is independent of the lengths of both circles. -/
@[expose] public section
noncomputable section
open Real
namespace Ordered.Thermal.Spatial

variable {N M : ℕ} [NeZero N] [NeZero M] {ε : ℝ}

theorem inv_square {s : ℝ} (hs : 0 < s) : ((√s)⁻¹)^2 = s⁻¹ := by
  rw [inv_pow,sq_sqrt hs.le]

theorem circle (hn : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ (N:ℝ)*ε) :
    SpatialGraphHeat (fun _ : ZMod N => ε) (timeLapMat N ε) (TimeWalk.heat ε) 32 := by
  have h := Varying.long_heat hn he hp
  refine ⟨fun _ => he,timeLapMat_is_GraphLaplacian hn,by norm_num,
    h.p_zero,h.nonneg,h.symm,h.markov,h.semi,h.hasDeriv,?_⟩
  intro s hs x y
  refine (h.diag_bound s hs x y).trans ?_
  nlinarith [inv_square hs,sq_nonneg ((√s)⁻¹ - 1),inv_pos.mpr hs]

def rectangle (hn : 2 ≤ N) (hm : 2 ≤ M) (he : 0 < ε)
    (hp : 1 ≤ (N:ℝ)*ε) (hq : 1 ≤ (M:ℝ)*ε) :
    Spatial (prodWeight N ε (fun _ : ZMod M => ε)) 512 := by
  have a := Varying.long_heat hn he hp
  have b := Varying.long_heat hm he hq
  have h := prodHeat_is_MarkovHeatSemigroup a (circle hm he hq)
  refine ⟨_,_,h.hω,h.hL,by norm_num,h.p_zero,h.nonneg,h.symm,h.markov,h.semi,h.hasDeriv,?_⟩
  intro s hs x y
  refine (mul_le_mul (a.diag_bound s hs x.1 y.1) (b.diag_bound s hs x.2 y.2)
    (b.nonneg _ hs.le _ _) (by positivity)).trans ?_
  nlinarith [inv_square hs,sq_nonneg ((√s)⁻¹ - 1)]

theorem rectangle_area (N M : ℕ) [NeZero N] [NeZero M] (ε : ℝ) :
    (∑ j, prodWeight N ε (fun _ : ZMod M => ε) j) = ((N:ℝ)*ε)*(M*ε) := by
  rw [prodWeight_total]
  simp [ZMod.card,mul_assoc]

end Ordered.Thermal.Spatial
end
