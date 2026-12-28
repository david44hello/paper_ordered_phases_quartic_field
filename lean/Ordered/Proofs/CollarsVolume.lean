-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsDilation
public import Ordered.Proofs.CollarsCubes

/-! Section 21. Construct the flat comparison from the dilation
data and normalized cube limits. The three intermediate changes
of side use the common lattice prescription at each mesh. -/
@[expose] public section
noncomputable section
open Real Set Filter
namespace Ordered.Collars

structure CubeLimits (lam μ : ℝ) where
  P : ℝ → ℝ → ℝ
  h : ℝ → ℝ
  tri : ℝ → ℝ
  h_cont : ContinuousOn h (Ioi 0)
  tri_cont : ContinuousOn tri (Ioi 0)
  parameter : ∀ H : ℝ, 0 < H → ContinuousOn (P H) (Ioi 0)
  approximation : ∀ H : ℝ, 0 < H → ∀ p : ℝ, 0 < p → Approximation lam μ H p h tri P
  pos : 0 < lam
  cubes : ∀ a, ∀ ha : a ∈ ratios, ∀ H, ∀ hH : 2 ≤ H, ∀ n : ℕ, ∀ [NeZero n],
    CubesAt P pos μ ha hH n

variable {lam μ : ℝ}

def CubeLimits.lattices (F : CubeLimits lam μ) (z : Thermal.Geometry.Prediction)
    (d : ThermalInfo.Signed) : Lattices lam μ where
  P := F.P
  h := F.h
  tri := F.tri
  h_cont := F.h_cont
  tri_cont := F.tri_cont
  parameter := F.parameter
  approximation := F.approximation
  C := boxCost lam μ
  nonneg := le_max_left _ _
  rectangles a ha H hH n hn := by
    let _ : NeZero n := ⟨hn.ne'⟩
    exact (F.cubes a ha H hH n).rectangles z d

end Ordered.Collars
end
