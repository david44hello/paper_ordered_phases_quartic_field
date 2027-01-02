-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxRotation
public import Ordered.Proofs.Pressure

/-! Sections 22–23. Assemble the annular operator from normalized free
slices and ordinary midpoint weights. All angles and all subdivisions
use one slice and one energy profile. The inputs do not include tests
on imaginary shifts or invariance of the limiting operator. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings

structure ProcessLoop (R : ℝ) (D : Traces) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  ι : Type
  E : Type
  [ng : NormedAddCommGroup E]
  [ip : InnerProductSpace ℂ E]
  [fd : FiniteDimensional ℂ E]
  P : Rings E
  radius : P.radius = R
  S : Slice P μ ι
  e : OrthonormalBasis (Index E) ℂ E
  hr : S.Realizes e
  energy : ℝ → Energy S
  U : ℝ → ℝ → Op μ
  diag : ∀ a ∈ Icc 0 (halfTime R), U a a = 1
  split : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ halfTime R → U a b * U b c = U a c
  segments : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R → ConstantSegments D R a b (U a b)
  process : ∀ a b, 0 ≤ a → ∀ h : a < b, b ≤ halfTime R →
    ∀ i, Mesh.Paths energy a (sub_pos.mpr h) i
  converge : ∀ a b, 0 ≤ a → ∀ h : a < b, b ≤ halfTime R →
    Tendsto (Mesh.product energy a (sub_pos.mpr h)) atTop (𝓝 (U a b))
  left : Pair (H μ) (H μ)
  right : Pair (H μ) (H μ)
  left_kernel : CollarKernel (U 0 (leftCut R)) left
  right_kernel : CollarKernel (U (rightCut R) (halfTime R)) right
  sew : let K := U (leftCut R) (rightCut R)
        ⟪left, Pressure.tensor K K right⟫_ℂ = (D.loop : ℂ)

attribute [instance] ProcessLoop.ms ProcessLoop.prob ProcessLoop.ng ProcessLoop.ip ProcessLoop.fd

namespace ProcessLoop
variable {R : ℝ} {D : Traces} (L : ProcessLoop R D)

abbrev space := H L.μ
def rotation := rotateOp L.S.J

theorem invariant (a b : ℝ) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ halfTime R) (t : ℝ) :
    Commute (L.U a b) (L.rotation t) := by
  have hc := L.converge a b ha h hb
  refine tendsto_nhds_unique ((hc.mul_const (L.rotation t)).congr' ?_)
    (hc.const_mul (L.rotation t))
  exact Eventually.of_forall fun i =>
    (sector_commute L.S.J L.e ((L.process a b ha h hb i).model L.hr) t).eq

def input : LoopInput L.space R D L.rotation where
  U := L.U
  diag := L.diag
  split := L.split
  segments := L.segments
  invariant := L.invariant
  blocks a b ha h hb := by
    refine ⟨_,L.converge a b ha h hb,fun i => ?_⟩
    have hm := (L.process a b ha h hb i).model L.hr
    rw [L.radius] at hm
    exact hm
  left := L.left
  right := L.right
  left_kernel := L.left_kernel
  right_kernel := L.right_kernel
  sew := L.sew

end ProcessLoop
end Ordered.MeridianApprox
end
