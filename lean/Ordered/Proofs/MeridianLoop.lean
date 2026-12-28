-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianSandwich
public import Ordered.Proofs.Pressure

/-! At fixed ring count a single chaos realization suffices for the
angular argument on every time interval. All truncation indices in the
endpoint tests come after the choice of the companion vector. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace Ordered.MeridianDensity
open Pressure

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {ρ : ℝ → H →L[ℂ] H}

namespace Rings

structure Approximation (P : Rings E) (D : Frame E ρ) (d : ℝ) (U : H →L[ℂ] H) where
  grid : ℕ → Sandwich P D d
  limit : Tendsto (fun i => (grid i).base) atTop (𝓝 U)
  basis : OrthonormalBasis (Index E) ℂ E
  gap : ℕ → ℝ
  pos : ∀ i, 0 < gap i
  tests : ∀ i, ∀ κ : ℝ, ∀ hk : |κ| < 1, ∀ p : Polynomial E, ∃ y : H,
    ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ S : P.Sample, ∀ᶠ N in atTop,
      dist (S.gramAt N) (endpointGram ((grid i).twisted κ hk) k (D.J (vacuum _))
        (D.J ((P.free (pos i).le).second (P.rawPolynomial basis p))) y) ≤ ε

variable {P : Rings E} {D : Frame E ρ} {d : ℝ} {U : H →L[ℂ] H}

theorem Approximation.models (a : P.Approximation D d U) :
    ∃ K : ℕ → H →L[ℂ] H, Tendsto K atTop (𝓝 U) ∧
      ∀ i, BlockModel (Pressure.sector ρ) d P.radius (K i) := by
  refine ⟨_,a.limit,fun i => ?_⟩
  exact (a.grid i).model (a.pos i) a.basis (a.tests i)

theorem Approximation.invariant (a : P.Approximation D d U) (θ : ℝ) :
    Commute U (ρ θ) :=
  tendsto_nhds_unique ((a.limit.mul_const (ρ θ)).congr'
    (Eventually.of_forall fun i => ((a.grid i).invariant θ).eq)) (a.limit.const_mul (ρ θ))

end Rings

/-- The free ring covariance, slice frame, unshifted transfer and its
approximations, plus the two end kernels in the sewn trace. -/
structure Loop (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : ℝ) (D : Traces) (ρ : ℝ → H →L[ℂ] H) where
  E : Type
  [ng : NormedAddCommGroup E]
  [ip : InnerProductSpace ℂ E]
  [fd : FiniteDimensional ℂ E]
  P : Rings E
  frame : Rings.Frame E ρ
  radius : P.radius = R
  U : ℝ → ℝ → H →L[ℂ] H
  diag : ∀ a ∈ Icc 0 (halfTime R), U a a = 1
  split : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ halfTime R → U a b * U b c = U a c
  segments : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R → ConstantSegments D R a b (U a b)
  approx : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R → P.Approximation frame (b-a) (U a b)
  left : Pair H H
  right : Pair H H
  left_kernel : CollarKernel (U 0 (leftCut R)) left
  right_kernel : CollarKernel (U (rightCut R) (halfTime R)) right
  sew : let K := U (leftCut R) (rightCut R)
        ⟪left, tensor K K right⟫_ℂ = (D.loop : ℂ)

attribute [instance] Loop.ng Loop.ip Loop.fd

variable {D : Traces} {R : ℝ}

def Loop.input (l : Loop H R D ρ) : LoopInput H R D ρ where
  U := l.U
  diag := l.diag
  split := l.split
  segments := l.segments
  invariant a b ha hab hb :=
    let A := l.approx a b ha hab hb
    A.invariant
  blocks a b ha hab hb := by
    obtain ⟨K,hK,h⟩ := (l.approx a b ha hab hb).models
    exact ⟨K,hK,fun i => l.radius ▸ h i⟩
  left := l.left
  right := l.right
  left_kernel := l.left_kernel
  right_kernel := l.right_kernel
  sew := l.sew

end Ordered.MeridianDensity
end
