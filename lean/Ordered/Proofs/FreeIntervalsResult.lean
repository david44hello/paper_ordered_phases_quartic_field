-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsPhysical

/-! §§22–23. Entry points for the canonical model. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

/-- The ordinary finite process, with the cross argument fixed by
θ−a and −θ−a. All rotations and all repeated meshes live on the same
probability space. This version does not need a bound on the observation
indices because the clock stops after the last gap. -/
def OrientedProcess (M : Mesh S) (W : Window) {b : ℝ} (hb : 0 < b)
    (ν : Measure Λ) : Prop :=
  ∀ k n : ℕ, ∀ (time : Fin n → ℕ) (label : Fin n → ι),
    ∃ (D : Type) (_ : MetricSpace D) (_ : MeasurableSpace D) (_ : BorelSpace D)
      (_ : CompactSpace D) (_ : Nonempty D) (σ : Measure D) (_ : IsFiniteMeasure σ)
      (s : Smears P (Fin n) D) (v : s.Speeds) (B : Matrix (Fin n) (Fin n) ℂ),
      ∀ r : ℝ, ∃ x : ℕ → Λ → Ω, FreeChain ν x (M.jumps W hb k r) ∧
        Expansion.Ordinary ν
          (fun i ω => S.X (label i) (S.θ (x (time i) ω)))
          (fun i ω => S.X (label i) (x (time i) ω))
          (v.same σ B (-r)) (v.same σ B r)
          (Matrix.of fun i j => (opposite v).ordinary σ i j r)

include ν in
theorem Flow.oriented {F : Flow S ν} (G : F.GaussianReadings) (A : Localized S)
    (M : Mesh S) (W : Window) {b : ℝ} (hb : 0 < b) : OrientedProcess M W hb ν := by
  intro k n time label
  obtain ⟨D,md,sd,bd,cd,nd,σ,hσ,C,hC⟩ := A n label
  let L := schedule M W hb k
  let t := fun i => Part.time L (time i)
  let s := C.smears P t
  let v : s.Speeds :=
    ⟨fun i => Part.speed L P (time i),fun i j => Part.bound L P _ _⟩
  refine ⟨D,md,sd,bd,cd,nd,σ,hσ,s,v,B S label,fun r => ⟨F.rotated L r,?_,?_⟩⟩
  · rw [jumps]
    exact F.freeChain L r
  exact Flow.ordinary σ G label C t v hC r

namespace OU.Transform

variable [NeZero (Module.finrank ℂ E)] {e : OrthonormalBasis (Index E) ℂ E}
  (T : Transform P e) {R : ℝ} {D : Traces}

theorem oriented (M : Mesh T.S) (W : Window) {b : ℝ} (hb : 0 < b) :
    OrientedProcess M W hb Ordered.RingModes.Noise.law :=
  Flow.oriented T.gaussianReadings T.smooth.localized M W hb

variable {C : Couplings R} (Y : C.Data T.S)

/-- The outward transfer for the physical quartic and residual coefficients. -/
def U := T.F.U (Y.mixture.regular T.F).profile

theorem converge {a b : ℝ} (h : a < b) :
    Tendsto (Mesh.product Y.V a (sub_pos.mpr h)) atTop (𝓝 (T.U Y a b)) :=
  (T.F.convergence (Y.mixture.regular T.F).profile h).2

theorem split {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) :
    T.U Y a b * T.U Y b c = T.U Y a c :=
  T.F.split (Y.mixture.regular T.F).profile ha hb

theorem matrix {a b : ℝ} (h : a < b) (u v : H OU.μ) :
    ⟪u,T.U Y a b v⟫_ℂ = ∫ ω, (((Y.mixture.regular T.F).profile.weight a b ω : ℝ) : ℂ) *
      (conj (u (T.F.x a ω)) * v (T.F.x b ω)) ∂Ordered.RingModes.Noise.law :=
  T.F.matrix (Y.mixture.regular T.F).profile h u v

/-- The normalization theorem's ordinary operator input. There is no
assumption about twisted gaps, products, continuity, or collar tensors. -/
def physical (hR : P.radius = R) (svd : RealSVD OU.μ)
    (hs : (Y.mixture.regular T.F).Scalars D (hR ▸ P.positive)) :
    LoopInput (H OU.μ) R D (rotateOp T.J) :=
  T.pressureInput Y.mixture.sliceProfile hR svd hs

end OU.Transform

end Ordered.MeridianApprox.FreeIntervals
end
