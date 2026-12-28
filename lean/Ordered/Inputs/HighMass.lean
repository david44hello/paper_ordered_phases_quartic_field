-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Threshold
public import Ordered.Proofs.Covariance

/-! Fixed and growing tori in Section 2. Only zero field and sufficiently
large real masses enter the comparison with Peroni and Weber. -/
@[expose] public section
noncomputable section
open QuarticField MeasureTheory Filter Set
open scoped Topology

namespace Ordered

/-- Side 2^(n+1) and mesh 2^(-n-1), so the mesh divided by the side
is dyadic as well. -/
def growing (q : Parameters) (n : ℕ) := torusState q n (Threshold.refIndex n)

/-- Fixed-volume diagonal and convergence data from [G] Lemma 3.1 and
Proposition 3.2. The second part uses the tightness and local-limit
statements for growing tori in [G] Section 1 and Proposition 5.1.
No invariance under arbitrary rotations enters this input. -/
structure TorusInputs (p : Parameters) : Prop where
  fixed : Across.Tori p
  expanding : ∀ᶠ m : ℝ in atTop, let q := atMass p m
    ∃ (L : Specification) (P : State) (σ : ℕ → ℕ),
      CommonTraceLaws q L ∧ UniformDensities q ∧ BoxLimit q P ∧ DLR q L P ∧
      StrictMono σ ∧ LocalWeak (growing q ∘ σ) P

/-- The extension and the atomic readings are coupled at the same lattice
sample. The input uses the mean approximation for individual smears from
[PW] Lemma 1.6 (1.19), Lemma 4.4(ii) and the paragraph preceding (1.20). The extended laws converge
when tested on bounded smooth cylinders by [PW] Theorem 1.1. Invariance of
the limit is [PW] Theorem 1.10(i). Here the coupling in [PW] is four times
the coefficient of the quartic term and their mass is 1 + m. -/
def PeroniWeber (p : Parameters) : Prop :=
  ∀ᶠ m : ℝ in atTop,
    ∃ (ν : State) (J : ℕ → ProbabilityMeasure (Field × Field)),
      Euclidean ν ∧
      (∀ n, (J n).map Prod.fst = growing (atMass p m) n) ∧
      (∀ f : Test,
        (∀ n, Integrable (fun x => |x.1 f - x.2 f|) (J n).toMeasure) ∧
        Tendsto (fun n => ∫ x, |x.1 f - x.2 f| ∂(J n).toMeasure) atTop (𝓝 0)) ∧
      ∀ F, IncreasingCylinder F →
        Tendsto (fun n => ∫ x, F x.2 ∂(J n).toMeasure) atTop (𝓝 (expectation ν F))

end Ordered
end
