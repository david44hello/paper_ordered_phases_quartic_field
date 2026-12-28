-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
-- Modified for eventwise conditional laws and chosen one-sided trace approximations.
public import QuarticField.Fields

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory
open scoped ENNReal NNReal

/-- Surface area in the Euclidean metric. The underlying coordinates for
lattice cubes are equipped with the maximum norm. -/
def surfaceMeasure (S : Set Space) : Measure Space :=
  (ENNReal.ofReal (Real.pi / 4) •
    (Measure.hausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 3))).map
      (fun x => (fun i => x i : Space))).restrict S

/-- Bulk approximations supported on one side. Uniform quadratic growth
prevents the approximating measures from concentrating at a point. -/
def Approximates (U S : Set Space) (f : Test) (g : ℕ → Test) : Prop :=
  (∀ n, g n ∈ regionTests U) ∧
  (∀ W : Set Space, IsOpen W → tsupport f ∩ S ⊆ W →
    ∀ᶠ n in atTop, tsupport (g n) ⊆ W) ∧
  (∃ K : Set Space, IsCompact K ∧ ∀ n, g n ∈ regionTests K) ∧
  (∃ C : ℝ, ∀ n x (r : ℝ), 0 < r →
    (∫ y in Metric.ball x r, |g n y|) ≤ C * r ^ 2) ∧
  ∀ ψ : Space → ℝ, Continuous ψ →
    Tendsto (fun n => ∫ y, ψ y * g n y) atTop (𝓝 (∫ y, ψ y * f y ∂surfaceMeasure S))

abbrev Trace := ℕ → ℝ
abbrev TraceMap := Field → Trace

/-- Countable coordinates from a dense family of surface tests. -/
def DenseOnSurface (S : Set Space) (f : ℕ → Test) : Prop :=
  ∀ g : Test, ∃ K : Set Space, IsCompact K ∧ tsupport g ⊆ K ∧
    ∀ ε : ℝ, 0 < ε → ∃ n, tsupport (f n) ⊆ K ∧ ∀ x ∈ S, |f n x - g x| < ε

def ReadFrom (P : State) (U : Set Space) (γ : TraceMap) : Prop :=
  ∃ version : TraceMap, Measurable[regionSigma U] version ∧
    γ =ᵐ[(P : Measure Field)] version

/-- A trace constructed under all laws in the specified family using the
same one-sided smooth approximations for each coordinate. -/
def SharpTrace (D : Set Space) (family : Set State) (γ : TraceMap) : Prop :=
  Measurable γ ∧
  (∀ P ∈ family, ReadFrom P D γ ∧ ReadFrom P (exterior D) γ) ∧
  ∃ f : ℕ → Test, DenseOnSurface (frontier D) f ∧
    ∀ i U, U = D ∨ U = exterior D →
      ∃ g : ℕ → Test, Approximates U (frontier D) (f i) g ∧
        ∀ P ∈ family, TendstoInMeasure (P : Measure Field) (fun n X => X (g n))
          atTop (fun X => γ X i)

abbrev Inside (D : Set Space) := ↥(regionTests D) → ℝ
abbrev InteriorKernel (D : Set Space) := Kernel Trace (Inside D)

def conditionalLaw (P : State) (D U : Set Space) (γ : TraceMap)
    (K : InteriorKernel D) : Prop :=
  ∀ A : Set (Inside D), MeasurableSet A →
    (fun X => (K (γ X)).real A) =ᵐ[(P : Measure Field)]
      (P : Measure Field)[(observe D ⁻¹' A).indicator (fun _ => (1 : ℝ)) | regionSigma U]

/-- Periodic lifts of exterior tests must avoid every translate of the closed domain. -/
def periodicExterior (s : ℕ) (D : Set Space) : Set Space :=
  {x | ∀ k : Site, (fun i => x i + (side s : ℝ) * k i) ∉ closure D}

abbrev Domain := {D : Set Space // BoundedDomain D}

structure Specification where
  trace : Domain → TraceMap
  inside : ∀ D : Domain, InteriorKernel D.val

def DLR (p : Parameters) (K : Specification) (P : State) : Prop :=
  LocallyNormal p P ∧ ∀ D : Domain,
    conditionalLaw P D.val (exterior D.val) (K.trace D) (K.inside D)

def referenceFamily (p : Parameters) (D : Domain) (s₀ : ℕ) : Set State :=
  {P | ∃ s ≥ s₀, Encloses D.val s ∧ Reference p s P}

def UniformDensities (p : Parameters) : Prop :=
  ∀ U : Set Space, IsOpen U → Bornology.IsBounded U →
    ∀ s T, Encloses U s → Reference p s T →
      ∃ C : ℝ≥0, 0 < C ∧ ∀ P, BoxLimit p P →
        marginal P U ≤ C • marginal T U ∧ marginal T U ≤ C • marginal P U

end QuarticField
end
