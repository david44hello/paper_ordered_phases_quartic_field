-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Model
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.CategoryTheory.Countable
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Topology.Separation.CompletelyRegular
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped Distributions ContDiff ENNReal

abbrev Test := TestFunction (⊤ : TopologicalSpace.Opens Space) ℝ ⊤
abbrev Field := Test → ℝ
abbrev State := ProbabilityMeasure Field

def regionTests (U : Set Space) := {f : Test | tsupport f ⊆ U}

def observe (U : Set Space) (X : Field) : ↥(regionTests U) → ℝ := fun f => X f.val

theorem measurable_observe (U : Set Space) : Measurable (observe U) := by
  exact Measurable.of_eval (fun f => measurable_pi_apply f.val)

abbrev regionSigma (U : Set Space) : MeasurableSpace Field :=
  MeasurableSpace.comap (observe U) inferInstance

theorem regionSigma_le (U : Set Space) : regionSigma U ≤ (inferInstance : MeasurableSpace Field) :=
  (measurable_observe U).comap_le

def marginal (P : State) (U : Set Space) :=
  (P : Measure Field).map (observe U)

def exterior (D : Set Space) := (closure D)ᶜ

/-- Local defining functions describe one side of a regular C² hypersurface. -/
def Regular (D : Set Space) : Prop :=
  IsOpen D ∧ ∀ x ∈ frontier D, ∃ g : Space → ℝ, ∃ U ∈ 𝓝 x,
    ContDiffOn ℝ 2 g U ∧ g x = 0 ∧ fderiv ℝ g x ≠ 0 ∧
      ∀ y ∈ U, y ∈ D ↔ g y < 0

def BoundedDomain (D : Set Space) := Regular D ∧ Bornology.IsBounded D

/-- A test and its first three derivatives in the product of L² spaces.
The finite product norm is equivalent to the usual H³ norm. -/
abbrev Jet := (j : Fin 4) → Lp (Space [×j.val]→L[ℝ] ℝ) 2 (volume : Measure Space)

def jet (f : Test) : Jet := fun j =>
  ((f.contDiff.continuous_iteratedFDeriv (m := j.val) (by simp)).memLp_of_hasCompactSupport
    (f.hasCompactSupport.iteratedFDeriv j.val)).toLp _

def sobolev3 (f : Test) : ℝ := ‖jet f‖

def LocallyHMinus3 (X : Field) : Prop :=
  (∀ f g : Test, X (f + g) = X f + X g) ∧
  (∀ (c : ℝ) (f : Test), X (c • f) = c * X f) ∧
  ∀ K : Set Space, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f ∈ regionTests K, ∀ g ∈ regionTests K,
      |X f - X g| ≤ C * dist (jet f) (jet g)

abbrev SobolevField := {X : Field // LocallyHMinus3 X}

/-- A law comes from an actual random distribution. Using a pushforward
avoids requiring the subspace of distributions to be a measurable subset
of the uncountable product of all coordinate spaces. -/
def FieldLaw (P : State) : Prop :=
  ∃ ν : ProbabilityMeasure SobolevField, ν.map Subtype.val = P

/-- Uniform convergence on the H³ unit ball of tests supported in each compact set. -/
def LocalConvergence (X : ℕ → Field) (Y : Field) : Prop :=
  ∀ K : Set Space, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ f ∈ regionTests K, sobolev3 f ≤ 1 → |X n f - Y f| < ε

def ContinuousObservable (F : Field → ℝ) : Prop :=
  Measurable F ∧ (∃ C : ℝ, ∀ X, |F X| ≤ C) ∧
    ∀ X Y, (∀ n, LocallyHMinus3 (X n)) → LocallyHMinus3 Y →
      LocalConvergence X Y → Tendsto (fun n => F (X n)) atTop (𝓝 (F Y))

def LocalWeak (P : ℕ → State) (Q : State) : Prop :=
  FieldLaw Q ∧ (∀ n, FieldLaw (P n)) ∧
  ∀ F, ContinuousObservable F →
    Tendsto (fun n => ∫ X, F X ∂(P n : Measure Field)) atTop
      (𝓝 (∫ X, F X ∂(Q : Measure Field)))

/-- The atomic distribution in a box extended by zero. -/
def boxField (n : ℕ) (B : Finset Site) (φ : ↥B → ℝ) : Field :=
  fun f => mesh n ^ 3 * ∑ x, f (point n x.val) * φ x

theorem measurable_boxField (n : ℕ) (B : Finset Site) : Measurable (boxField n B) := by
  unfold boxField
  fun_prop

/-- A mixture is specified by its law on the admissible exterior layer.
Using the integral identity avoids assigning any conditional density at an exceptional pin. -/
def Mixture (p : Parameters) (n : ℕ) (B : Finset Site) (P : State) : Prop :=
  ∃ ν : ProbabilityMeasure (Pins B),
    (∀ᵐ η ∂(ν : Measure (Pins B)), admissible n (B := B) η) ∧
    ∀ A : Set Field, MeasurableSet A →
      (P : Measure Field) A = ∫⁻ η,
        (pinned p n B η : Measure (↥B → ℝ)) ((boxField n B) ⁻¹' A)
        ∂(ν : Measure (Pins B))

def Exhausts (n : ℕ → ℕ) (B : ℕ → Finset Site) : Prop :=
  Tendsto n atTop atTop ∧ (∀ j, IsCube (n j) (B j)) ∧
  ∀ R : ℝ, ∀ᶠ j in atTop, ∀ x, ‖point (n j) x‖ ≤ R → x ∈ B j

def BoxLimit (p : Parameters) (P : State) : Prop :=
  ∃ (n : ℕ → ℕ) (B : ℕ → Finset Site) (Q : ℕ → State),
    Exhausts n B ∧ (∀ j, Mixture p (n j) (B j) (Q j)) ∧ LocalWeak Q P

def torusField (n s : ℕ) (φ : Torus n s → ℝ) : Field :=
  fun f => mesh n ^ 3 * ∑' x : Site, f (point n x) * φ (fun i => (x i : ZMod (period n s)))

theorem measurable_torusField (n s : ℕ) : Measurable (torusField n s) := by
  unfold torusField
  apply Measurable.of_eval
  intro f
  exact measurable_const.mul (Measurable.tsum (fun x => measurable_const.mul (measurable_pi_apply _)))

def torusState (p : Parameters) (n s : ℕ) : State :=
  (periodic p n s).map (torusField n s)

def Reference (p : Parameters) (s : ℕ) (P : State) : Prop :=
  (∃ j : ℕ, side s = 2 ^ j) ∧ LocalWeak (fun n => torusState p n s) P

def chart (s : ℕ) := Metric.ball (0 : Space) ((side s : ℝ) / 2)

def Encloses (U : Set Space) (s : ℕ) : Prop :=
  ∃ z : Space, closure U ⊆ Metric.ball z ((side s : ℝ) / 2)

def LocallyNormal (p : Parameters) (P : State) : Prop :=
  FieldLaw P ∧ ∀ U : Set Space, IsOpen U → Bornology.IsBounded U →
    ∃ s T, Encloses U s ∧ Reference p s T ∧ marginal P U ≪ marginal T U

/-- Deterministic admissible pins are included as Dirac mixtures. -/
theorem deterministic_mixture (p : Parameters) (n : ℕ) (B : Finset Site)
    (η : Pins B) (hη : admissible n (B := B) η) :
    Mixture p n B ((pinned p n B η).map (boxField n B)) := by
  refine ⟨⟨Measure.dirac η, inferInstance⟩, ?_, ?_⟩
  · change ∀ᵐ z ∂Measure.dirac η, admissible n (B := B) z
    rw [ae_dirac_eq]
    exact hη
  · intro A hA
    change ((pinned p n B η : Measure (↥B → ℝ)).map (boxField n B)) A =
      ∫⁻ z, (pinned p n B z : Measure (↥B → ℝ)) (boxField n B ⁻¹' A) ∂Measure.dirac η
    rw [Measure.map_apply (measurable_boxField n B) hA, lintegral_dirac]

end QuarticField
end
