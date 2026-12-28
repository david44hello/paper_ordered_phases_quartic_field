-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Finite
public import Std.Internal.Order.Automation
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open LatticeGibbs.Quartic
abbrev Space := Fin 3 → ℝ
abbrev Site := Fin 3 → ℤ

/-- The mesh index starts at zero, corresponding to n = 1 in the paper. -/
def mesh (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n+1)
theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

def point (n : ℕ) (x : Site) : Space := fun i => mesh n * x i

/-- Fourier representation on the dimensionless Brillouin zone of the
infinite lattice. The kernel acts against a³ times counting measure. -/
def green (n : ℕ) (x : Site) : ℝ :=
  (2 * Real.pi * mesh n)⁻¹ ^ 3 *
    ∫ θ : Space in Icc (fun _ => -Real.pi) (fun _ => Real.pi),
      Real.cos (∑ i, θ i * x i) /
        (1 + 4 / mesh n ^ 2 * ∑ i, Real.sin (θ i / 2) ^ 2)

def counterterm (n : ℕ) (l : ℝ) : ℝ :=
  -12 * l * green n 0 + 96 * l ^ 2 * mesh n ^ 3 * ∑' x : Site, green n x ^ 3

structure Parameters where
  coupling : ℝ
  positive : 0 < coupling
  mass : ℝ
  field : ℝ

def Parameters.bare (p : Parameters) (n : ℕ) := 1 + p.mass + counterterm n p.coupling

/-- Both orientations of the positive coordinate bonds contribute to the
quadratic term. At a pinned neighbour only the linear field changes. -/
def diagonal (p : Parameters) (n : ℕ) := 6 * mesh n + mesh n ^ 3 * p.bare n

def adj {R : Type} [Ring R] (x y : Fin 3 → R) : Prop :=
  ∃ i : Fin 3, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → y j = x j

theorem adj_symm {R : Type} [Ring R] {x y : Fin 3 → R} (h : adj x y) : adj y x := by
  obtain ⟨i, h, h'⟩ := h
  refine ⟨i, ?_, fun j hj => (h' j hj).symm⟩
  rcases h with h | h
  · right; rw [h, add_sub_cancel_right]
  · left; rw [h, sub_add_cancel]

/-- L = 2(s+1) ranges over every positive even side. -/
def side (s : ℕ) : ℕ := 2 * (s+1)
def period (n s : ℕ) : ℕ := side s * 2 ^ (n+1)
instance (n s : ℕ) : NeZero (period n s) := ⟨by unfold period side; positivity⟩
abbrev Torus (n s : ℕ) := Fin 3 → ZMod (period n s)

def interaction {V : Type} (n : ℕ) (edge : V → V → Prop) (x y : V) : ℝ :=
  if edge x y then mesh n else 0

def law {V : Type} [Fintype V] (p : Parameters) (n : ℕ)
    (edge : V → V → Prop) (boundary : V → ℝ) : ProbabilityMeasure (V → ℝ) :=
  gibbsLaw (interaction n edge) (fun i => mesh n ^ 3 * p.field + boundary i)
    (fun _ => diagonal p n) (fun _ => p.coupling * mesh n ^ 3)
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3))

def periodic (p : Parameters) (n s : ℕ) : ProbabilityMeasure (Torus n s → ℝ) :=
  law p n adj (fun _ => 0)

def susceptibility (p : Parameters) (n s : ℕ) : ℝ :=
  mesh n ^ 3 * ∑ x : Torus n s,
    ∫ φ, φ 0 * φ x ∂(periodic {p with field := 0} n s : Measure (Torus n s → ℝ))

def UniformSusceptibility (p : Parameters) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s, susceptibility p n s ≤ C

def hotMasses (p : Parameters) : Set ℝ :=
  {m | UniformSusceptibility {p with mass := m, field := 0}}

def criticalMass (p : Parameters) := sInf (hotMasses p)

/-- Description by the set of free sites allows translated cubes. -/
def IsCube (n : ℕ) (B : Finset Site) : Prop :=
  ∃ (center : Space) (r : ℝ), 0 < r ∧ ∀ x, x ∈ B ↔ ‖point n x - center‖ < r

def shift (x : Site) (i : Fin 3) (k : ℤ) : Site := x + Pi.single i k

def exteriorSites (B : Finset Site) : Finset Site :=
  (B.biUnion fun x => Finset.univ.biUnion fun i : Fin 3 =>
    {shift x i 1, shift x i (-1)}) \ B

abbrev Pins (B : Finset Site) := ↥(exteriorSites B) → ℝ

def admissible (n : ℕ) {B : Finset Site} (η : Pins B) : Prop :=
  ∀ y, |η y| ≤ (mesh n)⁻¹

def pinned (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) :
    ProbabilityMeasure (↥B → ℝ) :=
  law p n (fun x y : ↥B => adj x.val y.val)
    (fun x => ∑ y : ↥(exteriorSites B), interaction n adj x.val y.val * η y)

theorem mesh_one : mesh 0 = 1 / 2 := by norm_num [mesh]

def exampleParams : Parameters := ⟨1, one_pos, -1, 2⟩

/-- A periodic law at nonzero field on 64 real spins with positive quartic coupling. -/
example : Fintype.card (Torus 0 0) = 64 ∧
    (periodic exampleParams 0 0 : Measure (Torus 0 0 → ℝ)) Set.univ = 1 := by
  refine ⟨?_, measure_univ⟩
  simp [Torus, ZMod.card, period, side]

example (n : ℕ) (B : Finset Site) :
    admissible n (B := B) (fun _ => (mesh n)⁻¹) ∧
    (pinned exampleParams n B (fun _ => (mesh n)⁻¹) : Measure (↥B → ℝ)) Set.univ = 1 := by
  refine ⟨fun y => ?_, measure_univ⟩
  exact le_of_eq (abs_of_pos (inv_pos.mpr (mesh_pos n)))

end QuarticField
end
