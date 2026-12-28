-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeanReferenceShells

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Ordered.Mean

open QuarticField
open scoped Classical


variable {p : Parameters} {n s : ℕ}

/-- Actual two-point function on the periodic lattice, using the physical
spin variables of G. -/
def periodicPair (p : Parameters) {n s : ℕ} (x y : Torus n s) : ℝ :=
  ∫ φ, φ x * φ y ∂(periodic p n s).toMeasure

/-- Only the second inequality in G Lemma 3.1 is needed. The constant
may depend on physical side length and mass but is uniform in the mesh. -/
def PairEstimate (p : Parameters) (s : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x y : Torus n s,
    0 ≤ periodicPair p x y ∧ periodicPair p x y ≤ C / (Lattice.distance x y + mesh n)

theorem periodicPair_integrable (p : Parameters) (x y : Torus n s) :
    Integrable (fun φ => φ x * φ y) (periodic p n s).toMeasure :=
  LatticeGibbs.Quartic.integrable_pair _ _ _ _
    (fun _ => mul_pos p.positive (pow_pos (mesh_pos n) 3)) x y

/-- Elementary second moment expansion for a finite linear combination.
Integrability is an explicit conclusion for use in the weak limit. -/
theorem secondMoment_sum {V : Type} [Fintype V] (μ : Measure (V → ℝ))
    (hi : ∀ i j : V, Integrable (fun φ => φ i * φ j) μ) (w : V → ℝ) :
    Integrable (fun φ => (∑ i, w i * φ i)^2) μ ∧
    (∫ φ, (∑ i, w i * φ i)^2 ∂μ) =
      ∑ i, ∑ j, (w i * w j) * ∫ φ, φ i * φ j ∂μ := by
  let F := fun (i j : V) (φ : V → ℝ) => (w i * w j) * (φ i * φ j)
  have hint (i j : V) : Integrable (F i j) μ := (hi i j).const_mul _
  have hrow (i : V) : Integrable (fun φ => ∑ j, F i j φ) μ :=
    integrable_finsetSum _ (fun j _ => hint i j)
  have he (φ : V → ℝ) : (∑ i, w i * φ i)^2 = ∑ i, ∑ j, F i j φ := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold F
    ring
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hrow i,?_⟩
  rw [integral_finsetSum _ fun i _ => hrow i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_const_mul _ _

/-- Ferromagnetic positivity majorizes all bounded coefficients by
constant coefficients on the whole fixed torus. Summing the lattice
shells costs at most 26 C L² per row and there is volume L³ of rows. -/
theorem weighted_pair_bound {C a : ℝ} (hC : 0 ≤ C)
    (hp : ∀ x y : Torus n s,
      0 ≤ periodicPair p x y ∧ periodicPair p x y ≤ C / (Lattice.distance x y + mesh n))
    (w : Torus n s → ℝ) (ha : ∀ x, |w x| ≤ a) :
    (mesh n ^ 3)^2 * (∑ i, ∑ j, (w i * w j) * periodicPair p i j) ≤
      (26 * C * (side s : ℝ)^5) * a^2 := by
  have hm := mesh_pos n
  have ha' : 0 ≤ a := (abs_nonneg _).trans (ha 0)
  have row (x : Torus n s) :
      mesh n^3 * (∑ y, (w x * w y) * periodicPair p x y) ≤
        a^2 * (26 * C * (side s : ℝ)^2) := by
    have hsum := Lattice.row_sum x (periodicPair p x) hC (fun y => (hp x y).1)
      (fun y => (le_div_iff₀ (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hm)).mp (hp x y).2)
    calc
      _ ≤ mesh n^3 * (∑ y, a^2 * periodicPair p x y) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right ?_ (hp x y).1) (by positivity)
        apply (le_abs_self _).trans
        rw [abs_mul, sq]
        exact mul_le_mul (ha x) (ha y) (abs_nonneg _) ha'
      _ = a^2 * (mesh n^3 * ∑ y, periodicPair p x y) := by
        rw [← Finset.mul_sum, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun x _ => row x) (pow_pos hm 3).le
  rw [← Finset.mul_sum, ← mul_assoc, ← sq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, Lattice.mesh_volume] at h
  exact h.trans_eq (by ring)

/-- Second moment on the actual law of the atomic field. No estimate
on derivatives of f enters the bound. -/
theorem torus_secondMoment (hs : 2 < side s) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ x y : Torus n s,
      0 ≤ periodicPair p x y ∧ periodicPair p x y ≤ C / (Lattice.distance x y + mesh n))
    (f : Test) (hf : tsupport f ⊆ Metric.closedBall (0 : Space) 1)
    {a : ℝ} (ha : ∀ x, |f x| ≤ a) :
    Integrable (fun X : Field => (X f)^2) (torusState p n s).toMeasure ∧
      (∫ X, (X f)^2 ∂(torusState p n s).toMeasure) ≤ (26 * C * (side s : ℝ)^5) * a^2 := by
  let w : Torus n s → ℝ := fun x => f (point n (Lattice.rep x))
  have hm : Measurable (fun X : Field => (X f)^2) := (measurable_pi_apply _).pow_const _
  obtain ⟨hi,he⟩ := secondMoment_sum (periodic p n s).toMeasure (periodicPair_integrable p) w
  rw [torusState, ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hm.aestronglyMeasurable (measurable_torusField n s).aemeasurable,
    integral_map (measurable_torusField n s).aemeasurable hm.aestronglyMeasurable]
  simp only [Function.comp_def,Lattice.field_sum hs f hf,mul_pow]
  refine ⟨hi.const_mul _,?_⟩
  change (∫ φ, (mesh n ^ 3)^2 * (∑ i, w i * φ i)^2 ∂(periodic p n s).toMeasure) ≤ _
  rw [integral_const_mul, he]
  exact weighted_pair_bound hC hp w (fun x => ha _)

end Ordered.Mean
end
