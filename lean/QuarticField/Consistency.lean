-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
-- Modified for eventwise conditional laws and chosen one-sided trace approximations.
public import QuarticField.Boundary
public import QuarticField.Coordinates

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open ProbabilityTheory

/-- Exterior observations are ordered by inclusion of their test supports. -/
theorem regionSigma_mono {U V : Set Space} (sub : U ⊆ V) :
    regionSigma U ≤ regionSigma V := by
  have inc : regionTests U ⊆ regionTests V := fun _ h => Subset.trans h sub
  let restrict : Inside V → Inside U := fun x f => x ⟨f.val, inc f.property⟩
  have meas : Measurable restrict :=
    Measurable.of_eval fun f => measurable_pi_apply (⟨f.val, inc f.property⟩ : ↥(regionTests V))
  have obs : Measurable[regionSigma V] (observe V) := Measurable.of_comap_le le_rfl
  exact (meas.comp obs).comap_le

theorem exterior_antitone {D E : Set Space} (sub : D ⊆ E) :
    regionSigma (exterior E) ≤ regionSigma (exterior D) :=
  regionSigma_mono (compl_subset_compl.mpr (closure_mono sub))

theorem periodicExterior_antitone (s : ℕ) {D E : Set Space} (sub : D ⊆ E) :
    regionSigma (periodicExterior s E) ≤ regionSigma (periodicExterior s D) :=
  regionSigma_mono fun _ h k hk => h k (closure_mono sub hk)

end QuarticField
end
