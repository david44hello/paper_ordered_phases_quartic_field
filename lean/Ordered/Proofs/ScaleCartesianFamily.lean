-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCartesian

/-! The local diagonal estimate and placed observables are obtained from one sequence of physical Cartesian graphs. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open QuarticField
open LatticeGibbs.Quartic
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b R : ℝ} {p : Parameters} {n : ℕ} {D : Finset Site}

namespace Grid

structure Cartesian (ν : Measure X) (d a b R : ℝ) (p : Parameters) where
  grids : ℕ → Grid ν d a b
  index : ℕ → ℕ
  fine : Tendsto index atTop atTop
  sites : ℕ → Finset Site
  covers : ∀ᶠ j in atTop, Bulk.Window (index j) R (sites j)
  patch : ∀ j, Window (grids j) p (index j) (sites j)
  zero : p.field = 0
  volumes : ∃ v : ℝ, 1 ≤ v ∧ ∀ᶠ j in atTop, ∀ i,
    QuarticField.mesh (index j) ^ 3 ≤ v * (grids j).mesh.G.w i

namespace Cartesian
variable (U : Cartesian ν d a b R p)

def family : Bulk.CubicFamily p R where
  index := U.index
  fine := U.fine
  sites := U.sites
  window := U.covers
  I j := (U.grids j).I
  J j := (U.grids j).mesh.bonds
  ref j := (U.grids j).mesh.graph
  model j := (U.patch j).model U.zero

omit [IsFiniteMeasure ν] in
theorem free : U.family.FreeData := by
  obtain ⟨v,hv,h⟩ := U.volumes
  have hb := (U.grids 0).mesh.lower
  refine ⟨Physical.allowance a d,v,b⁻¹,hv,inv_pos.mpr hb,?_⟩
  filter_upwards [h] with j hj
  refine ⟨⟨(U.grids j).mesh.blocks⟩,(U.grids j).mesh.free,hj,fun i => ?_⟩
  exact (one_le_inv_mul₀ hb).mpr ((U.grids j).mesh.lam i)

def tests (c : E) (f : Fin l → ↥(regionTests (annulus c R))) (j : ℕ) :=
  (U.patch j).tested c f

omit [IsFiniteMeasure ν] in
theorem exact_law (c : E) (f : Fin l → ↥(regionTests (annulus c R))) (j : ℕ) :
    (U.tests c f j).law = (Bulk.vector (U.family.sequence.placed c j) f).toMeasure := by
  let W := U.patch j
  change (U.grids j).mesh.law.map (U.tests c f j).vector =
    (W.model U.zero).graph.law.toMeasure.map (fun x i =>
      act (LinearIsometryEquiv.refl ℝ E) c ((W.model U.zero).graph.smears.lift x) (f i).val)
  rw [W.law U.zero]
  exact congrArg (fun g => (U.grids j).mesh.law.map g)
    (funext fun x => funext fun i => W.restrict_smear U.zero c (f i).val x)

end Cartesian
end Grid

end Ordered.ScaleEvolution
end
