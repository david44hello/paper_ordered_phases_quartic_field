-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesVaryingPressure
public import Ordered.Proofs.RingModesObservations
public import Ordered.Proofs.PhysicalSpinPhysical

/-! Reindex the entire tilted Gaussian measure. The normalization cancels for every observable, with the physical mass and the original site weights. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

def gridGibbs (g : Grid b R) [NeZero g.N] :=
  PhysicalSpin.gas (P.volumeCell g) (coefficient V g) (P.fixedMass V w g) (P.variableLap g) 0 0

lemma gas_weight (g : Grid b R) [NeZero g.N] (hn : 2 ≤ g.N) (hb : 1 ≤ b) :
    PhysicalSpin.physicalWeight (P.volumeCell g) (coefficient V g) (P.fixedMass V w g)
      (P.variableLap g) 0 0 = (P.gas g V hn hb).weight (P.fixedMass V w g) := by
  funext x
  simp only [PhysicalSpin.physicalWeight,sub_zero,zero_mul]
  rfl

theorem grid_integral (hb : 1 ≤ b) (i : ℕ) (f : (IndexAt n (u i) → ℝ) → ℝ) :
    let g := u i
    let _ : NeZero g.N := ⟨g.hN.ne'⟩
    let A := (P.changing V w hu hn).gridLaw i
    P.freeZ g * (∫ X, exp (-A.V X) * f (samples n g X) ∂A.μ) =
      exp (-P.shift g V w) * ∫ x, f x * (P.gas g V (hn i) hb).weight (P.fixedMass V w g) x := by
  intro g inst A
  let T := samples n g
  have hT : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) (reindex n g).symm
  let M := P.gas g V (hn i) hb
  let r := P.fixedMass V w g
  have he : (∫ X, exp (-A.V X) * f (samples n g X) ∂A.μ) =
      ∫ X, exp (-P.wickSum V w g X) * f (samples n g X) ∂P.law g g.N := by
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    exact congrArg (fun v => exp (-v) * f (samples n g X)) (P.grid_value V w hu hn i X)
  rw [he,freeZ,law,spatialLap,normalized_integral (P.normalizer_pos g (le_refl spatialConstant) g.N),
    ← hT.integral_comp' (fun x => f x * M.weight r x),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  dsimp only
  rw [← mul_assoc]
  erw [P.pointwise g V w (hn i) hb X]
  unfold M T r
  ring

theorem tilted_law (hb : 1 ≤ b) (i : ℕ) (h : 0 < ((P.changing V w hu hn).gridLaw i).weight) :
    let g := u i
    let _ : NeZero g.N := ⟨g.hN.ne'⟩
    (((P.changing V w hu hn).gridLaw i).tilted h).toMeasure.map (samples n g) =
      P.gridGibbs V w g := by
  intro g inst
  let A := (P.changing V w hu hn).gridLaw i
  let _ : IsProbabilityMeasure (P.gridGibbs V w g) :=
    PhysicalSpin.gas_prob (P.volume_positive g) (coefficient_pos g V) _ _
  let _ : IsProbabilityMeasure ((A.tilted h).toMeasure.map (samples n g)) :=
    (Measure.isProbabilityMeasure_map_iff (samples n g).measurable.aemeasurable).mpr (A.tilted h).property
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hz : 0 < P.freeZ g := P.normalizer_pos g (le_refl spatialConstant) _
  erw [integral_map (μ := (A.tilted h).toMeasure) (samples n g).measurable.aemeasurable f.continuous.aestronglyMeasurable,
    Interaction.tilt_mean h,gridGibbs,PhysicalSpin.gas_integral
      (P.volume_positive g) (P.heat g (hn i) hb).hL (coefficient_pos g V),
    P.gas_weight V w g (hn i) hb,← mul_div_mul_left _ _ hz.ne']
  have he := P.grid_integral V w hu hn hb i f
  have hd := P.partition_match V hu hn w hb i
  dsimp only at he hd
  rw [he,hd,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

end Ordered.RingModes.Model
end
