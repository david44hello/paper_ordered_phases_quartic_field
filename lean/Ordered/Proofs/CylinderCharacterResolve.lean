-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderCharacterRows

/-! Derive the slice integrability and normalization of every Fourier channel from the regular kernel and the separated weak identity. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Spectrum

variable {ω ξ t : ℝ} {f g : ℝ → ℝ}

open Curvature

variable {R : ℝ} {p : Cyl R} {C : Cyl R → ℝ} {H : Harmonics R}

theorem slice_mem (hp : t ≠ p.1) (ha : ∀ y, p ≠ y → ContinuousAt C y) :
    MemLp (fun y => C (t,y)) 2 (sphereMeasure R) := by
  have hc : Continuous (fun y => C (t,y)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hne : p ≠ (t,y) := fun e => hp (congrArg Prod.fst e.symm)
    exact (ha _ hne).comp (f := Prod.mk t) (continuous_const.prodMk continuous_id).continuousAt
  have h : CompactSpace (Sphere3 R) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem coefficients (ha : ∀ y, p ≠ y → ContinuousAt C y)
    (hC : Integrable C (cylMeasure R))
    (h : ∀ j i, Continuous (fun x => H.Y j x i)) (he : Separated H C p) :
    ∀ᵐ t ∂volume,
      MemLp (fun y => C (t,y)) 2 (sphereMeasure R) ∧
      ∀ j i, H.coord (fun y => C (t,y)) j i = H.wave p j t i := by
  have hh (j : ℕ) (i : Fin (2*j+1)) :
      ∀ᵐ t ∂volume, H.coord (fun y => C (t,y)) j i = H.wave p j t i :=
    determined (cylinderFreq_pos R j) (mode_int hC (h j i)) (mode_action hC (h j i) he)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton p.1),
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hh j)] with t ht hti
  exact ⟨slice_mem (show t ≠ p.1 from ht) ha,hti⟩

theorem harmonic_lp (j : ℕ) (i : Fin (2*j+1)) (hc : Continuous (fun x => H.Y j x i)) :
    MemLp (fun y => H.Y j y i) 2 (sphereMeasure R) := by
  have h : CompactSpace (Sphere3 R) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Ordered.FiniteParts.Flux.Spectrum
end
