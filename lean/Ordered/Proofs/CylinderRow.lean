-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderSource
public import Ordered.Proofs.Singular
public import Ordered.Proofs.CylinderFlux
public import Ordered.Proofs.FinitePartsBounds
public import Ordered.Proofs.Singular.ShellIntegrals

/-! Sections 10 and 19. Apply radial volume comparison to each row
of the cylinder chord kernel and its half-decay version. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace Ordered.FiniteParts.Flux
open Ordered.Curvature Ordered.Singular

variable {R : ℝ}

def chord (a b : Cyl R) := cylDist R (b.1 - a.1) (a.2:E3) (b.2:E3)

theorem chord_symm (a b : Cyl R) : chord a b = chord b a := by
  unfold chord cylDist cylDistSq
  rw [norm_sub_rev, ← neg_sub a.1 b.1,neg_div,sinh_neg,neg_sq]

theorem chord_meas (R : ℝ) : Measurable (Function.uncurry (chord (R := R))) := by
  unfold Function.uncurry chord cylDist cylDistSq
  fun_prop

theorem chord_at (a : Cyl R) : Measurable (chord a) := by
  unfold chord cylDist cylDistSq
  fun_prop

theorem chord_self (a : Cyl R) : chord a a = 0 := by
  simp [chord,cylDist,cylDistSq]

def recenter (a : Cyl R) : Cyl R ≃ᵐ Cyl R :=
  (MeasurableEquiv.addRight (-a.1)).prodCongr (MeasurableEquiv.refl _)

theorem preserves (a : Cyl R) :
    MeasurePreserving (recenter a) (cylMeasure R) (cylMeasure R) :=
  (measurePreserving_add_right volume (-a.1)).prod (MeasurePreserving.id _)

theorem centered (a b : Cyl R) :
    chord a b = distance a.2 (recenter a b) := by
  rw [chord,distance,sub_eq_add_neg]
  rfl

theorem radial (hR : 0 < R) (a : Cyl R) {φ : ℝ → ℝ}
    (hm : Measurable φ) (hn : ∀ r ≥ 0, 0 ≤ φ r)
    (hi : Integrable (fun w : E3 => φ ‖w‖) volume) :
    Integrable (fun b => φ (chord a b)) (cylMeasure R) ∧
    (∫ b, φ (chord a b) ∂cylMeasure R) ≤ ∫ w : E3, φ ‖w‖ := by
  obtain ⟨hf,hv⟩ := integrable_and_integral_cylDist_le_radial hR a.2 hm hn hi
  simp_rw [centered]
  exact ⟨(preserves a).integrable_comp_of_integrable hf,
    ((preserves a).integral_comp' (fun b => φ (distance a.2 b))).trans_le hv⟩

def radialCost (κ s : ℝ) := 4 * π * (4 * π) ^ (-s) * (1 / (3 - s) + 1 / (κ * s))

def yuk (κ r : ℝ) := exp (-κ * r) / (4 * π * r)

theorem radial_moment (hR : 0 < R) (a : Cyl R) {κ s : ℝ}
    (hκ : 0 < κ) (hs : 2 ≤ s) (hs' : s < 3) :
    Integrable (fun b => yuk κ (chord a b) ^ s) (cylMeasure R) ∧
    (∫ b, yuk κ (chord a b)^s ∂cylMeasure R) ≤ radialCost κ s := by
  have h := integrable_and_integral_yukawaMass_rpow_R3 0 hκ hs hs'
  have he (x : E3) : |yuk κ ‖x-0‖| = yuk κ ‖x‖ := by
    rw [sub_zero,abs_of_nonneg]
    unfold yuk; positivity
  change Integrable (fun z : E3 => |yuk κ ‖z-0‖| ^ s) volume ∧
    (∫ z : E3, |yuk κ ‖z-0‖|^s) ≤ radialCost κ s at h
  simp_rw [he] at h
  have hm : Measurable (fun r => yuk κ r ^ s) := by unfold yuk; fun_prop
  obtain ⟨h1,h2⟩ := radial hR a hm (fun r hr => by unfold yuk; positivity) h.1
  exact ⟨h1,h2.trans h.2⟩

end Ordered.FiniteParts.Flux
end
