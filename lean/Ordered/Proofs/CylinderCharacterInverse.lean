-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderCharacterLine

/-! Weak inversion on separated spherical modes determines each integrable time coefficient. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Spectrum

variable {ω ξ t : ℝ} {f g : ℝ → ℝ}

open Singular Curvature

def boundedTest (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 φ ∧ ∃ B : ℝ, ∀ t, ‖φ t‖ + ‖deriv φ t‖ + ‖deriv (deriv φ) t‖ ≤ B

def response (ω a t : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℂ, boundedTest φ →
    (∫ s : ℝ, (f s:ℂ) * ((ω:ℂ)^2 * φ s - deriv (deriv φ) s)) = (a:ℂ) * φ t

theorem wave_deriv (ξ : ℝ) : deriv (wave ξ) = fun x => wave ξ x * (ξ * Complex.I) := by
  ext1 x
  have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (ξ:ℂ)).mul_const Complex.I
  simpa [wave] using! h.cexp.deriv

theorem wave_second (ξ t : ℝ) :
    deriv (deriv (wave ξ)) t = - (ξ:ℂ)^2 * wave ξ t := by
  have hd : DifferentiableAt ℝ (wave ξ) t := by unfold wave; fun_prop
  rw [wave_deriv,(hd.hasDerivAt.mul_const ((ξ:ℂ) * Complex.I)).deriv,wave_deriv]
  linear_combination (wave ξ t * (ξ:ℂ)^2) * Complex.I_sq

theorem wave_bounded (ξ : ℝ) : boundedTest (wave ξ) := by
  have h : ContDiff ℝ 2 (fun r : ℝ => (r:ℂ)) := Complex.ofRealCLM.contDiff
  refine ⟨by unfold wave; fun_prop,1 + ‖(ξ:ℂ)‖ + ‖(ξ:ℂ)‖^2,fun t => ?_⟩
  rw [wave_second,wave_deriv]
  simp [wave_unit]

theorem determined {a : ℝ} (hω : 0 < ω) (hi : Integrable f) (h : response ω a t f) :
    f =ᵐ[volume] fun s => lineGreenKernel ω (s-t) * a := by
  apply unique hi (((line_int hω).comp_sub_right t).mul_const a)
  intro ξ
  have hn : (ω:ℂ)^2 + (ξ:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show ω^2 + ξ^2 ≠ 0 by positivity)
  apply mul_left_cancel₀ hn
  rw [shifted hω]
  refine Eq.trans ?_ (h _ (wave_bounded ξ))
  rw [coef,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [wave_second]
  ring

end Ordered.FiniteParts.Flux.Spectrum
end
