-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderCharacterInverse
public import Ordered.Proofs.CylinderParseval

/-! Test against one real harmonic times a time function. Integration over the sphere gives the time coefficient. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory Complex
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Spectrum

variable {ω ξ t : ℝ} {f g : ℝ → ℝ}

open Singular Curvature

variable {R : ℝ} {p : Cyl R} {C : Cyl R → ℝ}
    {H : Harmonics R} {j : ℕ} {i : Fin (2*j+1)}

def mode (H : Harmonics R) (C : Cyl R → ℝ) (j : ℕ) (i : Fin (2*j+1)) (t : ℝ) :=
  H.coord (fun y => C (t,y)) j i

def pair (H : Harmonics R) (C : Cyl R → ℝ) (j : ℕ) (i : Fin (2*j+1)) (q : Cyl R) :=
  C q * H.Y j q.2 i

def action (ω : ℝ) (φ : ℝ → ℂ) (s : ℝ) := (ω:ℂ)^2 * φ s - deriv (deriv φ) s

/-- The inverse of the elliptic operator applied to a product of an
eigenfunction and a bounded smooth time test, in integral form. -/
def Separated (H : Harmonics R) (C : Cyl R → ℝ) (p : Cyl R) : Prop :=
  ∀ j i, ∀ φ : ℝ → ℂ, boundedTest φ →
    (∫ q : Cyl R, (pair H C j i q:ℂ) * action (cylinderFreq R j) φ q.1 ∂cylMeasure R) =
      (H.Y j p.2 i:ℂ) * φ p.1

theorem pair_int (hC : Integrable C (cylMeasure R))
    (h : Continuous (fun x => H.Y j x i)) :
    Integrable (pair H C j i) (cylMeasure R) := by
  have hh (x) : |H.Y j x i| ≤ √(intensity R j) := by
    rw [← sqrt_sq_eq_abs,← H.norm j x]
    exact sqrt_le_sqrt (Finset.single_le_sum (f := fun k => H.Y j x k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  refine (hC.norm.mul_const (√(intensity R j))).mono'
    (hC.aestronglyMeasurable.mul (h.comp continuous_snd).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [pair,norm_mul]
  exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hh x.2) (norm_nonneg _)

theorem mode_int (hC : Integrable C (cylMeasure R)) (h : Continuous (fun x => H.Y j x i)) :
    Integrable (mode H C j i) := by
  have hP : Integrable (pair H C j i) ((volume : Measure ℝ).prod (sphereMeasure R)) :=
    pair_int hC h
  exact hP.integral_prod_left

theorem action_int (hP : Integrable (pair H C j i) (cylMeasure R)) (ω : ℝ)
    {φ : ℝ → ℂ} (hφ : boundedTest φ) :
    Integrable (fun q => (pair H C j i q:ℂ) * action ω φ q.1) (cylMeasure R) := by
  obtain ⟨hφ,B,hB⟩ := hφ
  have hm : Continuous (action ω φ) := by
    have h2 : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
    exact (continuous_const.mul hφ.continuous).sub (h2.continuous_deriv le_rfl)
  refine (hP.norm.mul_const (‖(ω:ℂ)^2‖*B + B)).mono'
    (hP.ofReal.aestronglyMeasurable.mul (hm.comp continuous_fst).aestronglyMeasurable) ?_
  filter_upwards with q
  rw [norm_mul,Complex.norm_real]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul]
  have hh := hB q.1
  exact add_le_add (mul_le_mul_of_nonneg_left
    (by linarith [norm_nonneg (deriv φ q.1),norm_nonneg (deriv (deriv φ) q.1)]) (norm_nonneg _))
    (by linarith [norm_nonneg (φ q.1),norm_nonneg (deriv φ q.1)])

theorem mode_action (hC : Integrable C (cylMeasure R))
    (h : Continuous (fun x => H.Y j x i)) (he : Separated H C p) :
    response (cylinderFreq R j) (H.Y j p.2 i) p.1 (mode H C j i) := by
  intro φ hφ
  rw [← he j i φ hφ,cylMeasure,integral_prod _ (action_int (pair_int hC h) (cylinderFreq R j) hφ)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [mode,Harmonics.coord,pair]
  rw [integral_mul_const,integral_complex_ofReal]
  rfl

end Ordered.FiniteParts.Flux.Spectrum
end
