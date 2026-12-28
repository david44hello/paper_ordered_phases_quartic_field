-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderHarmonics
public import Ordered.Proofs.CylinderFlux

/-! From the spherical Fourier identity at each fixed time to the
row square integral. All summability and integrability on the cylinder
are conclusions. -/
@[expose] public section
noncomputable section
open Real Filter MeasureTheory Finset
open scoped ENNReal
namespace Ordered.FiniteParts.Flux

variable {R : ℝ}

theorem integrate_series {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume)
    (hn : ∀ n t, 0 ≤ f n t) (hi : ∀ n, Integrable (f n) volume)
    (hs : Summable (fun n => ∫ t, f n t))
    (he : ∀ᵐ t ∂volume, HasSum (fun n => f n t) (g t)) :
    Integrable g volume ∧ (∫ t, g t) = ∑' n, ∫ t, f n t := by
  have ht : ∀ᵐ t ∂volume,
      ‖g t‖ₑ = ∑' n, ENNReal.ofReal (f n t) := by
    filter_upwards [he] with t h
    rw [← h.tsum_eq,Real.enorm_of_nonneg (tsum_nonneg fun n => hn n t)]
    exact ENNReal.ofReal_tsum_of_nonneg (fun n => hn n t) h.summable
  have hu : (∫⁻ t, ‖g t‖ₑ) = ∑' n, ENNReal.ofReal (∫ t, f n t) := by
    rw [lintegral_congr_ae ht,lintegral_tsum (fun n => (hi n).aemeasurable.ennreal_ofReal)]
    exact tsum_congr fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))).symm
  have hv : Summable (fun n => ∫ t, ‖f n t‖) := by
    simpa only [Real.norm_of_nonneg (hn _ _)] using! hs
  refine ⟨⟨hg,show (∫⁻ t, ‖g t‖ₑ) < ∞ by rw [hu]; exact hs.tsum_ofReal_ne_top.lt_top⟩,?_⟩
  exact (integral_congr_ae (he.mono fun _ h => h.tsum_eq.symm)).trans
    (hasSum_integral_of_summable_integral_norm hi hv).tsum_eq.symm

theorem integrate_modes {F : Cyl R → ℝ} {f : ℕ → ℝ → ℝ}
    (hm : Measurable F) (hn : ∀ n t, 0 ≤ f n t)
    (hi : ∀ n, Integrable (f n) volume)
    (hs : Summable (fun n => ∫ t, f n t))
    (he : ∀ᵐ t ∂volume,
      Integrable (fun y => F (t,y)^2) (sphereMeasure R) ∧
      HasSum (fun n => f n t) (∫ y, F (t,y)^2 ∂sphereMeasure R)) :
    Integrable (fun p => F p ^ 2) (cylMeasure R) ∧
    (∫ p, F p ^ 2 ∂cylMeasure R) = ∑' n, ∫ t, f n t := by
  let g := fun t => ∫ y, F (t,y)^2 ∂sphereMeasure R
  have h2 : Measurable (fun p => F p ^ 2) := hm.pow_const _
  have hg : AEStronglyMeasurable g volume :=
    (h2.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  obtain ⟨hgi,hgs⟩ := integrate_series hg hn hi hs (he.mono fun _ h => h.2)
  have hf : Integrable (fun p => F p ^ 2) ((volume : Measure ℝ).prod (sphereMeasure R)) := by
    rw [integrable_prod_iff h2.aestronglyMeasurable]
    refine ⟨he.mono fun _ h => h.1,?_⟩
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using! hgi
  exact ⟨hf,(integral_prod _ hf).trans hgs⟩

namespace Harmonics

variable (H : Harmonics R)

def coord (f : Sphere3 R → ℝ) (j : ℕ) (i : Fin (2*j+1)) :=
  ∫ y, f y * H.Y j y i ∂sphereMeasure R

def Complete : Prop :=
  ∀ f : Sphere3 R → ℝ, MemLp f 2 (sphereMeasure R) →
    HasSum (fun j => ∑ i, H.coord f j i ^ 2) (∫ y, f y ^ 2 ∂sphereMeasure R)

end Harmonics
end Ordered.FiniteParts.Flux
end
