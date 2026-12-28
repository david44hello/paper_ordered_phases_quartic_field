-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApprox

/-! §22. Equal-time identification after smearing. We use the Laplace
integrand away from both ends of the angular strip for a uniform bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}
open scoped Real
variable {I D : Type} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  [CompactSpace D] [Nonempty D] (σ : Measure D) [IsFiniteMeasure σ]

open MeridianDensity.Rings.TimeSpectrum

section
variable (P : Rings E) (x y : E)

theorem half_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ (t : ℝ) (z : ℂ), δ ≤ z.re →
      ‖∫ ξ, P.spectrum.half x y t z ξ‖ ≤ M := by
  let C := prefactor P.scale * (2 / δ)^2
  have hC : 0 ≤ C := mul_nonneg (prefactor_pos P.scale_pos).le (sq_nonneg _)
  have hi : Integrable (fun ξ => ∑ _ : Index E, majorant P x y ξ * C) :=
    integrable_finsetSum _ fun _ _ => (majorant_int x y P).mul_const C
  refine ⟨_,fun t z hz => norm_integral_le_of_norm_le hi (ae_of_all _ fun ξ =>
    norm_sum_le_of_le _ (fun j _ => ?_))⟩
  exact (Branch.estimates_of_lower P.scale_pos (P.spectrum.first_bound ξ j) hδ hz).1.trans
    (mul_le_mul_of_nonneg_right (P.spectrum.dominated x y t ξ j) hC)

theorem image_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ (t z : ℝ), δ ≤ z → δ ≤ 2*π-z →
      ‖P.spectrum.image x y t z‖ ≤ M := by
  obtain ⟨M,hM⟩ := half_bound P x y hδ
  refine ⟨M+M,fun t z hz hz' => ?_⟩
  have hz₁ : δ ≤ (z:ℂ).re := hz
  have hz₂ : δ ≤ ((2:ℂ)*π-z).re := by simpa using hz'
  have h₁ := P.spectrum.half_int x y t (hδ.trans_le hz₁)
  have h₂ := P.spectrum.half_int x y t (hδ.trans_le hz₂)
  unfold TimeSpectrum.image
  simp_rw [P.spectrum.imageTerm_split]
  rw [integral_add h₁ h₂]
  exact (norm_add_le _ _).trans (add_le_add (hM t _ hz₁) (hM t _ hz₂))

end

variable (s : Smears P I D)

omit [MeasurableSpace D] [BorelSpace D] [FiniteDimensional ℂ E] in
theorem lon_bounds : ∃ δ : ℝ, 0 < δ ∧
    ∀ p : D × D, δ ≤ s.longitude p ∧ δ ≤ 2*π-s.longitude p := by
  let f := fun p => min (s.longitude p) (2*π-s.longitude p)
  have hc : Continuous f := by unfold f Smears.longitude; fun_prop
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  refine ⟨f p,lt_min (add_pos (s.inside _).1 (s.inside _).1) ?_,fun q =>
    le_min_iff.mp (hp (mem_univ q))⟩
  unfold Smears.longitude
  linarith [(s.inside p.1).2,(s.inside p.2).2]

theorem average_limit (i j : I) :
    Tendsto (fun t : ℝ => ∫ p, s.amp i j p *
      series (P.coeff (s.ring i) (s.ring j) t) (s.longitude p) ∂σ.prod σ)
      (𝓝[>] 0) (𝓝 (∫ p, s.amp i j p *
        P.spectrum.image (s.ring i) (s.ring j) 0 (s.longitude p) ∂σ.prod σ)) := by
  obtain ⟨δ,hδ,hs⟩ := lon_bounds s
  obtain ⟨M,hM⟩ := image_bound P (s.ring i) (s.ring j) hδ
  have hz (p : D × D) : (s.longitude p : ℂ) ∈ MeridianDensity.slab :=
    real_mem_slab ⟨hδ.trans_le (hs p).1,by linarith [(hs p).2]⟩
  let G (t : ℝ) (p : D × D) :=
    s.amp i j p * P.spectrum.image (s.ring i) (s.ring j) t (s.longitude p)
  have hg (t : ℝ) : Continuous (G t) := by
    apply Continuous.mul
    · unfold Smears.amp; fun_prop
    exact (P.spectrum.image_analytic _ _ _).continuousOn.comp_continuous
      (by unfold Smears.longitude; fun_prop) hz
  have ht : Tendsto (fun t => ∫ p, G t p ∂σ.prod σ) (𝓝[>] 0)
      (𝓝 (∫ p, G 0 p ∂σ.prod σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := G) (f := G 0)
      (fun p => ‖s.amp i j p‖ * M)
      (Eventually.of_forall fun t => (hg t).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun p => ?_)
      ((s.amp_int σ i j).norm.mul_const M) (ae_of_all _ fun p => ?_)
    · unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM t _ (hs p).1 (hs p).2) (norm_nonneg _)
    · exact ((P.spectrum.time_continuous (s.ring i) (s.ring j) (hz p)).tendsto 0
        |>.mono_left nhdsWithin_le_nhds).const_mul _
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  unfold G
  rw [P.spectrum.shifted _ _ _ (hz p) (by
    rw [Complex.ofReal_im,abs_zero]
    exact div_pos (abs_pos.mpr (ne_of_gt ht)) P.positive)]

end Ordered.MeridianApprox.FreeIntervals
end
