-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopCutoffJoined

/-! Section 22. The half polynomials of the three basic vertices and the
finite cutoff data of every combination with a strictly positive quartic
coefficient. The full energies are the sharp longitude cutoffs. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity.Rings
open RingModes Longitude

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

/-- Integrals over the slice sphere of the Wick powers at the cutoff l. -/
def quarticFull (l : ℕ) (s : OU.State) : ℝ :=
  ∑ i, Charts.Latitude.weight R i * ∫ θ in (0:ℝ)..2*π,
    wick₄ (P.M.contVariance l (P.data.x i)) (field P l s i θ)
def cubeFull (l : ℕ) (s : OU.State) : ℝ :=
  ∑ i, Charts.Latitude.weight R i * P.Jc unitWeight i 0 * ∫ θ in (0:ℝ)..2*π,
    wick₂ (P.M.contVariance l (P.data.x i)) (field P l s i θ)
def squareFull (l : ℕ) (s : OU.State) : ℝ :=
  ∑ i, Charts.Latitude.weight R i * ∫ θ in (0:ℝ)..2*π,
    wick₂ (P.M.contVariance l (P.data.x i)) (field P l s i θ)

/-- The same combination of the half and of the full sharp cutoffs. -/
def halfMix [NeZero n] (α β γ : ℝ) (l : ℕ) (s : OU.State) : ℝ :=
  α * sharp P (unitFourth R n) l s + β * sharp P (unitCube P) l s +
    γ * sharp P (unitSquare R n) l s
def fullMix (α β γ : ℝ) (l : ℕ) (s : OU.State) : ℝ :=
  α * quarticFull P l s + β * cubeFull P l s + γ * squareFull P l s

theorem full_split [NeZero n] (α β γ : ℝ) (l : ℕ) (s : OU.State) :
    letI := rank_ne P.rings
    fullMix P α β γ l s = halfMix P α β γ l s + halfMix P α β γ l (OU.reflect (Ring n) s) := by
  let _ := rank_ne P.rings
  have h1 := fourth_split P l s
  have h2 := square_split P (fun i => Charts.Latitude.weight R i * P.Jc unitWeight i 0) l s
  have h3 := square_split P (Charts.Latitude.weight R) l s
  unfold fullMix halfMix quarticFull cubeFull squareFull
  rw [h1,h2,h3]
  unfold unitCube unitSquare
  ring

theorem full_rotate (α β γ : ℝ) (l : ℕ) (r : ℝ) (s : OU.State) :
    letI := rank_ne P.rings
    fullMix P α β γ l (OU.rotate (Ring n) r s) = fullMix P α β γ l s := by
  let _ := rank_ne P.rings
  unfold fullMix quarticFull cubeFull squareFull
  simp only [circle_rotate P (wick₄ _),circle_rotate P (wick₂ _)]

theorem halfMix_measurable [NeZero n] (α β γ : ℝ) (l : ℕ) : Measurable (halfMix P α β γ l) :=
  (((total_meas P _ l _).const_mul α).add ((total_meas P _ l _).const_mul β)).add
    ((total_meas P _ l _).const_mul γ)

variable [NeZero n]

def sharpLp (a c : Fin n → ℝ) (l : ℕ) : Lp ℝ 2 OU.μ :=
  (total_mem P Symbol.one l (ring_bounded a c).choose_spec).toLp _

theorem sharpLp_ae (a c : Fin n → ℝ) (l : ℕ) :
    ⇑(sharpLp P a c l) =ᵐ[OU.μ] sharp P (ringVertex a c) l := MemLp.coeFn_toLp _

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {Q : MeridianDensity.Rings E} (S : MeridianApprox.Slice Q OU.μ ι)

/-- One family of half polynomials for the three basic vertices. -/
structure Thirds where
  fourth : Lp ℝ 2 OU.μ
  cube : Lp ℝ 2 OU.μ
  square : Lp ℝ 2 OU.μ
  polyF : ℕ → S.Half
  polyC : ℕ → S.Half
  polyS : ℕ → S.Half
  sharpF : Tendsto (sharpLp P (Charts.Latitude.weight R) (fun _ => 0)) atTop (𝓝 fourth)
  sharpC : Tendsto (sharpLp P (fun _ => 0)
    (fun i => Charts.Latitude.weight R i * P.Jc unitWeight i 0)) atTop (𝓝 cube)
  sharpS : Tendsto (sharpLp P (fun _ => 0) (Charts.Latitude.weight R)) atTop (𝓝 square)
  halfF : Tendsto (fun l => halfLp (polyF l)) atTop (𝓝 fourth)
  halfC : Tendsto (fun l => halfLp (polyC l)) atTop (𝓝 cube)
  halfS : Tendsto (fun l => halfLp (polyS l)) atTop (𝓝 square)

variable {S}

theorem exists_thirds (h : Dense P S.X) : Nonempty (Thirds P S) := by
  obtain ⟨H1,g1,a1,b1⟩ := exists_half P h
    (ring_bounded (Charts.Latitude.weight R) (fun _ : Fin n => 0)).choose_spec
  obtain ⟨H2,g2,a2,b2⟩ := exists_half P h (ring_bounded (fun _ : Fin n => 0)
    (fun i => Charts.Latitude.weight R i * P.Jc unitWeight i 0)).choose_spec
  obtain ⟨H3,g3,a3,b3⟩ := exists_half P h
    (ring_bounded (fun _ : Fin n => 0) (Charts.Latitude.weight R)).choose_spec
  exact ⟨⟨H1,H2,H3,g1,g2,g3,a1,a2,a3,b1,b2,b3⟩⟩

namespace Thirds
variable {P} (Y : Thirds P S) (α β γ : ℝ)

def mix (l : ℕ) : S.Half :=
  ⟨(fun _ => α) * (Y.polyF l).val + (fun _ => β) * (Y.polyC l).val +
      (fun _ => γ) * (Y.polyS l).val,
    (((MeridianApprox.Poly.const α).mul (Y.polyF l).property).add
      ((MeridianApprox.Poly.const β).mul (Y.polyC l).property)).add
      ((MeridianApprox.Poly.const γ).mul (Y.polyS l).property)⟩

theorem mix_val (l : ℕ) (s : OU.State) : (Y.mix α β γ l).val s =
    α * (Y.polyF l).val s + β * (Y.polyC l).val s + γ * (Y.polyS l).val s := rfl

def top : Lp ℝ 2 OU.μ := α • Y.fourth + β • Y.cube + γ • Y.square

theorem mix_lp (l : ℕ) : halfLp (Y.mix α β γ l) =
    α • halfLp (Y.polyF l) + β • halfLp (Y.polyC l) + γ • halfLp (Y.polyS l) :=
  Lp.ext ((halfLp_ae _).trans (combined_ae (halfLp_ae (Y.polyF l)) (halfLp_ae (Y.polyC l))
    (halfLp_ae (Y.polyS l)) α β γ).symm)

theorem mix_tendsto : Tendsto (fun l => halfLp (Y.mix α β γ l)) atTop (𝓝 (Y.top α β γ)) := by
  simp only [mix_lp]
  exact combined_limit Y.halfF Y.halfC Y.halfS α β γ

def sharpMix (P : Model n R b) (α β γ : ℝ) (l : ℕ) : Lp ℝ 2 OU.μ :=
  α • sharpLp P (Charts.Latitude.weight R) (fun _ => 0) l +
    β • sharpLp P (fun _ => 0) (fun i => Charts.Latitude.weight R i * P.Jc unitWeight i 0) l +
    γ • sharpLp P (fun _ => 0) (Charts.Latitude.weight R) l

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E] in
theorem sharp_ae (l : ℕ) : ⇑(sharpMix P α β γ l) =ᵐ[OU.μ] halfMix P α β γ l :=
  combined_ae (sharpLp_ae P _ _ l) (sharpLp_ae P _ _ l) (sharpLp_ae P _ _ l) α β γ

theorem sharp_tendsto : Tendsto (sharpMix P α β γ) atTop (𝓝 (Y.top α β γ)) :=
  combined_limit Y.sharpF Y.sharpC Y.sharpS α β γ

/-- The half polynomials are asymptotic to the sharp half cutoffs. -/
theorem half_close : Tendsto (fun l => eLpNorm (fun s =>
    halfMix P α β γ (l+1) s - (Y.mix α β γ l).val s) 2 OU.μ) atTop (𝓝 0) :=
  common_limit ((Y.sharp_tendsto α β γ).comp (tendsto_add_atTop_nat 1)) (Y.mix_tendsto α β γ)
    (fun l => sharp_ae α β γ (l+1)) (fun l => halfLp_ae _)

theorem limit_close {V : OU.State → ℝ} (hV : ⇑(Y.top α β γ) =ᵐ[OU.μ] V) :
    Tendsto (fun l => eLpNorm (fun s => V s - halfMix P α β γ l s) 2 OU.μ) atTop (𝓝 0) :=
  common_limit (U := fun _ => Y.top α β γ) tendsto_const_nhds (Y.sharp_tendsto α β γ)
    (fun _ => hV) (fun l => sharp_ae α β γ l)

variable {α}

/-- The cutoff data of one vertex with positive quartic coefficient. -/
theorem corner (hc : Longitude.GaussianSites.DegreeFour)
    (hθ : letI := rank_ne P.rings; S.θ = OU.reflect (Ring n))
    (hr : letI := rank_ne P.rings; ∀ r, S.α r = OU.rotate (Ring n) r) (hα : 0 < α) :
    ∃ D : Cutoff S, ∀ l, D.half l = Y.mix α β γ l := by
  let _ := rank_ne P.rings
  have hs (l : ℕ) (s : OU.State) : halfMix P α β γ l s = sharp P (joined P α β γ) l s :=
    (joined_sharp P α β γ l s).symm
  have hm (l : ℕ) : Measurable (Y.mix α β γ l).val :=
    (Y.mix α β γ l).property.measurable S.gaussian.meas
  have hf (l : ℕ) (s : OU.State) : fullMix P α β γ (l+1) s -
      ((Y.mix α β γ l).val s + (Y.mix α β γ l).val (S.θ s)) =
      (halfMix P α β γ (l+1) s - (Y.mix α β γ l).val s) +
        (halfMix P α β γ (l+1) (S.θ s) - (Y.mix α β γ l).val (S.θ s)) := by
    rw [full_split,hθ]
    ring
  refine ⟨{ half := Y.mix α β γ
            cauchy := (Y.mix_tendsto α β γ).cauchySeq
            negative := fun l => halfMix P α β γ (l+1)
            measurable := fun l => halfMix_measurable P α β γ (l+1)
            close_negative := limit_measure (Y.half_close α β γ)
            uniform := fun t ht => ?_
            full := fun l => fullMix P α β γ (l+1)
            invariant := fun l r => ae_of_all _ fun s => ?_
            close_full := ?_ },fun _ => rfl⟩
  · obtain ⟨a,A,hp⟩ := ring_positive (a := fun i => α * Charts.Latitude.weight R i)
      (fun i => β * (Charts.Latitude.weight R i * P.Jc unitWeight i 0) +
        γ * Charts.Latitude.weight R i)
      (fun i => mul_pos hα (Charts.Latitude.weight_pos P.pos i))
    obtain ⟨C,hC⟩ := uniform_exp P (joined P α β γ) hc hp ht
    refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,fun l => ?_⟩
    simp only [hs]
    obtain ⟨h1,h2⟩ := hC (l+1) (by omega)
    exact exponential_norm h1 h2
  · change fullMix P α β γ (l+1) (S.α r s) = _
    rw [hr]
    exact full_rotate P α β γ (l+1) r s
  · simp only [hf]
    exact limit_measure (reflected_limit S.reflect (fun l =>
      ((halfMix_measurable P α β γ (l+1)).sub (hm l)).aestronglyMeasurable) (Y.half_close α β γ))

end Thirds
end Ordered.RingLoop
end
