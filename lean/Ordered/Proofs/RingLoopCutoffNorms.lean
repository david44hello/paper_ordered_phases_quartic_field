-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeChaosLimit
public import Ordered.Proofs.MeridianApproxClosure

/-! Section 22. A centered Gaussian sequence converging in L² to a given
variable converges in all the norms needed for the fourth power. This gives
the limits of pairings with the second and fourth powers. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace Ordered.RingLoop
open MeridianApprox Longitude

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev four : ℝ≥0∞ := 2*2
abbrev eight : ℝ≥0∞ := 2*(2*2)

theorem eight_real : eight.toReal = ((8:ℕ):ℝ) := by
  simp only [eight,ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  norm_num

theorem eight_finite : eight ≠ ∞ := by
  unfold eight
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) (by norm_num))

theorem eight_pos : eight ≠ 0 := by
  unfold eight
  simp

instance : Fact ((1:ℝ≥0∞) ≤ four) := two_fact 2
instance : Fact ((1:ℝ≥0∞) ≤ eight) := two_fact four
instance : ENNReal.HolderTriple four four 2 := twice 2
instance : ENNReal.HolderTriple eight eight four := twice four

theorem eighth_norm {D : Ω → ℝ} (hm : Measurable D) {m : ℝ} (h : Mean μ (fun s => D s^8) m)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : m ≤ ε^8) :
    MemLp D eight μ ∧ eLpNorm D eight μ ≤ ENNReal.ofReal ε := by
  have he : (fun s => ‖D s‖ ^ eight.toReal) = fun s => D s^8 := by
    funext s
    rw [eight_real,rpow_natCast,Real.norm_eq_abs,(by decide : Even 8).pow_abs]
  have hd : MemLp D eight μ := by
    rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable eight_pos eight_finite,he]
    exact h.integrable
  refine ⟨hd,?_⟩
  rw [hd.eLpNorm_eq_integral_rpow_norm eight_pos eight_finite,he,h.value]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ m := by
    rw [← h.value]
    exact integral_nonneg fun s => (by decide : Even 8).pow_nonneg _
  refine (rpow_le_rpow h0 hb (by positivity)).trans (le_of_eq ?_)
  rw [eight_real]
  exact pow_rpow_inv_natCast hε (by norm_num)

theorem second_norm {D : Ω → ℝ} (h : MemLp D 2 μ) :
    eLpNorm D 2 μ = ENNReal.ofReal √(∫ s, D s^2 ∂μ) := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,rpow_ofNat,Real.norm_eq_abs,sq_abs]
  rw [sqrt_eq_rpow,one_div]

theorem second_tendsto {D : ℕ → Ω → ℝ} (h : ∀ l, MemLp (D l) 2 μ)
    (ht : Tendsto (fun l => ∫ s, D l s^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun l => eLpNorm (D l) 2 μ) atTop (𝓝 0) := by
  simp_rw [fun l => second_norm (h l)]
  simpa using ENNReal.tendsto_ofReal ((continuous_sqrt.tendsto 0).comp ht)

/-- Differences are centered Gaussian and the sequence has the L² limit ψ. -/
structure Approach (μ : Measure Ω) (φ : ℕ → Ω → ℝ) (ψ : Ω → ℝ) : Prop where
  meas : ∀ l, Measurable (φ l)
  limit : MemLp ψ eight μ
  measurable : Measurable ψ
  gauss : ∀ l m, ∃ v : ℝ≥0, HasLaw (fun s => φ l s - φ m s) (gaussianReal 0 v) μ
  single : ∀ l, ∃ v : ℝ≥0, HasLaw (φ l) (gaussianReal 0 v) μ
  tendsto : Tendsto (fun l => ∫ s, (φ l s - ψ s)^2 ∂μ) atTop (𝓝 0)

theorem gauss_eighth {D : Ω → ℝ} {v : ℝ≥0} (h : HasLaw D (gaussianReal 0 v) μ) :
    Mean μ (fun s => D s^8) (105 * (∫ s, D s^2 ∂μ)^4) := by
  have h2 : (∫ s, D s^2 ∂μ) = v := by
    rw [(gaussian_moment h 2).value]
    simp [gaussMoment]
  rw [h2]
  refine (gaussian_moment h 8).congr (fun _ => rfl) ?_
  norm_num [gaussMoment]
  ring

namespace Approach
variable {φ : ℕ → Ω → ℝ} {ψ : Ω → ℝ} (h : Approach μ φ ψ)
include h

theorem mem (l : ℕ) : MemLp (φ l) eight μ := by
  obtain ⟨v,hv⟩ := h.single l
  have hm := gauss_eighth hv
  let a := 105 * (∫ s, φ l s^2 ∂μ)^4
  have ha : 0 ≤ a := by unfold a; positivity
  refine (eighth_norm (h.meas l) hm (ε := a+1) (by positivity) ?_).1
  change a ≤ (a+1)^8
  exact (by linarith : a ≤ a+1).trans (le_self_pow₀ (by linarith) (by norm_num))

theorem two_le : (2:ℝ≥0∞) ≤ eight := by
  unfold eight
  exact le_mul_of_one_le_right zero_le (by norm_num)

theorem mem_two (l : ℕ) : MemLp (φ l) 2 μ := (h.mem l).mono_exponent h.two_le
theorem limit_two : MemLp ψ 2 μ := h.limit.mono_exponent h.two_le

theorem norm_two : Tendsto (fun l => eLpNorm (φ l - ψ) 2 μ) atTop (𝓝 0) :=
  second_tendsto (D := fun l => φ l - ψ) (fun l => (h.mem_two l).sub h.limit_two) h.tendsto

theorem norm_eight : Tendsto (fun l => eLpNorm (φ l - ψ) eight μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e,he,hle⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl|ht
    · exact ⟨1,one_pos,le_top⟩
    · exact ⟨ε.toReal,ENNReal.toReal_pos hε.ne' ht,(ENNReal.ofReal_toReal ht).le⟩
  let η := e^2/16
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.tendsto.eventually (gt_mem_nhds hη))
  obtain ⟨m,hm,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    h.norm_two).exists_seq_tendsto_ae
  filter_upwards [eventually_ge_atTop N] with l hl
  refine le_trans ?_ hle
  refine Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter ℕ)) (f := fun j => φ l - φ (m j))
    ?_ (fun j => ((h.meas l).sub (h.meas _)).aestronglyMeasurable)
    ((h.meas l).sub h.measurable).aestronglyMeasurable ?_
  · filter_upwards [hm.tendsto_atTop.eventually_ge_atTop N] with j hj
    obtain ⟨v,hv⟩ := h.gauss l (m j)
    refine (eighth_norm ((h.meas l).sub (h.meas (m j))) (gauss_eighth hv) he.le ?_).2
    have i1 := ((h.mem_two l).sub h.limit_two).integrable_sq
    have i2 := ((h.mem_two (m j)).sub h.limit_two).integrable_sq
    have hb : (∫ s, (φ l s - φ (m j) s)^2 ∂μ) ≤ 4*η := by
      refine (integral_mono ((h.mem_two l).sub (h.mem_two (m j))).integrable_sq
        ((i1.const_mul 2).add (i2.const_mul 2)) (fun s => ?_)).trans ?_
      · change (φ l s - φ (m j) s)^2 ≤ 2*(φ l s - ψ s)^2 + 2*(φ (m j) s - ψ s)^2
        nlinarith [sq_nonneg (φ l s - ψ s + (φ (m j) s - ψ s))]
      · rw [integral_add' (i1.const_mul 2) (i2.const_mul 2),integral_const_mul,integral_const_mul]
        have a1 := hN l hl
        have a2 := hN (m j) hj
        simp only [Pi.sub_apply]
        linarith
    have h0 : 0 ≤ ∫ s, (φ l s - φ (m j) s)^2 ∂μ := integral_nonneg fun s => sq_nonneg _
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hb 4) (by norm_num)).trans ?_
    unfold η
    have hp : 0 ≤ e^8 := by positivity
    rw [show 105 * (4*(e^2/16))^4 = (105/256)*e^8 by ring]
    linarith
  · filter_upwards [ha] with s hs
    exact tendsto_const_nhds.sub hs

theorem lp_eight : Tendsto (fun l => (h.mem l).toLp _) atTop (𝓝 (h.limit.toLp _)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h.mem _ h.limit).mpr h.norm_eight

/-- Pairings with the fourth power. -/
theorem pair_fourth (f : Lp ℝ 2 μ) :
    Tendsto (fun l => ∫ s, f s * φ l s^4 ∂μ) atTop (𝓝 (∫ s, f s * ψ s^4 ∂μ)) := by
  let sq₁ (u : Lp ℝ eight μ) := prodLp μ eight eight four u u
  let fo (u : Lp ℝ eight μ) := prodLp μ four four 2 (sq₁ u) (sq₁ u)
  have hc : Continuous fo := by
    unfold fo sq₁
    fun_prop
  have he {χ : Ω → ℝ} (hχ : MemLp χ eight μ) : ⟪f,fo (hχ.toLp _)⟫_ℝ = ∫ s, f s * χ s^4 ∂μ := by
    have hi := GaussianSites.eval_inner (X := ⟨Ω,μ,fun _ => 0,fun _ _ => 0,measurable_const,
      fun _ => measurable_const⟩) f (fo (hχ.toLp _))
    refine hi.trans (integral_congr_ae ?_)
    filter_upwards [prodLp_ae (r := 2) (sq₁ (hχ.toLp _)) (sq₁ (hχ.toLp _)),
      prodLp_ae (r := four) (hχ.toLp _) (hχ.toLp _),hχ.coeFn_toLp] with s h1 h2 h3
    rw [h1,h2,h3]
    ring
  have ht := (hc.tendsto _).comp h.lp_eight
  have hp := (tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) ht
  simpa only [Function.comp_def,he] using hp

theorem pair_second (f : Lp ℝ 2 μ) :
    Tendsto (fun l => ∫ s, f s * φ l s^2 ∂μ) atTop (𝓝 (∫ s, f s * ψ s^2 ∂μ)) := by
  let one : Lp ℝ four μ := (memLp_const (1:ℝ)).toLp _
  let sq₁ (u : Lp ℝ eight μ) := prodLp μ four four 2 (prodLp μ eight eight four u u) one
  have hc : Continuous sq₁ := by
    unfold sq₁
    fun_prop
  have h1' : ⇑one =ᵐ[μ] fun _ => (1:ℝ) := MemLp.coeFn_toLp _
  have he {χ : Ω → ℝ} (hχ : MemLp χ eight μ) : ⟪f,sq₁ (hχ.toLp _)⟫_ℝ = ∫ s, f s * χ s^2 ∂μ := by
    have hi := GaussianSites.eval_inner (X := ⟨Ω,μ,fun _ => 0,fun _ _ => 0,measurable_const,
      fun _ => measurable_const⟩) f (sq₁ (hχ.toLp _))
    refine hi.trans (integral_congr_ae ?_)
    filter_upwards [prodLp_ae (r := 2) (prodLp μ eight eight four (hχ.toLp _) (hχ.toLp _)) one,
      prodLp_ae (r := four) (hχ.toLp _) (hχ.toLp _),hχ.coeFn_toLp,h1'] with s h1 h2 h3 h4
    rw [h1,h2,h3,h4]
    ring
  have ht := (hc.tendsto _).comp h.lp_eight
  have hp := (tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) ht
  simpa only [Function.comp_def,he] using hp

/-- The variances converge. -/
theorem variance_tendsto :
    Tendsto (fun l => ∫ s, φ l s^2 ∂μ) atTop (𝓝 (∫ s, ψ s^2 ∂μ)) := by
  let one : Lp ℝ 2 μ := (memLp_const (1:ℝ)).toLp _
  have h1 : ⇑one =ᵐ[μ] fun _ => (1:ℝ) := MemLp.coeFn_toLp _
  have he (χ : Ω → ℝ) : (∫ s, one s * χ s^2 ∂μ) = ∫ s, χ s^2 ∂μ :=
    integral_congr_ae (h1.mono fun s hs => by dsimp only; rw [hs,one_mul])
  simpa only [he] using h.pair_second one

end Approach
end Ordered.RingLoop
end
