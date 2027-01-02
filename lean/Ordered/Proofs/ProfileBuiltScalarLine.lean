-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarValues
public import Mathlib.MeasureTheory.Function.Floor

/-! The line rows under the exclusion. One period of the sum over all time images, outside a chord ball, differs from the whole line outside the same ball by a term that vanishes with the ball. The odd part of the volume change integrates to zero, by the reflection of the time at the base point. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open FiniteParts FiniteParts.Flux Curvature Charts

section Line
variable {R : ℝ} (K : Resolution R) (c : Cyl R)

theorem line_powers {η : ℝ} (hη : 0 < η) (m : ℕ) :
    IntegrableOn (fun b => K.C c b ^ (m+2)) {b | η < chord c b} (cylMeasure R) := by
  have hm : MeasurableSet {b | η < chord c b} := measurableSet_lt measurable_const (chord_at c)
  let M := 1/(4*π*η) + 1/(2*π)*R⁻¹^2
  refine ((K.norm c).1.integrableOn.const_mul (M^m)).mono'
    ((K.meas c).pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hm] with b hb
  have h0 : 0 < chord c b := hη.trans hb
  have h1 : |K.C c b - yukawaG (chord c b)| ≤ 1/(2*π)*R⁻¹^2 := K.physical.sup c b h0
  have h2 : yukawaG (chord c b) ≤ 1/(4*π*η) := by
    unfold yukawaG
    exact div_le_div₀ zero_le_one (exp_le_one_iff.mpr (by linarith)) (by positivity)
      (mul_le_mul_of_nonneg_left hb.le (by positivity))
  have h3 : K.C c b ≤ M := by
    change _ ≤ 1/(4*π*η) + 1/(2*π)*R⁻¹^2
    linarith [(abs_le.mp h1).2]
  have h4 := K.positive c b
  rw [Real.norm_of_nonneg (pow_nonneg h4 _),pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h4 h3 m) (sq_nonneg _)

/-- The rows do not depend on the base point. -/
theorem line_base (η : ℝ) (m : ℕ) : (∫ b in {b | η < chord c b}, K.C c b ^ m ∂cylMeasure R) =
    ∫ b in {b | η < chord K.base b}, K.C K.base b ^ m ∂cylMeasure R := by
  let r := exchange c K.base
  have h := (exchange_preserves K.physical.pos c K.base).setIntegral_preimage_emb r.measurableEmbedding
    (fun b => K.C K.base b ^ m) {b | η < chord K.base b}
  rw [← h]
  have hd (b : Cyl R) : chord K.base (r b) = chord c b := by
    have := exchange_distance c K.base c b
    rwa [exchange_p] at this
  have hC (b : Cyl R) : K.C K.base (r b) = K.C c b := by
    have := K.physical.exchange_green c K.base c b
    rw [exchange_p] at this
    exact this
  have hs : r ⁻¹' {b | η < chord K.base b} = {b | η < chord c b} := by
    ext b
    change η < chord K.base (r b) ↔ η < chord c b
    rw [hd]
  change _ = ∫ b in r ⁻¹' {b | η < chord K.base b}, K.C K.base (r b) ^ m ∂cylMeasure R
  rw [hs]
  simp only [hC]

/-- The odd part vanishes. -/
theorem line_odd (φ : ℝ → ℝ) (η : ℝ) : (∫ b in {b | η < chord c b},
    K.C c b ^ 4 * (φ b.1 - φ (2*c.1-b.1)) ∂cylMeasure R) = 0 := by
  let r : Cyl R ≃ᵐ Cyl R := (MeasurableEquiv.subLeft (2*c.1)).prodCongr (MeasurableEquiv.refl _)
  have hr : MeasurePreserving r (cylMeasure R) (cylMeasure R) :=
    (Measure.measurePreserving_sub_left volume (2*c.1)).prod (MeasurePreserving.id _)
  have hrc : (2*c.1-c.1,c.2) = c := Prod.ext (by dsimp; ring) rfl
  have hC (b : Cyl R) : K.C c (r b) = K.C c b := by
    have h := K.physical.reverse (2*c.1) c b
    rw [hrc] at h
    exact h
  have hd (b : Cyl R) : chord c (r b) = chord c b := by
    change cylDist R (2*c.1-b.1-c.1) (c.2:E3) (b.2:E3) = cylDist R (b.1-c.1) (c.2:E3) (b.2:E3)
    unfold cylDist cylDistSq
    rw [show 2*c.1-b.1-c.1 = -(b.1-c.1) by ring,neg_div,sinh_neg,neg_sq]
  let S := {b | η < chord c b}
  let g : Cyl R → ℝ := fun b => K.C c b ^ 4 * (φ b.1 - φ (2*c.1-b.1))
  have hs : r ⁻¹' S = S := by
    ext b
    change η < chord c (r b) ↔ η < chord c b
    rw [hd]
  have h := hr.setIntegral_preimage_emb r.measurableEmbedding g S
  rw [hs] at h
  have hg (b : Cyl R) : g (r b) = -g b := by
    change K.C c (r b) ^ 4 * (φ (2*c.1-b.1) - φ (2*c.1-(2*c.1-b.1))) = -(K.C c b ^ 4 * _)
    rw [hC,sub_sub_cancel]
    ring
  simp only [hg,integral_neg] at h
  change (∫ b in S, g b ∂cylMeasure R) = 0
  linarith

end Line

section Unfold
variable {R T : ℝ}

/-- The point of the first period. -/
def wrapTime (T : ℝ) (q : Cyl R) : Cyl R := (Int.fract (q.1/T)*T,q.2)

theorem wrap_measurable (T : ℝ) : Measurable (wrapTime (R := R) T) :=
  ((measurable_fract.comp (measurable_fst.div_const T)).mul_const T).prodMk measurable_snd

theorem wrap_turn (hT : 0 < T) {q : Cyl R} (hq : q.1 ∈ Ico 0 T) (l : ℤ) :
    wrapTime T (turn T l q) = q := by
  refine Prod.ext ?_ rfl
  change Int.fract ((q.1+l*T)/T)*T = q.1
  rw [add_div,mul_div_cancel_right₀ _ hT.ne',Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨div_nonneg hq.1 hT.le,(div_lt_one hT).mpr hq.2⟩,div_mul_cancel₀ _ hT.ne']

/-- Outside a chord ball around a point of the first period, the images over one period
and the whole line differ by a vanishing term. -/
theorem line_unfold (hR : 0 < R) (hT : 0 < T) {c : Cyl R} (h0 : 0 < c.1) (h1 : c.1 < T) {h : Cyl R → ℝ}
    (hi : ∀ η : ℝ, 0 < η → IntegrableOn h {q | η < chord c q} (cylMeasure R)) :
    (∀ η : ℝ, 0 < η → IntegrableOn (fun q => ∑' l : ℤ, h (turn T l q))
      ((Ico 0 T ×ˢ univ) ∩ {q | η < chord c q}) (cylMeasure R)) ∧
    Tendsto (fun η => (∫ q in (Ico 0 T ×ˢ univ) ∩ {q | η < chord c q}, ∑' l : ℤ, h (turn T l q)
      ∂cylMeasure R) - ∫ q in {q | η < chord c q}, h q ∂cylMeasure R) (𝓝[>] 0) (𝓝 0) := by
  let μ := cylMeasure R
  let N : Set (Cyl R) := Ico 0 T ×ˢ univ
  have hN : MeasurableSet N := measurableSet_Ico.prod .univ
  let δ := min c.1 (T-c.1)
  have hδ : 0 < δ := lt_min h0 (by linarith)
  have hout {q : Cyl R} (hq : q ∉ N) : δ ≤ chord c q := by
    have hq' : q.1 < 0 ∨ T ≤ q.1 := by
      by_contra! hn
      exact hq ⟨⟨hn.1,hn.2⟩,trivial⟩
    refine le_trans ?_ (abs_time_le_cylDist hR (q.1-c.1) (c.2:E3) (q.2:E3))
    rcases hq' with hq' | hq'
    · exact (min_le_left _ _).trans (by rw [abs_of_neg (by linarith)]; linarith)
    · exact (min_le_right _ _).trans (by rw [abs_of_nonneg (by linarith)]; linarith)
  let d : Cyl R → ℝ := chord c
  let d' : Cyl R → ℝ := fun q => chord c (wrapTime T q)
  have hd : Measurable d := chord_at c
  have hd' : Measurable d' := (chord_at c).comp (wrap_measurable T)
  have hin {q : Cyl R} (hq : q ∈ N) (l : ℤ) : d' (turn T l q) = d q :=
    congrArg (chord c) (wrap_turn hT hq.1 l)
  have hin' {q : Cyl R} (hq : q ∈ N) : d' q = d q := by
    have := hin hq 0
    rwa [show turn T 0 q = q by simp [turn]] at this
  have hS (η : ℝ) : MeasurableSet {q | η < d q} := measurableSet_lt measurable_const hd
  have hS' (η : ℝ) : MeasurableSet {q | η < d' q} := measurableSet_lt measurable_const hd'
  have hsub {η : ℝ} (hη : 0 < η) : {q | η < d' q} ⊆ {q | min η δ/2 < d q} := by
    intro q hq
    have hm : 0 < min η δ := lt_min hη hδ
    change min η δ/2 < d q
    by_cases hqN : q ∈ N
    · rw [← hin' hqN]
      exact (by linarith [min_le_left η δ] : min η δ/2 < η).trans hq
    · exact (by linarith [min_le_right η δ] : min η δ/2 < δ).trans_le (hout hqN)
  have hi' {η : ℝ} (hη : 0 < η) : IntegrableOn h {q | η < d' q} μ :=
    (hi _ (half_pos (lt_min hη hδ))).mono_set (hsub hη)
  have key {η : ℝ} (hη : 0 < η) : IntegrableOn (fun q => ∑' l : ℤ, h (turn T l q)) (N ∩ {q | η < d q}) μ ∧
      (∫ q in N ∩ {q | η < d q}, ∑' l : ℤ, h (turn T l q) ∂μ) = ∫ q in {q | η < d' q}, h q ∂μ := by
    let g := {q | η < d' q}.indicator h
    obtain ⟨-,g1,g2⟩ := unfold_time hT ((integrable_indicator_iff (hS' η)).mpr (hi' hη))
    have hg : ∀ q ∈ N, (∑' l : ℤ, g (turn T l q)) =
        {q | η < d q}.indicator (fun q => ∑' l : ℤ, h (turn T l q)) q := by
      intro q hq
      by_cases hq' : η < d q
      · rw [indicator_of_mem (show q ∈ {q | η < d q} from hq')]
        exact tsum_congr fun l => indicator_of_mem
          (show turn T l q ∈ {q | η < d' q} from hq'.trans_eq (hin hq l).symm) h
      · rw [indicator_of_notMem (show q ∉ {q | η < d q} from hq')]
        refine (tsum_congr fun l => ?_).trans tsum_zero
        exact indicator_of_notMem (show turn T l q ∉ {q | η < d' q} from fun h' =>
          hq' (lt_of_lt_of_eq h' (hin hq l))) h
    constructor
    · have e : IntegrableOn ({q | η < d q}.indicator (fun q => ∑' l : ℤ, h (turn T l q))) N μ :=
        IntegrableOn.congr_fun g1 hg hN
      have := (integrable_indicator_iff (hS η)).mp e
      rwa [IntegrableOn,Measure.restrict_restrict (hS η),inter_comm] at this
    · rw [← setIntegral_indicator (hS η),← setIntegral_congr_fun hN hg]
      exact g2.trans (integral_indicator (hS' η))
  refine ⟨fun η hη => (key hη).1,?_⟩
  have hrange : ∀ᵐ q ∂μ, 0 < d' q := by
    have hc : (range fun l : ℤ => c.1 + l*T).Countable := countable_range _
    have h2 : ∀ᵐ q ∂μ, q.1 ∉ range fun l : ℤ => c.1 + l*T :=
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := sphereMeasure R)).ae (hc.ae_notMem volume)
    filter_upwards [h2] with q hq
    refine lt_of_le_of_ne (cylDist_nonneg _ _ _ _) fun he => hq ?_
    have h3 := abs_time_le_cylDist hR ((wrapTime T q).1-c.1) (c.2:E3) ((wrapTime T q).2:E3)
    change _ ≤ d' q at h3
    rw [← he] at h3
    have h4 : Int.fract (q.1/T)*T = c.1 := sub_eq_zero.mp (abs_nonpos_iff.mp h3)
    refine ⟨⌊q.1/T⌋,?_⟩
    have h5 := Int.fract_add_floor (q.1/T)
    change c.1 + (⌊q.1/T⌋:ℝ)*T = q.1
    rw [← h4,← add_mul,h5,div_mul_cancel₀ _ hT.ne']
  have hNc : IntegrableOn h Nᶜ μ := (hi (δ/2) (half_pos hδ)).mono_set
    fun q hq => (half_lt_self hδ).trans_le (hout hq)
  have hl := removal (μ := μ.restrict Nᶜ) hd' (show IntegrableOn h {q | 0 < d' q} (μ.restrict Nᶜ) from
    Integrable.integrableOn hNc)
  have he0 : (∫ q in {q | 0 < d' q}, h q ∂μ.restrict Nᶜ) = ∫ q in Nᶜ, h q ∂μ := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae hrange)]
  rw [he0] at hl
  have hz := hl.sub_const (∫ q in Nᶜ, h q ∂μ)
  rw [sub_self] at hz
  refine hz.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
  change _ = (∫ q in N ∩ {q | η < d q}, ∑' l : ℤ, h (turn T l q) ∂μ) - ∫ q in {q | η < d q}, h q ∂μ
  rw [(key hη.1).2,Measure.restrict_restrict (hS' η)]
  have a1 := integral_inter_add_sdiff hN (hi' hη.1)
  have a2 := integral_inter_add_sdiff hN (hi η hη.1)
  change _ = ∫ q in {q | η < d q}, h q ∂μ at a2
  have b1 : {q | η < d' q} ∩ N = {q | η < d q} ∩ N := by
    ext q
    constructor
    · rintro ⟨h2,h3⟩; exact ⟨lt_of_lt_of_eq h2 (hin' h3),h3⟩
    · rintro ⟨h2,h3⟩; exact ⟨lt_of_lt_of_eq h2 (hin' h3).symm,h3⟩
  have b2 : {q | η < d q} \ N = Nᶜ := by
    ext q
    exact ⟨fun h2 => h2.2,fun h2 => ⟨hη.2.trans_le (hout h2),h2⟩⟩
  rw [← a1,← a2,b1]
  change (∫ q in {q | η < d' q} ∩ Nᶜ, h q ∂μ) - _ = _ + (∫ q in {q | η < d' q} ∩ Nᶜ, h q ∂μ) -
    ((∫ q in {q | η < chord c q} ∩ N, h q ∂μ) + ∫ q in {q | η < chord c q} \ N, h q ∂μ)
  rw [show {q | η < chord c q} \ N = Nᶜ from b2]
  ring

end Unfold

end Ordered.Profile.Built
end
