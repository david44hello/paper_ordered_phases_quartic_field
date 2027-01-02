-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarUnfold

/-! The line triangle under the exclusion of three chord balls. One period of the sum over all pairs of time images differs from the line by a term that vanishes with the exclusion, since images of different periods stay away from the base point. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open FiniteParts FiniteParts.Flux Curvature

variable {R : ℝ} (K : Resolution R) (c : Cyl R)

/-- The three squared edges of a triangle with base c. -/
def lineEdges (p : Cyl R × Cyl R) : ℝ := K.C c p.1 ^ 2 * K.C p.1 p.2 ^ 2 * K.C p.2 c ^ 2
/-- The smallest of the three chords. -/
def lineLeast (c : Cyl R) (p : Cyl R × Cyl R) : ℝ := min (chord c p.1) (min (chord c p.2) (chord p.1 p.2))

theorem lineLeast_meas : Measurable (lineLeast c) :=
  ((chord_at c).comp measurable_fst).min (((chord_at c).comp measurable_snd).min (chord_meas R))

theorem lineEdges_meas : Measurable (lineEdges K c) :=
  ((((K.meas c).comp measurable_fst).pow_const 2).mul (K.joint.pow_const 2)).mul
    ((K.joint.comp (measurable_snd.prodMk measurable_const)).pow_const 2)

theorem lineEdges_nn (p : Cyl R × Cyl R) : 0 ≤ lineEdges K c p := by unfold lineEdges; positivity

/-- The kernel is bounded away from the diagonal. -/
theorem line_sup {η : ℝ} (hη : 0 < η) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a b : Cyl R, η < chord a b → K.C a b ≤ M := by
  refine ⟨1/(4*π*η) + 1/(2*π)*R⁻¹^2,by positivity,fun a b hb => ?_⟩
  have h1 : |K.C a b - yukawaG (chord a b)| ≤ 1/(2*π)*R⁻¹^2 := K.physical.sup a b (hη.trans hb)
  have h2 : yukawaG (chord a b) ≤ 1/(4*π*η) := by
    unfold yukawaG
    exact div_le_div₀ zero_le_one (exp_le_one_iff.mpr (by linarith [hη.trans hb])) (by positivity)
      (mul_le_mul_of_nonneg_left hb.le (by positivity))
  linarith [(abs_le.mp h1).2]

/-- Two squared edges are integrable on pairs. -/
theorem line_two : Integrable (fun p : Cyl R × Cyl R => K.C p.1 p.2 ^ 2 * K.C p.2 c ^ 2)
      ((cylMeasure R).prod (cylMeasure R)) ∧
    Integrable (fun p : Cyl R × Cyl R => K.C c p.1 ^ 2 * K.C p.1 p.2 ^ 2)
      ((cylMeasure R).prod (cylMeasure R)) := by
  have hm₁ : Measurable (fun p : Cyl R × Cyl R => K.C p.1 p.2 ^ 2) := K.joint.pow_const 2
  have hm₂ : Measurable (fun p : Cyl R × Cyl R => K.C p.1 p.2 ^ 2 * K.C p.2 c ^ 2) :=
    hm₁.mul ((K.joint.comp (measurable_snd.prodMk measurable_const)).pow_const 2)
  have hm₃ : Measurable (fun p : Cyl R × Cyl R => K.C c p.1 ^ 2 * K.C p.1 p.2 ^ 2) :=
    (((K.meas c).comp measurable_fst).pow_const 2).mul hm₁
  constructor
  · rw [integrable_prod_iff' hm₂.aestronglyMeasurable]
    constructor
    · refine ae_of_all _ fun y => ?_
      have h := (K.norm y).1.mul_const (K.C y c ^ 2)
      exact h.congr (ae_of_all _ fun x => by dsimp only; rw [K.sym x y])
    · have h := (K.norm c).1.const_mul (∫ q, K.C c q ^ 2 ∂cylMeasure R)
      refine h.congr (ae_of_all _ fun y => ?_)
      dsimp only
      have e : (∫ x, ‖K.C x y ^ 2 * K.C y c ^ 2‖ ∂cylMeasure R) = (∫ q, K.C y q ^ 2 ∂cylMeasure R) * K.C y c ^ 2 := by
        rw [← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (by positivity),K.sym x y]
      rw [e,(K.norm y).2,(K.norm c).2,K.sym y c]
  · rw [integrable_prod_iff hm₃.aestronglyMeasurable]
    constructor
    · exact ae_of_all _ fun x => (K.norm x).1.const_mul (K.C c x ^ 2)
    · have h := (K.norm c).1.mul_const (∫ q, K.C c q ^ 2 ∂cylMeasure R)
      refine h.congr (ae_of_all _ fun x => ?_)
      dsimp only
      have e : (∫ y, ‖K.C c x ^ 2 * K.C x y ^ 2‖ ∂cylMeasure R) = K.C c x ^ 2 * ∫ q, K.C x q ^ 2 ∂cylMeasure R := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]
      rw [e,(K.norm x).2,(K.norm c).2]

/-- The triangle is integrable if one free vertex is away from the base. -/
theorem line_far {η : ℝ} (hη : 0 < η) : IntegrableOn (lineEdges K c)
    {p | η < chord c p.1 ∨ η < chord c p.2} ((cylMeasure R).prod (cylMeasure R)) := by
  obtain ⟨M,hM,hb⟩ := line_sup K hη
  obtain ⟨h1,h2⟩ := line_two K c
  have hs : MeasurableSet {p : Cyl R × Cyl R | η < chord c p.1 ∨ η < chord c p.2} :=
    (measurableSet_lt measurable_const ((chord_at c).comp measurable_fst)).union
      (measurableSet_lt measurable_const ((chord_at c).comp measurable_snd))
  refine (((h1.const_mul (M^2)).add (h2.const_mul (M^2))).integrableOn).mono'
    (lineEdges_meas K c).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with p hp
  rw [Real.norm_of_nonneg (lineEdges_nn K c p)]
  change lineEdges K c p ≤ M^2*(K.C p.1 p.2 ^ 2 * K.C p.2 c ^ 2) + M^2*(K.C c p.1 ^ 2 * K.C p.1 p.2 ^ 2)
  have s (x : ℝ) := sq_nonneg x
  unfold lineEdges
  rcases hp with hp | hp
  · have h3 := pow_le_pow_left₀ (K.positive _ _) (hb _ _ hp) 2
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (s (K.C p.1 p.2)) (s (K.C p.2 c)))
    nlinarith [mul_nonneg (s M) (mul_nonneg (s (K.C c p.1)) (s (K.C p.1 p.2)))]
  · have h3 := pow_le_pow_left₀ (K.positive p.2 c) ((K.sym p.2 c).trans_le (hb _ _ hp)) 2
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (s (K.C c p.1)) (s (K.C p.1 p.2)))
    nlinarith [mul_nonneg (s M) (mul_nonneg (s (K.C p.1 p.2)) (s (K.C p.2 c)))]

/-- The line triangle at any base point. -/
theorem lineTri_base (η : ℝ) : lineTri K η =
    ∫ p in {p | η < lineLeast c p}, lineEdges K c p ∂(cylMeasure R).prod (cylMeasure R) := by
  let r := exchange c K.base
  let μ := (cylMeasure R).prod (cylMeasure R)
  have hr : MeasurePreserving (r.prodCongr r) μ μ :=
    (exchange_preserves K.physical.pos c K.base).prod (exchange_preserves K.physical.pos c K.base)
  have h0 : lineTri K η = ∫ p in {p | η < lineLeast K.base p}, lineEdges K K.base p ∂μ := by
    rw [← integral_indicator (measurableSet_lt measurable_const (lineLeast_meas K.base))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change K.physical.trunc η K.base p.1 ^ 2 * K.physical.trunc η p.1 p.2 ^ 2 *
      K.physical.trunc η p.2 K.base ^ 2 = _
    unfold Homogeneous.trunc
    rw [chord_symm p.2 K.base]
    by_cases h1 : η < chord K.base p.1 <;> by_cases h2 : η < chord K.base p.2 <;>
      by_cases h3 : η < chord p.1 p.2 <;>
      simp [indicator,lineLeast,lineEdges,h1,h2,h3]
    rfl
  have h := hr.setIntegral_preimage_emb (r.prodCongr r).measurableEmbedding (lineEdges K K.base)
    {p | η < lineLeast K.base p}
  have rc : r c = K.base := exchange_p c K.base
  have hd (a b : Cyl R) : chord (r a) (r b) = chord a b := exchange_distance c K.base a b
  have hC (a b : Cyl R) : K.C (r a) (r b) = K.C a b := K.physical.exchange_green c K.base a b
  have e1 (p : Cyl R × Cyl R) : lineLeast K.base (r p.1,r p.2) = lineLeast c p := by
    unfold lineLeast
    rw [← rc,hd,hd,hd]
  have e2 (p : Cyl R × Cyl R) : lineEdges K K.base (r p.1,r p.2) = lineEdges K c p := by
    unfold lineEdges
    rw [← rc,hC,hC,hC]
  have e3 : (r.prodCongr r) ⁻¹' {p | η < lineLeast K.base p} = {p | η < lineLeast c p} := by
    ext p
    change η < lineLeast K.base (r p.1,r p.2) ↔ η < lineLeast c p
    rw [e1]
  rw [h0,← h,e3]
  exact integral_congr_ae (ae_of_all _ fun p => e2 p)

section Period
variable {T : ℝ} (hR : 0 < R) (hT : 0 < T)

include hR hT in
/-- Almost no point has an image at chord zero. -/
theorem wrap_ae (b : Cyl R) : ∀ᵐ q ∂cylMeasure R, 0 < chord b (wrapTime T q) := by
  have hc : (range fun l : ℤ => b.1 + l*T).Countable := countable_range _
  have h2 : ∀ᵐ q ∂cylMeasure R, q.1 ∉ range fun l : ℤ => b.1 + l*T :=
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := sphereMeasure R)).ae (hc.ae_notMem volume)
  filter_upwards [h2] with q hq
  refine lt_of_le_of_ne (cylDist_nonneg _ _ _ _) fun he => hq ?_
  have h3 := abs_time_le_cylDist hR ((wrapTime T q).1-b.1) (b.2:E3) ((wrapTime T q).2:E3)
  change _ ≤ chord b (wrapTime T q) at h3
  rw [← he] at h3
  have h4 : Int.fract (q.1/T)*T = b.1 := sub_eq_zero.mp (abs_nonpos_iff.mp h3)
  refine ⟨⌊q.1/T⌋,?_⟩
  change b.1 + (⌊q.1/T⌋:ℝ)*T = q.1
  rw [← h4,← add_mul,Int.fract_add_floor,div_mul_cancel₀ _ hT.ne']

include hR in
theorem chord_ae (b : Cyl R) : ∀ᵐ q ∂cylMeasure R, 0 < chord b q := by
  have h2 : ∀ᵐ q ∂cylMeasure R, q.1 ≠ b.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := sphereMeasure R)).ae
      (p := fun t => t ≠ b.1) (by simp [ae_iff])
  filter_upwards [h2] with q hq
  refine lt_of_le_of_ne (cylDist_nonneg _ _ _ _) fun he => hq ?_
  have h3 := abs_time_le_cylDist hR (q.1-b.1) (b.2:E3) (q.2:E3)
  change _ ≤ chord b q at h3
  rw [← he] at h3
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h3)

/-- The pair of points of the first period. -/
def wrapPair (T : ℝ) (p : Cyl R × Cyl R) : Cyl R × Cyl R := (wrapTime T p.1,wrapTime T p.2)

variable {c}
include hR hT in
/-- One period of all pairs of images against the line, with the same three exclusions. -/
theorem line_unfold_tri (h0 : 0 < c.1) (h1 : c.1 < T) :
    let N : Set (Cyl R × Cyl R) := (Ico 0 T ×ˢ univ) ×ˢ (Ico 0 T ×ˢ univ)
    let μ := (cylMeasure R).prod (cylMeasure R)
    (∀ η : ℝ, 0 < η → IntegrableOn (fun p => ∑' l : ℤ × ℤ, lineEdges K c (turnPair T l p))
      (N ∩ {p | η < lineLeast c p}) μ) ∧
    Tendsto (fun η => (∫ p in N ∩ {p | η < lineLeast c p}, ∑' l : ℤ × ℤ, lineEdges K c (turnPair T l p) ∂μ) -
      lineTri K η) (𝓝[>] 0) (𝓝 0) := by
  intro N μ
  have hN : MeasurableSet N := (measurableSet_Ico.prod .univ).prod (measurableSet_Ico.prod .univ)
  let h := lineEdges K c
  let δ := min c.1 (T-c.1)
  have hδ : 0 < δ := lt_min h0 (by linarith)
  have hout {q : Cyl R} (hq : chord c q < δ) : q.1 ∈ Ico 0 T := by
    have h3 := (abs_time_le_cylDist hR (q.1-c.1) (c.2:E3) (q.2:E3)).trans_lt hq
    obtain ⟨a,b⟩ := abs_lt.mp h3
    exact ⟨by linarith [min_le_left c.1 (T-c.1)],by linarith [min_le_right c.1 (T-c.1)]⟩
  let d := lineLeast c
  let d' : Cyl R × Cyl R → ℝ := fun p => lineLeast c (wrapPair T p)
  have hd : Measurable d := lineLeast_meas c
  have hd' : Measurable d' := (lineLeast_meas c).comp
    (((wrap_measurable T).comp measurable_fst).prodMk ((wrap_measurable T).comp measurable_snd))
  have hin {p : Cyl R × Cyl R} (hp : p ∈ N) (l : ℤ × ℤ) : d' (turnPair T l p) = d p := by
    change lineLeast c (wrapTime T (turn T l.1 p.1),wrapTime T (turn T l.2 p.2)) = _
    rw [wrap_turn hT hp.1.1,wrap_turn hT hp.2.1]
  let Far : Set (Cyl R × Cyl R) := {p | δ/2 < chord c p.1 ∨ δ/2 < chord c p.2}
  have hFar : MeasurableSet Far :=
    (measurableSet_lt measurable_const ((chord_at c).comp measurable_fst)).union
      (measurableSet_lt measurable_const ((chord_at c).comp measurable_snd))
  have hFi : IntegrableOn h Far μ := line_far K c (half_pos hδ)
  have hsame {p : Cyl R × Cyl R} (hp : p ∉ Far) : d' p = d p := by
    have hp' := not_or.mp hp
    have a := hout ((not_lt.mp hp'.1).trans_lt (half_lt_self hδ))
    have b := hout ((not_lt.mp hp'.2).trans_lt (half_lt_self hδ))
    have e := hin (p := p) ⟨⟨a,trivial⟩,⟨b,trivial⟩⟩ (0,0)
    rwa [show turnPair T (0,0) p = p by simp [turnPair,turn]] at e
  have hS (η : ℝ) : MeasurableSet {p | η < d p} := measurableSet_lt measurable_const hd
  have hS' (η : ℝ) : MeasurableSet {p | η < d' p} := measurableSet_lt measurable_const hd'
  have hi {η : ℝ} (hη : 0 < η) : IntegrableOn h {p | η < d p} μ :=
    (line_far K c hη).mono_set fun p hp => Or.inl (lt_of_lt_of_le hp (min_le_left _ _))
  have hi' {η : ℝ} (hη : 0 < η) : IntegrableOn h {p | η < d' p} μ := by
    refine (hFi.union (hi hη)).mono_set fun p hp => ?_
    by_cases hF : p ∈ Far
    · exact Or.inl hF
    · exact Or.inr (lt_of_lt_of_eq hp (hsame hF))
  have key {η : ℝ} (hη : 0 < η) : IntegrableOn (fun p => ∑' l : ℤ × ℤ, h (turnPair T l p)) (N ∩ {p | η < d p}) μ ∧
      (∫ p in N ∩ {p | η < d p}, ∑' l : ℤ × ℤ, h (turnPair T l p) ∂μ) = ∫ p in {p | η < d' p}, h p ∂μ := by
    let g := {p | η < d' p}.indicator h
    obtain ⟨g1,g2⟩ := unfold_pairs hT ((integrable_indicator_iff (hS' η)).mpr (hi' hη))
    have hg : ∀ p ∈ N, (∑' l : ℤ × ℤ, g (turnPair T l p)) =
        {p | η < d p}.indicator (fun p => ∑' l : ℤ × ℤ, h (turnPair T l p)) p := by
      intro p hp
      by_cases hp' : η < d p
      · rw [indicator_of_mem (show p ∈ {p | η < d p} from hp')]
        exact tsum_congr fun l => indicator_of_mem
          (show turnPair T l p ∈ {p | η < d' p} from hp'.trans_eq (hin hp l).symm) h
      · rw [indicator_of_notMem (show p ∉ {p | η < d p} from hp')]
        refine (tsum_congr fun l => ?_).trans tsum_zero
        exact indicator_of_notMem (show turnPair T l p ∉ {p | η < d' p} from fun h' =>
          hp' (lt_of_lt_of_eq h' (hin hp l))) h
    constructor
    · have e : IntegrableOn ({p | η < d p}.indicator (fun p => ∑' l : ℤ × ℤ, h (turnPair T l p))) N μ :=
        IntegrableOn.congr_fun g1 hg hN
      have := (integrable_indicator_iff (hS η)).mp e
      rwa [IntegrableOn,Measure.restrict_restrict (hS η),inter_comm] at this
    · rw [← setIntegral_indicator (hS η),← setIntegral_congr_fun hN hg]
      exact g2.trans (integral_indicator (hS' η))
  refine ⟨fun η hη => (key hη).1,?_⟩
  have pos : ∀ᵐ p ∂μ, 0 < d p := by
    refine (Measure.ae_prod_iff_ae_ae (hS 0)).mpr ?_
    filter_upwards [chord_ae hR c] with a ha
    filter_upwards [chord_ae hR c,chord_ae hR a] with b hb hb'
    exact lt_min ha (lt_min hb hb')
  have pos' : ∀ᵐ p ∂μ, 0 < d' p := by
    refine (Measure.ae_prod_iff_ae_ae (hS' 0)).mpr ?_
    filter_upwards [wrap_ae hR hT c] with a ha
    filter_upwards [wrap_ae hR hT c,wrap_ae hR hT (wrapTime T a)] with b hb hb'
    exact lt_min ha (lt_min hb hb')
  have l₁ := removal (μ := μ.restrict Far) hd (show IntegrableOn h {p | 0 < d p} (μ.restrict Far) from
    Integrable.integrableOn hFi)
  have l₂ := removal (μ := μ.restrict Far) hd' (show IntegrableOn h {p | 0 < d' p} (μ.restrict Far) from
    Integrable.integrableOn hFi)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae pos)] at l₁
  rw [Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae pos')] at l₂
  have hz := l₂.sub l₁
  rw [sub_self] at hz
  refine hz.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  change _ = (∫ p in N ∩ {p | η < d p}, ∑' l : ℤ × ℤ, h (turnPair T l p) ∂μ) - lineTri K η
  rw [(key hη).2,lineTri_base K c,Measure.restrict_restrict (hS' η),Measure.restrict_restrict (hS η)]
  have a1 := integral_inter_add_sdiff hFar (hi' hη)
  have a2 := integral_inter_add_sdiff hFar (hi hη)
  have b1 : {p | η < d' p} \ Far = {p | η < d p} \ Far := by
    ext p
    constructor
    · rintro ⟨h2,h3⟩; exact ⟨lt_of_lt_of_eq h2 (hsame h3),h3⟩
    · rintro ⟨h2,h3⟩; exact ⟨lt_of_lt_of_eq h2 (hsame h3).symm,h3⟩
  rw [b1] at a1
  change (∫ p in {p | η < d' p} ∩ Far, h p ∂μ) - (∫ p in {p | η < d p} ∩ Far, h p ∂μ) =
    (∫ p in {p | η < d' p}, h p ∂μ) - ∫ p in {p | η < d p}, h p ∂μ
  linarith

end Period

end Ordered.Profile.Built
end
