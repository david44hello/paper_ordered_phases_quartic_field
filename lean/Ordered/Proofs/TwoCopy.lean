-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Statements
public import Ordered.Proofs.TwoCopyZhao

/-! Section 3, from the full periodic moment estimate to T3.

* `periodicBound` uses T1, the upper surface comparison for each of
  the two states, zero field, and existence of large dyadic references
  from `CommonTraceLaws`. It accepts any family satisfying `Shape`.
* `Profile.blocks` constructs the normalized smooth dilates.
* `periodicBound_of_published` replaces T1 with the explicit periodic
  inputs of `TwoCopyZhao`. Those estimates and the surface comparison
  remain hypotheses. The mean-ergodic argument is independent.
-/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical Topology ENNReal
namespace Ordered.TwoCopy

/-- The upper half of the surface comparison used below, for both
states with the same reference law. -/
def Surface (p : Parameters) (K : Specification) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ T, Reference p s T →
    ∀ P, DLR p K P →
    marginal P (Metric.ball 0 ((side s : ℝ) / 4)) ≤
      ENNReal.ofReal (Real.exp (C * (side s : ℝ) ^ 2)) •
        marginal T (Metric.ball 0 ((side s : ℝ) / 4))

/-- Adapter for estimates with a cutoff on the physical side. -/
theorem Surface.of_side {p : Parameters} {K : Specification} {C : ℝ} (hc : 0 ≤ C)
    (L₀ : ℝ) (h : ∀ s, L₀ ≤ (side s : ℝ) → ∀ T, Reference p s T →
      ∀ P, DLR p K P →
      marginal P (Metric.ball 0 ((side s : ℝ) / 4)) ≤
        ENNReal.ofReal (Real.exp (C * (side s : ℝ) ^ 2)) •
          marginal T (Metric.ball 0 ((side s : ℝ) / 4))) :
    Surface p K := by
  refine ⟨C, hc, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L₀)] with s hs
  exact h s (hs.trans (by exact_mod_cast (show s ≤ side s by unfold side; omega)))

def region (n j : ℕ) := Metric.ball (0 : Space) (length n j / 4)

theorem length_pos (n j : ℕ) : 0 < length n j := by unfold length side; positivity

variable {p : Parameters} {K : Specification} {n j k : ℕ} {f : Test}
  {t : Cell} {I : Finset Cell} {P Q T : State} {a M : ℝ}

theorem corner_bounds (n : ℕ) (ht : t ∈ inner j) (i : Fin 3) :
    let z := corner n j t
    let u := z + separated n
    (-length n j / 4 ≤ z i ∧ z i + width n ≤ length n j / 4) ∧
    (-length n j / 4 ≤ u i ∧ u i + width n ≤ length n j / 4) := by
  simp only [inner, cells, Finset.mem_product, Finset.mem_range] at ht
  have h₁ : (t.1 : ℝ) + 4 ≤ count j := by exact_mod_cast (show t.1 + 4 ≤ count j by omega)
  have h₂ : (t.2.1 : ℝ) + 1 ≤ count j := by exact_mod_cast ht.2.1
  have h₃ : (t.2.2 : ℝ) + 1 ≤ count j := by exact_mod_cast ht.2.2
  have hr := width_pos n
  have hb (x : ℕ) : 0 ≤ width n * (x : ℝ) := by positivity
  have h₁' := mul_le_mul_of_nonneg_left h₁ hr.le
  have h₂' := mul_le_mul_of_nonneg_left h₂ hr.le
  have h₃' := mul_le_mul_of_nonneg_left h₃ hr.le
  fin_cases i <;>
    simp [corner, separated, length_eq, ← show width n = 2^n from rfl]
  all_goals
    repeat' apply And.intro
    all_goals linarith [hb t.1, hb t.2.1, hb t.2.2]

theorem Shape.translated (hf : Shape n f) {z : Space}
    (hz : ∀ i, -length n j / 4 ≤ z i ∧ z i + width n ≤ length n j / 4) :
    translateTest z f ∈ regionTests (region n j) := by
  have hc : tsupport (translateTest z f) ⊆ (fun x : Space => x + -z) ⁻¹' tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport f).preimage (by fun_prop))
    exact fun _ hx => subset_tsupport f hx
  intro x hx
  rw [region, Metric.mem_ball, dist_zero_right,
    pi_norm_lt_iff (div_pos (length_pos _ _) (by norm_num))]
  intro i
  have hi := hf.inside (x + -z) (hc hx) i
  simp only [Pi.add_apply, Pi.neg_apply] at hi
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [hz i]

/-- The entire statistic factors measurably through D_L. Both endpoints
are checked against the open cube even for the outermost retained pair. -/
theorem Shape.local_total (hf : Shape n f) (hi : I ⊆ inner j) :
    ∃ G : (↥(regionTests (region n j)) → ℝ) → ℝ, Measurable G ∧
      total n j I f = G ∘ observe (region n j) := by
  let A : ↥I → ↥(regionTests (region n j)) := fun t =>
    ⟨translateTest (corner n j t) f, hf.translated fun i => (corner_bounds n (hi t.2) i).1⟩
  let B : ↥I → ↥(regionTests (region n j)) := fun t =>
    ⟨translateTest (corner n j t + separated n) f,
      hf.translated fun i => (corner_bounds n (hi t.2) i).2⟩
  refine ⟨fun Y => width n ^ 3 / 2 * ∑ t : ↥I, Y (A t) * Y (B t), by fun_prop, ?_⟩
  funext X
  change width n ^ 3 / 2 * ∑ t ∈ I, term n j f t X =
    width n ^ 3 / 2 * ∑ t : ↥I, term n j f t X
  exact congrArg (fun y : ℝ => width n ^ 3 / 2 * y)
    (Finset.sum_attach I (fun t => term n j f t X)).symm

theorem Shape.continuum (hf : Shape n f) (h0 : p.field = 0)
    (ht : Reference p (index n j) T) (hi : I ⊆ inner j) (he : Even k)
    (h : ∀ᶠ m in atTop, fullMoment p m n j k ≤ M^k) :
    moment T T (total n j I f) k ≤ ENNReal.ofReal (M^k) := by
  apply (statistic_total n j I f).lsc ht.2 he
  filter_upwards [h] with m hm
  exact (hf.localized h0 (hi.trans (inner_subset j)) he m).trans (ENNReal.ofReal_le_ofReal hm)

theorem Shape.comparison (hf : Shape n f) (h0 : p.field = 0)
    (ht : Reference p (index n j) T)
    (hp : marginal P (region n j) ≤ ENNReal.ofReal (Real.exp a) • marginal T (region n j))
    (hq : marginal Q (region n j) ≤ ENNReal.ofReal (Real.exp a) • marginal T (region n j))
    (hi : I ⊆ inner j) (he : Even k) (hk : 1 ≤ k) (hm : 0 ≤ M)
    (h : ∀ᶠ m in atTop, fullMoment p m n j k ≤ M^k) :
    let F := total n j I f
    Integrable F P.toMeasure ∧ Integrable F Q.toMeasure ∧
      |(∫ X, F X ∂P.toMeasure) - ∫ Y, F Y ∂Q.toMeasure| ≤ Real.exp (2*a/k) * M := by
  obtain ⟨G, hg, hG⟩ := hf.local_total hi
  obtain ⟨hint, hmean⟩ := transfer (P := P) (Q := Q) (statistic_total n j I f).meas he hk hm
    (by rw [hG]; exact map_le hp hg) (by rw [hG]; exact map_le hq hg)
    (hf.continuum h0 ht hi he h)
  rw [difference_mean hint] at hmean
  exact ⟨(marginals_integrable hint).1, (marginals_integrable hint).2, hmean⟩

theorem translated_twice (z u : Space) (f : Test) :
    translateTest z (translateTest u f) = translateTest (z + u) f := by
  ext x
  change f (x + -z + -u) = f (x + -(z + u))
  rw [add_assoc, neg_add]

theorem term_mean (hp : Invariant P) (n j : ℕ) (f : Test) (t : Cell) :
    (∫ X, term n j f t X ∂P.toMeasure) = pair P f f (separated n) := by
  let z := corner n j t
  have law : P.toMeasure.map (translateField z) = P.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hp]
  unfold pair
  conv_rhs => rw [← law, integral_map (measurable_translateField z).aemeasurable
    (by fun_prop : AEStronglyMeasurable
      (fun X : Field => X f * X (translateTest (separated n) f))
      (P.toMeasure.map (translateField z)))]
  simp only [term, translateField, translated_twice, z]

theorem total_mean (hp : Invariant P)
    (hi : ∀ t ∈ I, Integrable (total n j {t} f) P.toMeasure) :
    (∫ X, total n j I f X ∂P.toMeasure) =
      width n ^ 3 / 2 * I.card * pair P f f (separated n) := by
  have hint (t : Cell) (ht : t ∈ I) : Integrable (term n j f t) P.toMeasure := by
    have hR := width_pos n
    apply (integrable_const_mul_iff (c := width n ^ 3 / 2)
      (isUnit_iff_ne_zero.mpr (by positivity)) _).mp
    unfold total at hi
    simpa only [Finset.sum_singleton] using hi t ht
  unfold total
  rw [integral_const_mul, integral_finsetSum _ hint]
  simp_rw [term_mean hp]
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem Shape.fixed_volume (hf : Shape n f) (h0 : p.field = 0)
    (ht : Reference p (index n j) T)
    (hp : marginal P (region n j) ≤ ENNReal.ofReal (Real.exp a) • marginal T (region n j))
    (hq : marginal Q (region n j) ≤ ENNReal.ofReal (Real.exp a) • marginal T (region n j))
    (ip : Invariant P) (iq : Invariant Q)
    (he : Even k) (hk : 1 ≤ k) (hm : 0 ≤ M)
    (h : ∀ᶠ m in atTop, fullMoment p m n j k ≤ M^k) :
    width n ^ 3 / 2 * (inner j).card *
      |pair P f f (separated n) - pair Q f f (separated n)| ≤ Real.exp (2*a/k) * M := by
  have hs (t : Cell) (ht' : t ∈ inner j) :=
    hf.comparison h0 ht hp hq (Finset.singleton_subset_iff.mpr ht') he hk hm h
  have hl := (hf.comparison h0 ht hp hq (I := inner j) (Finset.Subset.refl _) he hk hm h).2.2
  have hr := width_pos n
  rw [total_mean ip (fun t ht => (hs t ht).1), total_mean iq (fun t ht => (hs t ht).2.1),
    ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ width n ^ 3 / 2 * (inner j).card by positivity)]
    at hl
  exact hl

theorem index_tendsto (n : ℕ) : Tendsto (index n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  unfold index
  have : n + j < 2 ^ (n + j) := Nat.lt_two_pow_self
  omega

theorem length_tendsto (n : ℕ) : Tendsto (length n) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (f := fun j => side (index n j)) ?_
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(index_tendsto n).eventually (eventually_ge_atTop b)] with j hj
  unfold side
  omega

theorem admissible_order (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ j : ℕ in atTop, let k := Block.order θ (length n j)
      Even k ∧ 2 ≤ k ∧ (k : ℝ) ≤ θ * length n j ^ 3 := by
  have hvol : Tendsto (fun j => θ * length n j ^ 3) atTop atTop :=
    ((tendsto_pow_atTop (n := 3) (by decide)).comp (length_tendsto n)).const_mul_atTop hθ
  filter_upwards [hvol.eventually (eventually_ge_atTop 2)] with j hj
  dsimp only [Block.order]
  have h₁ : 1 ≤ ⌊θ * length n j ^ 3 / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
  refine ⟨even_two_mul _, by omega, ?_⟩
  push_cast
  linarith [Nat.floor_le (show 0 ≤ θ * length n j ^ 3 / 2 by linarith)]

theorem card_formula (n : ℕ) (hj : 3 ≤ count j) :
    ((inner j).card : ℝ) =
      (length n j / (2 * width n) - 3) * (length n j / (2 * width n)) ^ 2 := by
  have hr := width_pos n
  rw [card_inner, length_eq, mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*width n ≠ 0)]
  push_cast [Nat.cast_sub hj]
  rfl

/-- Section 3 through the estimate preceding T3. The lattice input is
unlocalized. No moment or integrability of a DLR smear is assumed. -/
theorem periodicBound (h0 : p.field = 0) (hc : CommonTraceLaws p K)
    (hz : ZhaoT1 p) (hs : Surface p K) (w : Blocks) (hw : ∀ n, Shape n (w.f n)) :
    PeriodicBound p K w := by
  obtain ⟨s₀, href, _⟩ := hc
  obtain ⟨C, hC, hs⟩ := hs
  refine ⟨C, hC, ?_⟩
  intro P Q hp hq ip iq n γ hγ
  obtain ⟨θ, hθ, hz⟩ := hz n γ hγ
  refine ⟨θ, hθ, frequently_atTop.mpr ?_⟩
  intro b
  have hc' : ∀ᶠ j in atTop, 3 ≤ count j := by
    filter_upwards [eventually_ge_atTop 3] with j hj
    exact hj.trans Nat.lt_two_pow_self.le
  obtain ⟨j, hj, hlarge, hs₀, hcomp, ho, hmesh⟩ :=
    (hc'.and (((length_tendsto n).eventually (eventually_ge_atTop b)).and
      (((index_tendsto n).eventually (eventually_ge_atTop s₀)).and
        (((index_tendsto n).eventually hs).and ((admissible_order n hθ).and hz))))).exists
  obtain ⟨T, ht, _⟩ := href _ hs₀ ⟨n+j+1, side_eq n j⟩
  let L := length n j
  let k := Block.order θ L
  have hL : 0 < L := length_pos _ _
  have h : ∀ᶠ m in atTop, fullMoment p m n j k ≤ (γ * L ^ 3) ^ k :=
    hmesh.mono fun m hm => hm k ho.1 ho.2.1 ho.2.2
  have hbound := (hw n).fixed_volume (a := C * L ^ 2) h0 ht
    (hcomp T ht P hp) (hcomp T ht Q hq) ip iq ho.1 (by exact le_trans one_le_two ho.2.1)
    (by positivity) h
  refine ⟨L, hlarge, ?_⟩
  rw [card_formula n hj, ← mul_assoc, ← mul_assoc, ← mul_assoc 2 C] at hbound
  exact hbound

/-! Actual smooth test families. The assumptions on a profile refer only
to the unit cube, so a common profile can be used with a mean-limit proof. -/

/-- A smooth compactly supported cutoff as in §3. -/
structure Profile where
  test : Test
  inside : ∀ x ∈ tsupport test, ∀ i, 0 < x i ∧ x i < 1
  unit : ∀ x, test x ∈ Icc (0:ℝ) 1
  pos : 0 < ∫ x, test x

theorem profile_exists : Nonempty Profile := by
  let c : Space := fun _ => 1/2
  have hr : (0:ℝ) < 1/4 := by norm_num
  have hc : {c} ⊆ Metric.ball c (1/4) := singleton_subset_iff.mpr (Metric.mem_ball_self hr)
  obtain ⟨u, hu, hu01, hs, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    Metric.isOpen_ball isClosed_singleton hc
  have hku : HasCompactSupport u := by
    change IsCompact (closure (Function.support u))
    rw [hs, closure_ball c hr.ne']
    exact isCompact_closedBall _ _
  let g : Test := ⟨u, hu, hku, fun _ _ => trivial⟩
  have hne : u c ≠ 0 := ((hone c).mp (mem_singleton c)).trans_ne one_ne_zero
  refine ⟨g, ?_, fun x => hu01 (mem_range_self x),
    hu.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hku
      (fun x => (hu01 (mem_range_self x)).1) hne⟩
  intro x hx i
  change x ∈ closure (Function.support u) at hx
  rw [hs, closure_ball c hr.ne', Metric.mem_closedBall, dist_eq_norm] at hx
  have hi := (norm_le_pi_norm (x-c) i).trans hx
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at hi
  change -(1 / 4 : ℝ) ≤ x i - 1/2 ∧ x i - 1/2 ≤ 1/4 at hi
  constructor <;> linarith

/-- The test x ↦ R⁻³ f(x/R). -/
def dilate (f : Test) (n : ℕ) : Test :=
  (width n ^ 3)⁻¹ • (⟨fun x => f ((width n)⁻¹ • x),
    f.contDiff.comp (show ContDiff ℝ _ (fun x : Space => (width n)⁻¹ • x) by fun_prop),
    f.hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero _ (inv_ne_zero (width_pos n).ne')),
    fun _ _ => trivial⟩ : Test)

theorem dilate_apply (f : Test) (n : ℕ) (x : Space) :
    dilate f n x = (width n ^ 3)⁻¹ * f ((width n)⁻¹ • x) := rfl

theorem mass_dilate (f : Test) (n : ℕ) : (∫ x, dilate f n x) = ∫ x, f x := by
  have hr := width_pos n
  have hd : Module.finrank ℝ Space = 3 := by simp [Space]
  simp_rw [dilate_apply]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hr.le,
    hd, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

def Profile.blocks (w : Profile) : Blocks where
  f := dilate w.test
  b := ∫ x, w.test x
  pos := w.pos
  mass := mass_dilate w.test

theorem Profile.shape (w : Profile) (n : ℕ) : Shape n (w.blocks.f n) := by
  have hr := width_pos n
  constructor
  · have hs : tsupport (dilate w.test n) ⊆
        (fun x : Space => (width n)⁻¹ • x) ⁻¹' tsupport w.test := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage (by fun_prop))
      intro x hx
      apply subset_tsupport w.test
      intro h
      exact hx (by rw [dilate_apply, h, mul_zero])
    intro x hx i
    have hi := w.inside _ (hs hx) i
    change 0 < (width n)⁻¹ * x i ∧ (width n)⁻¹ * x i < 1 at hi
    rwa [lt_inv_mul_iff₀ hr, inv_mul_lt_iff₀ hr, mul_zero, mul_one] at hi
  · intro x
    change 0 ≤ dilate w.test n x ∧ dilate w.test n x ≤ _
    rw [dilate_apply]
    have hc : 0 ≤ (width n ^ 3)⁻¹ := by positivity
    exact ⟨mul_nonneg hc (w.unit _).1, mul_le_of_le_one_right hc (w.unit _).2⟩

theorem Profile.periodicBound (w : Profile) {lo hi : State} (pub : Goel p K lo hi)
    (hz : ZhaoT1 p) (hs : Surface p K) : PeriodicBound p K w.blocks :=
  TwoCopy.periodicBound pub.zeroField pub.common hz hs w.blocks w.shape

/-- T3 for all dyadic scales, using the separate limiting argument in Block. -/
theorem Profile.equal_pairs (w : Profile) {lo hi : State} (pub : Goel p K lo hi)
    (hz : ZhaoT1 p) (hs : Surface p K) (hp : DLR p K P) (hq : DLR p K Q)
    (ip : Invariant P) (iq : Invariant Q) (n : ℕ) :
    pair P (dilate w.test n) (dilate w.test n) (separated n) =
    pair Q (dilate w.test n) (dilate w.test n) (separated n) :=
  Ordered.equal_pairs (w.periodicBound pub hz hs) hp hq ip iq n

/-- From the mass identification, the three published periodic estimates,
and the surface comparison to PeriodicBound on the actual dilates. -/
theorem periodicBound_of_published {lo hi : State} (pub : Goel p K lo hi)
    (hsub : p.mass < criticalMass p) (hid : MassIdentification p)
    (h31 : Zhao31 p) (h61 : Zhao61 p) (hz : ZhaoLemma6 p)
    (hs : Surface p K) (w : Profile) :
    PeriodicBound p K w.blocks :=
  w.periodicBound pub (hz.t1 h31 h61 hid hsub) hs

/-- A concrete dyadic block family exists independently of the laws. -/
theorem exists_periodicBound (h0 : p.field = 0) (hc : CommonTraceLaws p K)
    (hz : ZhaoT1 p) (hs : Surface p K) :
    ∃ w : Blocks, (∀ n, Shape n (w.f n)) ∧ PeriodicBound p K w := by
  obtain ⟨w⟩ := profile_exists
  exact ⟨w.blocks, w.shape, periodicBound h0 hc hz hs w.blocks w.shape⟩

end Ordered.TwoCopy
end
