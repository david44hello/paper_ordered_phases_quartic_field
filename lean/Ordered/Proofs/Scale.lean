-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScalePolynomials
public import Ordered.Proofs.ScaleEvolution
public import Ordered.Proofs.ScaleRegular
public import Aesop.Main
public import Mathlib.MeasureTheory.Integral.Layercake
public import Ordered.Proofs.ScaleWick

/-!
# Stopping the cubic scale process and subtracting the vacuum terms

Finite graph calculations and
conditional comparison estimates for §§12–15 of the paper.

The scale parameter is real. All probability bounds are uniform once the constants
in the displayed moment and drift inequalities are uniform. No SDE existence or
graph estimates are implicit in the path notation.

## Scope and open inputs

* §12. See `Graph.Rfield_eq` for the translated second polynomial,
  `Diffusion.triangular` and `Diffusion.third_integral` for the evolution,
  and `Diffusion.zero_field` for its value at zero. Instantiation still
  requires Hermite orthogonality and the Gaussian diagram formula, a
  test algebra with the diffusion product rule, harmonicity of the three
  averaged exponential coefficients, and Gaussian propagation with the
  indicated terminal values and integrability. The heat and gradient
  estimates preceding the stopped-region bounds remain open.
* §13. `stopped_comparison` uses `BlockMoment` for the true process and
  trial noise, decreasing scale norms, the stopped SDE in `TrialPath`,
  and the pointwise generator error. Deriving the moments from the pair
  and heat bounds, constructing the processes and proving the local
  Itô and Girsanov identities and a.s. path boundedness in
  `PathData.LocalChange` are separate tasks. The ball exhaustion,
  probabilities, log error and event comparisons are proved here.
* §14. The common coupling must give convergence in probability of the
  scale norm, centered potential and, for `normalized_test_tendsto`, the
  test. It must provide `CoupledInput`, including a bound on the cutoff
  support. For field laws one still needs the identification of the trial
  marginal, the mean-square smear estimate with vanishing iterated error
  and tightness. `smear_limit` concludes convergence of test expectations.
* §15. `FixedScale` records the exact inputs of `subtracted_limit`.
  `Graph.HeatBlocks` requires the resolvent block, energy and increment
  estimates. One must prove convergence of P and each fixed term listed
  there from the graph embeddings. The mixed cubic term at fixed cubic
  slice still contains the untruncated square-integrable K factors.
  All infinite dyadic sums, their tails, both scalar counterterms and
  the final Cauchy argument are handled by the proofs.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace Ordered.Scale

/-- Threshold in (sc:typical), with δ = 1/100. -/
def barrier (s : ℝ) : ℝ := s ^ ((1 : ℝ) / 4 + 1 / 100)

lemma barrier_pos {s : ℝ} (hs : 0 < s) : 0 < barrier s := Real.rpow_pos_of_pos hs _

lemma barrier_mono {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) :
    barrier a ≤ barrier s := Real.rpow_le_rpow ha has (by norm_num)

lemma one_le_barrier {s : ℝ} (hs : 1 ≤ s) : 1 ≤ barrier s :=
  Real.one_le_rpow hs (by norm_num)

/-- The loss of 0.28 in the exponent lets the dyadic argument use a ratio of 1/2. -/
theorem barrier_pow {a : ℝ} (ha : 1 ≤ a) : a ^ 33 ≤ barrier a ^ 128 := by
  have ha0 : 0 ≤ a := by linarith
  unfold barrier
  rw [← Real.rpow_mul_natCast ha0, ← Real.rpow_natCast a 33]
  exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- It suffices to have a measurable majorant for the 128th power of the
block maximum. For the true process use Y s ω = M_s(X_s(ω)), and for the
trial martingale use its increments from q in the same norm. -/
def BlockMoment (μ : Measure Ω) (q c : ℝ) (Y : ℝ → Ω → ℝ) : Prop :=
  ∀ a : ℝ, q ≤ a → ∃ B : Ω → ℝ, Integrable B μ ∧ (∀ ω, 0 ≤ B ω) ∧
    (∀ ω, ∀ s ∈ Icc a (2 * a), Y s ω ^ 128 ≤ B ω) ∧
    (∫ ω, B ω ∂μ) ≤ c * a ^ 32

/-- Only an outer probability is used, so no measurability of a supremum over
uncountably many times is required. -/
def crossing (q k : ℝ) (Y : ℝ → Ω → ℝ) : Set Ω :=
  {ω | ∃ s, q ≤ s ∧ barrier s ≤ k * Y s ω}

lemma block_bound {μ : Measure Ω} [IsFiniteMeasure μ] {Y : ℝ → Ω → ℝ}
    {q c k a : ℝ} (hq : 1 ≤ q) (hk : 0 < k) (ha : q ≤ a)
    (hm : BlockMoment μ q c Y) :
    μ.real {ω | ∃ s ∈ Icc a (2 * a), barrier s ≤ k * Y s ω} ≤ k ^ 128 * c / a := by
  obtain ⟨B, hi, hn, hu, he⟩ := hm a ha
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one (hq.trans ha)
  have hs : {ω | ∃ s ∈ Icc a (2 * a), barrier s ≤ k * Y s ω} ⊆
      {ω | a ^ 33 ≤ k ^ 128 * B ω} := by
    rintro ω ⟨s, hs, hh⟩
    refine (barrier_pow (hq.trans ha)).trans ?_
    have h := pow_le_pow_left₀ (barrier_pos ha0).le
      ((barrier_mono ha0.le hs.1).trans hh) 128
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hu ω s hs) (by positivity))
  refine (measureReal_mono hs).trans ?_
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω => mul_nonneg (pow_nonneg hk.le 128) (hn ω))
    (hi.const_mul (k ^ 128)) (a ^ 33)
  rw [integral_const_mul] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left he (pow_nonneg hk.le 128))
  apply (le_div_iff₀ ha0).mpr
  apply le_of_mul_le_mul_left _ (pow_pos ha0 32)
  convert ht using 1 <;> ring

/-- Uniform dyadic Markov estimate, valid simultaneously at all real s ≥ q. -/
theorem crossing_bound {μ : Measure Ω} [IsFiniteMeasure μ] {Y : ℝ → Ω → ℝ}
    {q c k : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ c) (hk : 0 < k) (hm : BlockMoment μ q c Y) :
    μ.real (crossing q k Y) ≤ 2 * (k ^ 128 * c / q) := by
  have hq0 : 0 < q := by linarith
  let a (n : ℕ) := (2 : ℝ) ^ n * q
  let E (n : ℕ) := {ω | ∃ s ∈ Icc (a n) (2 * a n), barrier s ≤ k * Y s ω}
  have hsub : crossing q k Y ⊆ ⋃ n, E n := by
    rintro ω ⟨s, hs, hb⟩
    obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near ((one_le_div hq0).mpr hs)
      (show (1 : ℝ) < 2 by norm_num)
    refine mem_iUnion.mpr ⟨n, s, ⟨(le_div_iff₀ hq0).mp hlo, ?_⟩, hb⟩
    unfold a
    convert ((div_lt_iff₀ hq0).mp hhi).le using 1
    ring
  let u (n : ℕ) := (1 / 2 : ℝ) ^ n * (k ^ 128 * c / q)
  have hu : ∀ n, 0 ≤ u n := by intro n; unfold u; positivity
  have hsum : HasSum u (2 * (k ^ 128 * c / q)) := by
    have hg := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    convert hg.mul_right (k ^ 128 * c / q) using 1
    norm_num
  have hb : ∀ n, μ (E n) ≤ ENNReal.ofReal (u n) := by
    intro n
    have ha : q ≤ a n := le_mul_of_one_le_left hq0.le (one_le_pow₀ (by norm_num))
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n))]
    apply ENNReal.ofReal_le_ofReal
    refine (block_bound hq hk ha hm).trans_eq ?_
    unfold a u
    rw [div_pow, one_pow]
    ring
  have h : μ (crossing q k Y) ≤ ENNReal.ofReal (2 * (k ^ 128 * c / q)) := by
    refine (measure_mono hsub).trans ((measure_iUnion_le E).trans ?_)
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hu hsum.summable]
    exact tsum_le_tsum hb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))


/-- Piecewise linear cutoff at the two fractions 1/16 and 1/8 of the barrier. -/
def cutoff (q x : ℝ) : ℝ := min 1 (max 0 (2 - 16 * x / barrier q))

lemma cutoff_range (q x : ℝ) : cutoff q x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

lemma cutoff_one {q x : ℝ} (hq : 0 < q) (hx : 16 * x ≤ barrier q) : cutoff q x = 1 := by
  apply min_eq_left
  exact le_max_of_le_right (by linarith [(div_le_one (barrier_pos hq)).mpr hx])

lemma cutoff_support {q x : ℝ} (hq : 0 < q) (hx : cutoff q x ≠ 0) :
    8 * x < barrier q := by
  by_contra! hn
  have h : 2 ≤ 16 * x / barrier q := (le_div_iff₀ (barrier_pos hq)).mpr (by linarith)
  exact hx (by simp [cutoff, max_eq_left (sub_nonpos.mpr h)])

def noStop (q : ℝ) (Y : ℝ → Ω → ℝ) : Set Ω :=
  {ω | ∀ s, q ≤ s → Y s ω < barrier s}

def typical (q : ℝ) (Y : ℝ → Ω → ℝ) : Set Ω :=
  noStop q Y ∩ {ω | cutoff q (Y q ω) = 1}

/-- True-law estimate (sc:typical), with a possibly stronger event at time q. -/
theorem typical_bound {μ : Measure Ω} [IsFiniteMeasure μ] {Y : ℝ → Ω → ℝ}
    {q c : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ c) (hm : BlockMoment μ q c Y) :
    μ.real (typical q Y)ᶜ ≤ 2 * (16 ^ 128 * c / q) := by
  refine (measureReal_mono ?_).trans (crossing_bound hq hc (by norm_num : (0 : ℝ) < 16) hm)
  intro ω hω
  by_contra hn
  have hb : ∀ s, q ≤ s → 16 * Y s ω < barrier s :=
    fun s hs => lt_of_not_ge (fun h => hn ⟨s, hs, h⟩)
  refine hω ⟨fun s hs => ?_, cutoff_one (by linarith) (hb q le_rfl).le⟩
  linarith [hb s hs, one_le_barrier (hq.trans hs)]

/-- The actual exponents of the drift and of the generator error in §13. -/
def driftExponent : ℝ := -5 / 4 + 3 / 100 + 21 / (2 * 128)
def errorExponent : ℝ := -3 / 2 + 9 / (2 * 128) + 10 / 100

theorem driftExponent_lt : driftExponent < -1 := by norm_num [driftExponent]

theorem errorExponent_lt : errorExponent + 2 * (1 / 8) < -1 := by norm_num [errorExponent]

def powerTail (c p q : ℝ) : ℝ := c * (-q ^ (p + 1) / (p + 1))

theorem powerTail_eq {q p : ℝ} (c : ℝ) (hq : 0 < q) (hp : p < -1) :
    (∫ t : ℝ in Ioi q, c * t ^ p) = powerTail c p q := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hq]
  rfl

theorem powerTail_zero (c : ℝ) {p : ℝ} (hp : p < -1) :
    Tendsto (powerTail c p) atTop (𝓝 0) := by
  have ht := tendsto_rpow_neg_atTop (y := -(p + 1)) (by linarith)
  rw [neg_neg] at ht
  unfold powerTail
  simpa only [neg_zero, zero_div, mul_zero] using (ht.neg.div_const (p + 1)).const_mul c

theorem eventually_small_drift (c : ℝ) :
    ∀ᶠ q in atTop, powerTail c driftExponent q < 1 / 4 :=
  (powerTail_zero c driftExponent_lt).eventually (gt_mem_nhds (by norm_num))

section Path

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Represent M_s by the norm of a linear map. The target can contain both
the vertex values and the weighted heat increments. -/
def DecreasingNorm (J : ℝ → E →L[ℝ] F) : Prop :=
  ∀ r s, 1 ≤ r → r ≤ s → ∀ x, ‖J s x‖ ≤ ‖J r x‖

theorem integrated_drift {J : ℝ → E →L[ℝ] F} {b : ℝ → E} {q s c : ℝ}
    (hj : DecreasingNorm J) (hq : 1 ≤ q) (hc : 0 ≤ c)
    (hi : IntegrableOn b (Ioc q s))
    (hb : ∀ t, q ≤ t → ‖J t (b t)‖ ≤ c * t ^ driftExponent) :
    ‖J s (∫ t in Ioc q s, b t)‖ ≤ powerTail c driftExponent q := by
  have hq0 : 0 < q := by linarith
  have hg : IntegrableOn (fun t : ℝ => c * t ^ driftExponent) (Ioi q) :=
    (integrableOn_Ioi_rpow_of_lt driftExponent_lt hq0).const_mul c
  rw [← (J s).integral_comp_comm hi, ← powerTail_eq c hq0 driftExponent_lt]
  refine (norm_integral_le_of_norm_le (hg.mono_set Ioc_subset_Ioi_self) ?_).trans
    (setIntegral_mono_set hg ?_ Ioc_subset_Ioi_self.eventuallySubset)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hj t s (hq.trans ht.1.le) ht.2 (b t)).trans (hb t ht.1.le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hc (Real.rpow_nonneg (hq0.trans ht).le _)

/-- Pathwise control from the trial SDE. Use the actual stopped drift, i.e.
extend by zero after the first hitting time. -/
def TrialPath (J : ℝ → E →L[ℝ] F) (q c : ℝ) (X N : ℝ → E) (b : ℝ → E) : Prop :=
  cutoff q ‖J q (X q)‖ ≠ 0 ∧
  (∀ t, q ≤ t → ‖J t (b t)‖ ≤ c * t ^ driftExponent) ∧
  ∀ s, q ≤ s → IntegrableOn b (Ioc q s) ∧
    X s = X q + N s + ∫ t in Ioc q s, b t

theorem trial_noStop {J : ℝ → E →L[ℝ] F} {q c : ℝ} {X N b : ℝ → E}
    (hj : DecreasingNorm J) (hq : 1 ≤ q) (hc : 0 ≤ c)
    (hd : powerTail c driftExponent q ≤ 1 / 4)
    (hx : TrialPath J q c X N b) (hn : ∀ s, q ≤ s → 4 * ‖J s (N s)‖ < barrier s)
    (s : ℝ) (hs : q ≤ s) : ‖J s (X s)‖ < barrier s := by
  obtain ⟨hi, he⟩ := hx.2.2 s hs
  have hstart := cutoff_support (by linarith : 0 < q) hx.1
  have hsmall := (integrated_drift hj hq hc hi hx.2.1).trans hd
  rw [he, map_add, map_add]
  refine lt_of_le_of_lt (norm_add_le ..) ?_
  linarith only [norm_add_le (J s (X q)) (J s (N s)), hsmall, hstart,
    hj q s hq hs (X q), barrier_mono (by linarith : 0 ≤ q) hs,
    one_le_barrier (hq.trans hs), hn s hs]

/-- Trial-law estimate with the same continuous-time event as for the true law. -/
theorem trial_stop_bound {ν : Measure Ω} [IsFiniteMeasure ν] {J : ℝ → E →L[ℝ] F}
    {X N : ℝ → Ω → E} {q c d : ℝ} (hj : DecreasingNorm J)
    (hq : 1 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d) (hsmall : powerTail d driftExponent q ≤ 1 / 4)
    (hm : BlockMoment ν q c (fun s ω => ‖J s (N s ω)‖))
    (hx : ∀ᵐ ω ∂ν, ∃ b, TrialPath J q d (fun s => X s ω) (fun s => N s ω) b) :
    ν.real (noStop q (fun s ω => ‖J s (X s ω)‖))ᶜ ≤ 2 * (4 ^ 128 * c / q) := by
  refine le_trans ?_ (crossing_bound hq hc (by norm_num : (0 : ℝ) < 4) hm)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hx] with ω hω
  rintro hbad
  obtain ⟨b, hb⟩ := hω
  by_contra hn
  exact hbad (trial_noStop hj hq hd hsmall hb fun s hs =>
    lt_of_not_ge fun h => hn ⟨s, hs, h⟩)

end Path

/-- Pointwise majorant in (sc:error). Two logarithms can be absorbed
using a loss of 1/8 per factor. -/
def errorRate (c s : ℝ) : ℝ := c * s ^ errorExponent * Real.log (2 * s) ^ 2

def errorTail (c q : ℝ) : ℝ :=
  powerTail (c * ((2 : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8)) ^ 2)
    (errorExponent + 2 * (1 / 8)) q

theorem errorTail_zero (c : ℝ) : Tendsto (errorTail c) atTop (𝓝 0) :=
  powerTail_zero _ errorExponent_lt

lemma errorRate_le {c s : ℝ} (hc : 0 ≤ c) (hs : 1 ≤ s) :
    errorRate c s ≤ c * ((2 : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8)) ^ 2 *
      s ^ (errorExponent + 2 * (1 / 8)) := by
  have hs0 : 0 < s := by linarith
  have hl := Real.log_le_rpow_div (x := 2 * s) (ε := 1 / 8) (by positivity) (by norm_num)
  have hl0 := Real.log_nonneg (show 1 ≤ 2 * s by linarith)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 2)
    (mul_nonneg hc (Real.rpow_nonneg hs0.le errorExponent))).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hs0.le, Real.rpow_add hs0, mul_comm (2 : ℝ) (1 / 8),
    show (1 / 8 : ℝ) * 2 = 1 / 8 * (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hs0.le]
  ring

theorem integrated_error {c q : ℝ} {R : ℝ → ℝ} (hc : 0 ≤ c) (hq : 1 ≤ q)
    (hm : AEStronglyMeasurable R (volume.restrict (Ioi q)))
    (hr : ∀ s, q ≤ s → |R s| ≤ errorRate c s) :
    IntegrableOn R (Ioi q) ∧ |∫ s in Ioi q, R s| ≤ errorTail c q := by
  have hq0 : 0 < q := by linarith
  let C := c * ((2 : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8)) ^ 2
  let p := errorExponent + 2 * (1 / 8)
  have hi := (integrableOn_Ioi_rpow_of_lt errorExponent_lt hq0).const_mul C
  have hb : ∀ᵐ s ∂volume.restrict (Ioi q), ‖R s‖ ≤ C * s ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]
    exact (hr s hs.le).trans (errorRate_le hc (hq.trans hs.le))
  exact ⟨hi.mono' hm hb, (norm_integral_le_of_norm_le hi hb).trans_eq
    (powerTail_eq C hq0 errorExponent_lt)⟩


section Generator

open scoped InnerProductSpace

/-- (sc:error) in a real Hilbert space. Here p, r and z already include
the common factor C_s, so H_s = C_s² is accounted for in each pairing. -/
theorem generator_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p r z : H) (AP AR AS : ℝ) (hp : AP = 0) (hr : AR = ‖p‖ ^ 2 / 2)
    (hz : AS = ⟪p, r⟫_ℝ) :
    AP + AR + AS - ‖p + r + z‖ ^ 2 / 2 =
      -⟪p, z⟫_ℝ - ‖r + z‖ ^ 2 / 2 := by
  rw [hp, hr, hz, add_assoc p, norm_add_sq_real, inner_add_right]
  ring


def pExp : ℝ := -1 / 4 + 3 / 100
def rExp : ℝ := -3 / 4 + 5 / 100
def zExp : ℝ := -5 / 4 + 9 / (2 * 128) + 7 / 100

/-- §12 after applying C_s to all three gradients. The powers of s include
the s⁻¹ operator bound and the loss from N ≤ 2s^δ. -/
theorem generator_error_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p r z : H} {s c : ℝ} (hs : 1 ≤ s) (hc : 0 ≤ c)
    (hp : ‖p‖ ≤ c * s ^ pExp) (hr : ‖r‖ ≤ c * s ^ rExp * Real.log (2 * s))
    (hz : ‖z‖ ≤ c * s ^ zExp * Real.log (2 * s)) :
    |‖p‖ ^ 2 / 2 + ⟪p, r⟫_ℝ - ‖p + r + z‖ ^ 2 / 2| ≤ errorRate (4 * c ^ 2) s := by
  have hs0 : 0 < s := by linarith
  let L := Real.log (2 * s)
  have hl : 1 / 2 ≤ L := by
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 * s)
    unfold L
    linarith
  have hl0 : 0 ≤ L := by linarith
  have hzp := Real.rpow_le_rpow_of_exponent_le hs
    (show zExp ≤ rExp by norm_num [zExp, rExp])
  have hsq := Real.rpow_le_rpow_of_exponent_le hs
    (show rExp + rExp ≤ errorExponent by norm_num [rExp, errorExponent])
  have ht : ‖r + z‖ ≤ 2 * (c * s ^ rExp * L) := by
    rw [two_mul]
    exact (norm_add_le ..).trans (add_le_add hr (hz.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzp hc) hl0)))
  have ha : |⟪p, z⟫_ℝ| ≤ 2 * c ^ 2 * s ^ errorExponent * L ^ 2 := by
    refine ((abs_real_inner_le_norm ..).trans
      (mul_le_mul hp hz (norm_nonneg _) (by positivity))).trans ?_
    rw [show errorExponent = pExp + zExp by norm_num [errorExponent, pExp, zExp],
      Real.rpow_add hs0]
    change c * s ^ pExp * (c * s ^ zExp * L) ≤ _
    have hv := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 2 * L)
      (by positivity : 0 ≤ c * s ^ pExp * (c * s ^ zExp * L))
    linarith only [hv]
  have hb : ‖r + z‖ ^ 2 / 2 ≤ 2 * c ^ 2 * s ^ errorExponent * L ^ 2 := by
    rw [Real.rpow_add hs0] at hsq
    have hv := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * c ^ 2 * L ^ 2)
    linarith only [hv, pow_le_pow_left₀ (norm_nonneg _) ht 2]
  have he := generator_error p r z 0 (‖p‖ ^ 2 / 2) ⟪p, r⟫_ℝ rfl rfl rfl
  rw [zero_add] at he
  rw [he]
  refine (abs_sub ..).trans ?_
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ ‖r + z‖ ^ 2 / 2)]
  unfold errorRate
  dsimp [L] at ha hb
  linarith only [ha, hb]

/-- Exponents from (sc:smooth) with a = 128/7 and the gradient estimate. -/
theorem drift_rate {s h c b G : ℝ} (hs : 1 ≤ s) (hh : 0 ≤ h)
    (hsm : b ≤ h * s ^ ((-2 : ℝ) + 21 / (2 * 128)) * G)
    (hgrad : G ≤ c * s ^ ((3 : ℝ) / 4 + 3 / 100)) :
    b ≤ h * c * s ^ driftExponent := by
  have hs0 : 0 < s := by linarith
  refine (hsm.trans (mul_le_mul_of_nonneg_left hgrad (by positivity))).trans_eq ?_
  rw [show driftExponent = ((-2 : ℝ) + 21 / (2 * 128)) + (3 / 4 + 3 / 100) by
    norm_num [driftExponent], Real.rpow_add hs0 ((-2 : ℝ) + 21 / (2 * 128)) (3 / 4 + 3 / 100)]
  ring


end Generator

section ChangeOfMeasure

/-- Scalar records on the same free path space. The terminal action is U+W.
The stochastic integral is taken with the **positive** gradient. -/
structure PathData (Ω : Type*) where
  size : ℝ → Ω → ℝ
  terminal : Ω → ℝ
  initial : Ω → ℝ
  mart : Ω → ℝ
  generator : Ω → ℝ → ℝ
  bracketDensity : Ω → ℝ → ℝ
  ball : ℕ → Set Ω

namespace PathData

variable (P : PathData Ω)

def residual (ω : Ω) (s : ℝ) := P.generator ω s - P.bracketDensity ω s / 2

def trueWeight (F : ℝ) (ω : Ω) := Real.exp (-F - P.terminal ω)

def trialWeight (q L : ℝ) (ω : Ω) :=
  cutoff q (P.size q ω) * Real.exp (-L - P.initial ω - P.mart ω -
    (∫ s in Ioi q, P.bracketDensity ω s) / 2)

/-- The statements needed from a localized application of Itô's formula,
the terminal tilt and Girsanov's theorem. The two measures are compared
only on bounded paths before their first exit. No uniform bound on the
bracket, limiting density identity, or normalization comparison is assumed.
Providing these identities for the graph process is a separate obligation. -/
structure LocalChange (free μ ν : Measure Ω) (q F L : ℝ) : Prop where
  meas : ∀ n, MeasurableSet (P.ball n)
  mono : Monotone P.ball
  exhaustTrue : ∀ᵐ ω ∂μ, ∃ n, ω ∈ P.ball n
  exhaustTrial : ∀ᵐ ω ∂ν, ∃ n, ω ∈ P.ball n
  tilt : ∀ A, MeasurableSet A →
    IntegrableOn (P.trueWeight F) A free ∧ μ.real A = ∫ ω in A, P.trueWeight F ω ∂free
  girsanov : ∀ n A, MeasurableSet A → A ⊆ P.ball n → A ⊆ noStop q P.size →
    IntegrableOn (P.trialWeight q L) A free ∧ ν.real A = ∫ ω in A, P.trialWeight q L ω ∂free
  ito : ∀ n, ∀ᵐ ω ∂free, ω ∈ P.ball n → ω ∈ noStop q P.size →
    IntegrableOn (P.generator ω) (Ioi q) ∧ IntegrableOn (P.bracketDensity ω) (Ioi q) ∧
    P.terminal ω = P.initial ω + P.mart ω + ∫ s in Ioi q, P.generator ω s

variable {P} {free μ ν : Measure Ω} {q F L c : ℝ}

omit [MeasurableSpace Ω] in
lemma weights_cancel {ω : Ω}
    (hg : IntegrableOn (P.generator ω) (Ioi q))
    (hb : IntegrableOn (P.bracketDensity ω) (Ioi q))
    (hi : P.terminal ω = P.initial ω + P.mart ω + ∫ s in Ioi q, P.generator ω s) :
    P.trialWeight q L ω = cutoff q (P.size q ω) *
      (Real.exp (F - L + ∫ s in Ioi q, P.residual ω s) * P.trueWeight F ω) := by
  unfold trialWeight trueWeight residual
  rw [integral_sub hg (hb.div_const 2), integral_div, ← Real.exp_add, hi]
  congr 2
  ring

lemma exhaust_real [IsFiniteMeasure μ] {B : ℕ → Set Ω} (hB : Monotone B)
    (h : ∀ᵐ ω ∂μ, ∃ n, ω ∈ B n) (A : Set Ω) :
    Tendsto (fun n => μ.real (A ∩ B n)) atTop (𝓝 (μ.real A)) := by
  have hmono : Monotone (fun n => A ∩ B n) := fun _ _ hmn => inter_subset_inter_right _ (hB hmn)
  have hae : (⋃ n, A ∩ B n) =ᵐ[μ] A := by
    filter_upwards [h] with ω hω
    obtain ⟨n, hn⟩ := hω
    rw [mem_iUnion]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨n, hx, hn⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [measure_congr hae] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top μ A)).comp ht

/-- Integrate the localized density bounds, then exhaust the balls.
The lower bound needs the portion where the cutoff equals one. -/
theorem compare_on_noStop [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : P.LocalChange free μ ν q F L) (hq : 1 ≤ q) (hc : 0 ≤ c)
    (hr : ∀ ω ∈ noStop q P.size, ∀ s, q ≤ s → |P.residual ω s| ≤ errorRate c s)
    {A : Set Ω} (hA : MeasurableSet A) (ha : A ⊆ noStop q P.size) :
    ν.real A ≤ Real.exp (F - L + errorTail c q) * μ.real A ∧
    (A ⊆ typical q P.size → Real.exp (F - L - errorTail c q) * μ.real A ≤ ν.real A) := by
  let u := Real.exp (F - L + errorTail c q)
  let l := Real.exp (F - L - errorTail c q)
  have localBounds (n : ℕ) :
      ν.real (A ∩ P.ball n) ≤ u * μ.real (A ∩ P.ball n) ∧
      (A ⊆ typical q P.size → l * μ.real (A ∩ P.ball n) ≤ ν.real (A ∩ P.ball n)) := by
    have hm := hA.inter (h.meas n)
    obtain ⟨hi, he⟩ := h.tilt _ hm
    obtain ⟨hj, hf⟩ := h.girsanov n _ hm inter_subset_right (inter_subset_left.trans ha)
    have hw : ∀ᵐ ω ∂free, ω ∈ A ∩ P.ball n →
        P.trialWeight q L ω ≤ u * P.trueWeight F ω ∧
        (A ⊆ typical q P.size → l * P.trueWeight F ω ≤ P.trialWeight q L ω) := by
      filter_upwards [h.ito n] with ω hω
      rintro ⟨hw, hb⟩
      obtain ⟨hg, hi', hito⟩ := hω hb (ha hw)
      have hm' := (hg.sub (hi'.div_const 2)).aestronglyMeasurable
      obtain ⟨lo, up⟩ := abs_le.mp (integrated_error (R := P.residual ω) hc hq hm'
        (hr ω (ha hw))).2
      rw [weights_cancel (F := F) hg hi' hito]
      have hw0 : 0 < P.trueWeight F ω := Real.exp_pos _
      constructor
      · refine (mul_le_of_le_one_left (by positivity) (cutoff_range _ _).2).trans ?_
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hw0.le
      · intro ht
        rw [(ht hw).2, one_mul]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hw0.le
    rw [hf, he, ← integral_const_mul, ← integral_const_mul]
    constructor
    · exact setIntegral_mono_on_ae hj (hi.const_mul _) hm
        (hw.mono fun ω hω hmem => (hω hmem).1)
    · intro ht
      exact setIntegral_mono_on_ae (hi.const_mul _) hj hm
        (hw.mono fun ω hω hmem => (hω hmem).2 ht)
  have ht := exhaust_real h.mono h.exhaustTrue A
  have hs := exhaust_real h.mono h.exhaustTrial A
  exact ⟨le_of_tendsto_of_tendsto hs (ht.const_mul u)
      (Eventually.of_forall fun n => (localBounds n).1),
    fun htyp => le_of_tendsto_of_tendsto (ht.const_mul l) hs
      (Eventually.of_forall fun n => (localBounds n).2 htyp)⟩

end PathData
end ChangeOfMeasure


/-- A quantitative two-sided version of the last paragraph of §13.
D is the no-stop event, G the subset on which the cutoff equals one.
The bound applies to every measurable event, hence also every projected event. -/
theorem normalization_and_tv {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G D : Set Ω} (hG : MeasurableSet G) (hD : MeasurableSet D)
    {x e d : ℝ} (he : 0 ≤ e) (hd : d < 1) (hg : μ.real Gᶜ ≤ d) (hs : ν.real Dᶜ ≤ d)
    (hlo : Real.exp (x - e) * μ.real G ≤ ν.real G)
    (hup : ∀ A, MeasurableSet A → A ⊆ D → ν.real A ≤ Real.exp (x + e) * μ.real A) :
    |x| ≤ e - Real.log (1 - d) ∧
    ∀ A, MeasurableSet A → |ν.real A - μ.real A| ≤
      Real.exp (2 * e - Real.log (1 - d)) - 1 + d := by
  have hstop := hs
  rw [probReal_compl_eq_one_sub hG] at hg
  rw [probReal_compl_eq_one_sub hD] at hs
  have hd' : 0 < 1 - d := sub_pos.mpr hd
  have hu : Real.exp (x - e + Real.log (1 - d)) ≤ Real.exp 0 := by
    rw [Real.exp_zero, Real.exp_add, Real.exp_log hd']
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 - d ≤ μ.real G)
      (Real.exp_pos _).le).trans (hlo.trans measureReal_le_one)
  have hl : 1 - d ≤ Real.exp (x + e) := by
    exact (show 1 - d ≤ ν.real D by linarith).trans ((hup D hD Subset.rfl).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one))
  have hlog := Real.exp_le_exp.mp hu
  have hlog' := (Real.log_le_iff_le_exp hd').mpr hl
  have h1 : |x| ≤ e - Real.log (1 - d) := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : 1 ≤ Real.exp (2 * e - Real.log (1 - d)) :=
    Real.one_le_exp_iff.mpr (by linarith [abs_nonneg x])
  have hdiff (A : Set Ω) (hA : MeasurableSet A) :
      ν.real A - μ.real A ≤ Real.exp (2 * e - Real.log (1 - d)) - 1 + d := by
    have hsub : A ⊆ (A ∩ D) ∪ Dᶜ := by grind
    have ha := (measureReal_mono (μ := ν) hsub).trans (measureReal_union_le ..)
    have hb := (hup _ (hA.inter hD) inter_subset_right).trans
      (mul_le_mul (Real.exp_le_exp.mpr (show x + e ≤ 2 * e - Real.log (1 - d) by linarith))
        (measureReal_mono inter_subset_left) measureReal_nonneg (Real.exp_pos _).le)
    have hmul := mul_le_of_le_one_right (sub_nonneg.mpr h2)
      (measureReal_le_one (μ := μ) (s := A))
    linarith
  refine ⟨h1, fun A hA => abs_le.mpr ⟨?_, hdiff A hA⟩⟩
  have h := hdiff Aᶜ hA.compl
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h
  linarith


def exceptional (m n q : ℝ) := 2 * (16 ^ 128 * m / q) + 2 * (4 ^ 128 * n / q)

def logLoss (m n c q : ℝ) := errorTail c q - Real.log (1 - exceptional m n q)

def tvLoss (m n c q : ℝ) :=
  Real.exp (2 * errorTail c q - Real.log (1 - exceptional m n q)) - 1 + exceptional m n q

theorem exceptional_zero (m n : ℝ) : Tendsto (exceptional m n) atTop (𝓝 0) := by
  unfold exceptional
  simpa using (((tendsto_const_nhds (x := (16 : ℝ) ^ 128 * m)).div_atTop tendsto_id).const_mul 2).add
    (((tendsto_const_nhds (x := (4 : ℝ) ^ 128 * n)).div_atTop tendsto_id).const_mul 2)

theorem losses_zero (m n c : ℝ) :
    Tendsto (logLoss m n c) atTop (𝓝 0) ∧ Tendsto (tvLoss m n c) atTop (𝓝 0) := by
  have h := exceptional_zero m n
  have hl := (h.const_sub (1 : ℝ)).log (by norm_num)
  have he := errorTail_zero c
  unfold logLoss tvLoss
  exact ⟨by simpa using he.sub hl, by simpa using
    ((Real.continuous_exp.continuousAt.tendsto.comp ((he.const_mul 2).sub hl)).sub_const 1).add h⟩

theorem eventually_admissible (m n d : ℝ) :
    ∀ᶠ q in atTop, 1 ≤ q ∧ powerTail d driftExponent q ≤ 1 / 4 ∧ exceptional m n q < 1 := by
  filter_upwards [eventually_ge_atTop 1, eventually_small_drift d,
    (exceptional_zero m n).eventually (gt_mem_nhds zero_lt_one)] with q hq hd he
  exact ⟨hq, hd.le, he⟩

/-- §13 (sc:approx), conditional on the block moments, stopped SDE, residual
estimate and local stochastic identities displayed above. L is the log of
the trial normalizing integral, F the true log integral. The three scale
conditions hold eventually by `eventually_admissible`. -/
theorem stopped_comparison {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {free μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : PathData Ω} {J : ℝ → E →L[ℝ] H} {X N : ℝ → Ω → E} {q m n c d F L : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : 1 ≤ q) (hs : powerTail d driftExponent q ≤ 1 / 4) (he : exceptional m n q < 1)
    (hj : DecreasingNorm J) (hsize : P.size = fun s ω => ‖J s (X s ω)‖)
    (ht : BlockMoment μ q m P.size)
    (hN : BlockMoment ν q n (fun s ω => ‖J s (N s ω)‖))
    (hx : ∀ᵐ ω ∂ν, ∃ b, TrialPath J q d (fun s => X s ω) (fun s => N s ω) b)
    (hD : MeasurableSet (noStop q P.size)) (hG : MeasurableSet (typical q P.size))
    (h : P.LocalChange free μ ν q F L)
    (hr : ∀ ω ∈ noStop q P.size, ∀ s, q ≤ s → |P.residual ω s| ≤ errorRate c s) :
    |F - L| ≤ logLoss m n c q ∧
    ∀ A, MeasurableSet A → |ν.real A - μ.real A| ≤ tvLoss m n c q := by
  have hq0 : 0 < q := by linarith
  have hpos : 0 ≤ errorTail c q := by
    rw [errorTail, ← powerTail_eq _ hq0 errorExponent_lt]
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have : 0 < t := hq0.trans ht
    positivity
  have ht' : μ.real (typical q P.size)ᶜ ≤ exceptional m n q :=
    (typical_bound hq hm ht).trans (le_add_of_nonneg_right (by positivity))
  have hn' : ν.real (noStop q P.size)ᶜ ≤ exceptional m n q := by
    rw [hsize]
    exact (trial_stop_bound hj hq hn hd hs hN hx).trans (le_add_of_nonneg_left (by positivity))
  exact normalization_and_tv hG hD hpos he ht' hn'
    ((PathData.compare_on_noStop h hq hc hr hG inter_subset_left).2 Subset.rfl)
    fun _ hA ha => (PathData.compare_on_noStop h hq hc hr hA ha).1

/-- The additive constant retained in (sc:log), for a bounded cutoff f.
The formula for log holds also in the presence of zeros of the cutoff. -/
theorem center_log_integral (μ : Measure Ω) (f V : Ω → ℝ) (a : ℝ)
    (h : 0 < ∫ ω, f ω * Real.exp (-V ω) ∂μ) :
    Real.log (∫ ω, f ω * Real.exp (-V ω) ∂μ) =
      -a + Real.log (∫ ω, f ω * Real.exp (-(V ω - a)) ∂μ) := by
  have he : (fun ω => f ω * Real.exp (-(V ω - a))) =
      fun ω => Real.exp a * (f ω * Real.exp (-V ω)) := by
    funext ω
    rw [neg_sub, sub_eq_add_neg, Real.exp_add]
    ring
  rw [he, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_exp]
  ring


section Coupling

def density (q m v : ℝ) := cutoff q m * Real.exp (-v)

lemma continuous_density (q : ℝ) :
    Continuous (fun x : ℝ × ℝ => density q x.1 x.2) := by
  unfold density cutoff
  fun_prop

/-- The fixed-scale data of §14 on the common probability space.
M is the scale norm, V is the potential after subtracting its value at zero. -/
structure CoupledInput (μ : Measure Ω) (q b c : ℝ) (M V : Ω → ℝ) : Prop where
  normMeas : Measurable M
  potMeas : Measurable V
  onSupport : ∀ ω, 8 * M ω < barrier q → |V ω| ≤ b
  momentInt : Integrable (fun ω => M ω ^ 128) μ
  moment : (∫ ω, M ω ^ 128 ∂μ) ≤ c * q ^ 32

def partition (μ : Measure Ω) (q : ℝ) (M V : Ω → ℝ) :=
  ∫ ω, density q (M ω) (V ω) ∂μ

namespace CoupledInput

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {M V : Ω → ℝ} {q b c : ℝ}

omit [IsProbabilityMeasure μ] in
lemma upper (h : CoupledInput μ q b c M V) (hq : 1 ≤ q) (ω : Ω) :
    ‖density q (M ω) (V ω)‖ ≤ Real.exp b := by
  unfold density
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cutoff_range _ _).1 (Real.exp_pos _).le)]
  by_cases hh : cutoff q (M ω) = 0
  · rw [hh, zero_mul]
    exact (Real.exp_pos _).le
  have hv := h.onSupport ω (cutoff_support (by linarith : 0 < q) hh)
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (cutoff_range _ _).2).trans
    (Real.exp_le_exp.mpr (neg_le_abs _ |>.trans hv))

omit [IsProbabilityMeasure μ] in
lemma measurable (h : CoupledInput μ q b c M V) :
    Measurable (fun ω => density q (M ω) (V ω)) :=
  (continuous_density q).measurable.comp (h.normMeas.prodMk h.potMeas)

lemma integrable (h : CoupledInput μ q b c M V) (hq : 1 ≤ q) :
    Integrable (fun ω => density q (M ω) (V ω)) μ :=
  (integrable_const (Real.exp b)).mono' h.measurable.aestronglyMeasurable
    (ae_of_all _ (h.upper hq))

/-- Quantitative positivity using only the one-time moment (sc:normal). -/
lemma partition_lower (h : CoupledInput μ q b c M V) (hq : 1 ≤ q) :
    Real.exp (-b) * (1 - 16 ^ 128 * c / q) ≤ partition μ q M V := by
  have hp : 0 < q := by linarith
  let a := 16 ^ 128 / q ^ 33
  have ha : 0 ≤ a := by unfold a; positivity
  have hb (ω : Ω) :
      Real.exp (-b) * (1 - a * M ω ^ 128) ≤ density q (M ω) (V ω) := by
    by_cases hm : 16 * M ω ≤ barrier q
    · have hv := h.onSupport ω (by linarith [one_le_barrier hq])
      rw [density, cutoff_one hp hm, one_mul]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le
        (sub_le_self _ (mul_nonneg ha (Even.pow_nonneg (by decide : Even 128) _)))).trans
          (Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans hv)))
    · have hm' := (barrier_pow hq).trans (pow_le_pow_left₀
        (barrier_pos hp).le (le_of_not_ge hm) 128)
      rw [mul_pow] at hm'
      have h1 : 1 ≤ a * M ω ^ 128 := by
        unfold a
        rw [div_mul_eq_mul_div]
        exact (one_le_div (by positivity)).mpr hm'
      exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr h1)).trans
        (mul_nonneg (cutoff_range _ _).1 (Real.exp_pos _).le)
  have hi := (integrable_const (1 : ℝ) (μ := μ)).sub (h.momentInt.const_mul a)
  have hlo := integral_mono (hi.const_mul (Real.exp (-b))) (h.integrable hq) hb
  simp only [Pi.sub_apply, integral_const_mul, integral_sub (integrable_const _)
    (h.momentInt.const_mul a), integral_const, probReal_univ, one_smul] at hlo
  refine le_trans ?_ hlo
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h.moment ha).trans_eq ?_
  unfold a
  field_simp

end CoupledInput

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated]

/-- Weighted integral for a bounded test in the fixed-scale coupling. -/
def numerator (μ : Measure Ω) (q : ℝ) (M V T : Ω → ℝ) :=
  ∫ ω, density q (M ω) (V ω) * T ω ∂μ

/-- Convergence in probability of the three coupled inputs suffices.
Pass to successive subsequences and apply dominated convergence. -/
theorem numerator_tendsto {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M V T : α → Ω → ℝ} {M₀ V₀ T₀ : Ω → ℝ} {q b c : ℝ}
    (hq : 1 ≤ q) (h : ∀ a, CoupledInput μ q b c (M a) (V a))
    (hm : TendstoInMeasure μ M l M₀) (hv : TendstoInMeasure μ V l V₀)
    (ht : TendstoInMeasure μ T l T₀) (hmeas : ∀ a, Measurable (T a))
    (hb : ∀ a ω, ‖T a ω‖ ≤ 1) :
    Tendsto (fun a => numerator μ q (M a) (V a) (T a)) l (𝓝 (numerator μ q M₀ V₀ T₀)) := by
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro x hx
  by_contra hn
  obtain ⟨U, hU, hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨y, hy, hyU⟩ := extraction_of_frequently_atTop hf
  obtain ⟨z, hz, hzM⟩ := (hm.comp (hx.comp hy.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨w, hw, hwV⟩ :=
    (hv.comp ((hx.comp hy.tendsto_atTop).comp hz.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨r, hr, hrT⟩ :=
    (ht.comp (((hx.comp hy.tendsto_atTop).comp hz.tendsto_atTop).comp
      hw.tendsto_atTop)).exists_seq_tendsto_ae
  let a (n : ℕ) := x (y (z (w (r n))))
  have hlim : Tendsto (fun n => numerator μ q (M (a n)) (V (a n)) (T (a n))) atTop
      (𝓝 (numerator μ q M₀ V₀ T₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp b)
      (fun n => ((h (a n)).measurable.mul (hmeas (a n))).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      exact ae_of_all μ fun ω => (norm_mul_le ..).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hb _ _)).trans ((h _).upper hq ω))
    · filter_upwards [hzM, hwV, hrT] with ω hm' hv' ht'
      exact (((continuous_density q).continuousAt.tendsto.comp
        ((hm'.comp hw.tendsto_atTop).prodMk_nhds hv')).comp hr.tendsto_atTop).mul ht'
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_mem_set.mpr hU)).exists
  exact hyU (z (w (r n))) hn

theorem partition_tendsto {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M V : α → Ω → ℝ} {M₀ V₀ : Ω → ℝ} {q b c : ℝ}
    (hq : 1 ≤ q) (h : ∀ a, CoupledInput μ q b c (M a) (V a))
    (hm : TendstoInMeasure μ M l M₀) (hv : TendstoInMeasure μ V l V₀) :
    Tendsto (fun a => partition μ q (M a) (V a)) l (𝓝 (partition μ q M₀ V₀)) := by
  have ht : TendstoInMeasure μ (fun _ _ => (1 : ℝ)) l (fun _ => 1) := by
    intro ε hε
    simp [not_le.mpr hε]
    exact tendsto_const_nhds
  simpa only [numerator, mul_one, partition] using numerator_tendsto hq h hm hv ht
    (fun _ => measurable_const) (fun _ _ => by simp)

theorem centered_log_tendsto [l.NeBot] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M V : α → Ω → ℝ} {M₀ V₀ : Ω → ℝ} {q b c : ℝ}
    (hq : 1 ≤ q) (hsmall : 16 ^ 128 * c / q < 1)
    (h : ∀ a, CoupledInput μ q b c (M a) (V a))
    (hm : TendstoInMeasure μ M l M₀) (hv : TendstoInMeasure μ V l V₀) :
    0 < partition μ q M₀ V₀ ∧
    Tendsto (fun a => Real.log (partition μ q (M a) (V a))) l
      (𝓝 (Real.log (partition μ q M₀ V₀))) := by
  have ht := partition_tendsto hq h hm hv
  have hp : 0 < partition μ q M₀ V₀ :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos (-b)) (sub_pos.mpr hsmall))
      (ge_of_tendsto' ht fun a => (h a).partition_lower hq)
  exact ⟨hp, ht.log hp.ne'⟩

theorem normalized_test_tendsto [l.NeBot] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M V T : α → Ω → ℝ} {M₀ V₀ T₀ : Ω → ℝ} {q b c : ℝ}
    (hq : 1 ≤ q) (hsmall : 16 ^ 128 * c / q < 1)
    (h : ∀ a, CoupledInput μ q b c (M a) (V a))
    (hm : TendstoInMeasure μ M l M₀) (hv : TendstoInMeasure μ V l V₀)
    (ht : TendstoInMeasure μ T l T₀) (hmeas : ∀ a, Measurable (T a))
    (hb : ∀ a ω, ‖T a ω‖ ≤ 1) :
    Tendsto (fun a => numerator μ q (M a) (V a) (T a) / partition μ q (M a) (V a)) l
      (𝓝 (numerator μ q M₀ V₀ T₀ / partition μ q M₀ V₀)) :=
  (numerator_tendsto hq h hm hv ht hmeas hb).div (partition_tendsto hq h hm hv)
    (centered_log_tendsto hq hsmall h hm hv).1.ne'

end Coupling


section Removal

variable {α : Type*} {l : Filter α}

def Approximated (l : Filter α) (f : α → ℝ) (e : ℝ) : Prop :=
  ∃ g : α → ℝ, ∃ b : ℝ, Tendsto g l (𝓝 b) ∧ ∀ᶠ a in l, |f a - g a| ≤ e

/-- Cauchy argument for removal of the scale. The filter can mix any number
of graph sequences, so the result applies to a common limit across families. -/
theorem remove_scale [l.NeBot] {f : α → ℝ} {loss : ℝ → ℝ}
    (h0 : Tendsto loss atTop (𝓝 0))
    (h : ∀ᶠ q in atTop, Approximated l f (loss q)) : ∃ b, Tendsto f l (𝓝 b) := by
  suffices hc : Cauchy (map f l) from CompleteSpace.complete hc
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨q, ⟨g, b, hg, hf⟩, he⟩ :=
    (h.and (h0.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))).exists
  refine ⟨Metric.ball b (ε / 2), ?_, ?_⟩
  · change ∀ᶠ a in l, dist (f a) b < ε / 2
    filter_upwards [hf, (Metric.tendsto_nhds.mp hg) (ε / 4) (by positivity)] with a ha hb
    rw [← Real.dist_eq] at ha
    linarith [dist_triangle (f a) (g a) b]
  · intro x hx y hy
    rw [Metric.mem_ball] at hx hy
    linarith [dist_triangle_right x y b]

/-- A set of local stochastic witnesses for a single graph and scale.
The path space and normed spaces may vary from one graph to the next. -/
structure StoppedModel (q m n c d F L : ℝ) where
  Path : Type
  E : Type
  H : Type
  [meas : MeasurableSpace Path]
  [groupE : NormedAddCommGroup E]
  [normE : NormedSpace ℝ E]
  [completeE : CompleteSpace E]
  [groupH : NormedAddCommGroup H]
  [normH : NormedSpace ℝ H]
  [completeH : CompleteSpace H]
  free : Measure Path
  μ : Measure Path
  ν : Measure Path
  [trueProb : IsProbabilityMeasure μ]
  [trialProb : IsProbabilityMeasure ν]
  data : PathData Path
  J : ℝ → E →L[ℝ] H
  X : ℝ → Path → E
  N : ℝ → Path → E
  decreasing : DecreasingNorm J
  size : data.size = fun s ω => ‖J s (X s ω)‖
  trueMoment : BlockMoment μ q m data.size
  noiseMoment : BlockMoment ν q n (fun s ω => ‖J s (N s ω)‖)
  sde : ∀ᵐ ω ∂ν, ∃ b, TrialPath J q d (fun s => X s ω) (fun s => N s ω) b
  measD : MeasurableSet (noStop q data.size)
  measG : MeasurableSet (typical q data.size)
  change : data.LocalChange free μ ν q F L
  error : ∀ ω ∈ noStop q data.size, ∀ s, q ≤ s → |data.residual ω s| ≤ errorRate c s

theorem StoppedModel.log_bound {q m n c d F L : ℝ} (model : StoppedModel q m n c d F L)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : 1 ≤ q) (hs : powerTail d driftExponent q ≤ 1 / 4) (he : exceptional m n q < 1) :
    |F - L| ≤ logLoss m n c q := by
  cases model with
  | mk _ _ _ _ _ _ _ _ _ _ hj hsize ht hN hx hD hG h hr =>
    exact (stopped_comparison hm hn hc hd hq hs he hj hsize ht hN hx hD hG h hr).1

theorem partition_shift (μ : Measure Ω) (q : ℝ) (M V : Ω → ℝ) (a : ℝ)
    (hp : 0 < partition μ q M V) :
    Real.log (partition μ q M (fun ω => V ω + a)) =
      -a + Real.log (partition μ q M V) := by
  have he : (fun ω => density q (M ω) (V ω + a)) =
      fun ω => Real.exp (-a) * density q (M ω) (V ω) := by
    funext ω
    unfold density
    rw [neg_add, Real.exp_add]
    ring
  unfold partition at *
  rw [he, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]

end Removal


section VacuumLimit

variable {α : Type*} {I : α → Type*} [∀ a, Fintype (I a)] {l : Filter α}
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Inputs still needed at a fixed scale. The logarithm in the path density
is the raw trial integral. Its zero-field constant is the formal cubic
cumulant. The independent nonzero-field argument must identify this with
the solution of the triangular evolution in §12. -/
structure FixedScale (l : Filter α) (μ : Measure Ω) (I : α → Type*) [∀ a, Fintype (I a)]
    (F A₂ A₃ : α → ℝ) (q m n c d : ℝ) where
  G : ∀ a, Graph (I a)
  same₂ : ∀ a, (G a).A₂ = A₂ a
  same₃ : ∀ a, (G a).A₃ = A₃ a
  Y : ∀ a, I a → Ω → ℝ
  wick : ∀ a, WickRule μ (G a).K (Y a)
  M : α → Ω → ℝ
  V : α → Ω → ℝ
  M₀ : Ω → ℝ
  V₀ : Ω → ℝ
  b : ℝ
  moment : ℝ
  small : 16 ^ 128 * moment / q < 1
  inputs : ∀ a, CoupledInput μ q b moment (M a) (V a)
  normLimit : TendstoInMeasure μ M l M₀
  potLimit : TendstoInMeasure μ V l V₀
  model : ∀ a, StoppedModel q m n c d (F a) (Real.log (partition μ q (M a)
    (fun ω => V a ω + Graph.cubicCumulant μ ((G a).U (Y a)) ((G a).W (Y a)))))
  bound : ℝ
  blocks : ∀ a, (G a).HeatBlocks bound
  firstLimit : ℝ
  pairLimit : ℕ → ℝ
  tripleLimit : ℕ × ℕ × ℕ → ℝ
  highLimit : ℕ → ℝ
  squareLimit : ℕ × ℕ × ℕ → ℝ
  firstFixed : Tendsto (fun a => (G a).P) l (𝓝 firstLimit)
  pairFixed : ∀ j, Tendsto (fun a => (blocks a).pairTerm j) l (𝓝 (pairLimit j))
  tripleFixed : ∀ x, Tendsto (fun a => (blocks a).tripleTerm x) l (𝓝 (tripleLimit x))
  highFixed : ∀ j, Tendsto (fun a => (blocks a).high.term j) l (𝓝 (highLimit j))
  squareFixed : ∀ x : ℕ × ℕ × ℕ,
    Tendsto (fun a => (blocks a).square.term x.1 x.2.1 x.2.2) l (𝓝 (squareLimit x))

variable [l.IsCountablyGenerated] [l.NeBot] {F A₂ A₃ : α → ℝ} {q m n c d : ℝ}

theorem FixedScale.approx (h : FixedScale l μ I F A₂ A₃ q m n c d)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : 1 ≤ q) (hs : powerTail d driftExponent q ≤ 1 / 4) (he : exceptional m n q < 1) :
    Approximated l (fun a => F a - 12 * A₂ a + 288 * A₃ a) (logLoss m n c q) := by
  have hl := (centered_log_tendsto hq h.small h.inputs h.normLimit h.potLimit).2
  have hr := Graph.HeatBlocks.regular_tendsto h.blocks h.firstFixed h.pairFixed h.tripleFixed
  have hf := Graph.finitePart_tendsto (fun a => (h.blocks a).sizes')
    (fun a => (h.blocks a).high) (fun a => (h.blocks a).square) hr h.highFixed h.squareFixed
  refine ⟨_, _, hl.sub hf, Eventually.of_forall fun a => ?_⟩
  have hp : 0 < partition μ q (h.M a) (h.V a) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sub_pos.mpr h.small))
      ((h.inputs a).partition_lower hq)
  have hb := (h.model a).log_bound hm hn hc hd hq hs he
  rw [Graph.cubicCumulant_eq (h.wick a), partition_shift _ _ _ _ _ hp] at hb
  dsimp only
  rw [← h.same₂ a, ← h.same₃ a, (h.G a).subtracted_identity]
  convert hb using 2
  ring

/-- Conditional (vac:lemma). Given the explicit `FixedScale` inputs for
all sufficiently large scales with uniform moment, drift and error constants,
the full subtracted log integrals converge along the graph filter. -/
theorem subtracted_limit
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ᶠ q in atTop, Nonempty (FixedScale l μ I F A₂ A₃ q m n c d)) :
    ∃ b, Tendsto (fun a => F a - 12 * A₂ a + 288 * A₃ a) l (𝓝 b) := by
  apply remove_scale (losses_zero m n c).1
  filter_upwards [h, eventually_admissible m n d] with q hq ha
  exact hq.some.approx hm hn hc hd ha.1 ha.2.1 ha.2.2

end VacuumLimit


section Pressure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def squareRow (w : ι → ℝ) (C : ι → ι → ℝ) (i : ι) :=
  ∑ j, w i * w j * C i j ^ 4

def cubeRow (w : ι → ℝ) (C : ι → ι → ℝ) (i : ι) :=
  ∑ j, ∑ k, w i * w j * w k * triangle C i j k

theorem Graph.A₂_row (g : Graph ι) :
    g.A₂ = ∑ i, g.lam i ^ 2 * squareRow g.w g.C i := by
  simp only [Graph.A₂, Graph.a₂, pair, squareRow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Graph.A₃_row (g : Graph ι) :
    g.A₃ = ∑ i, g.lam i ^ 3 * cubeRow g.w g.C i := by
  simp only [Graph.A₃, Graph.a₃, triple, cubeRow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

lemma signed_rows (a : κ → ℝ) (M : κ → ι → ℝ) (R : ι → ℝ)
    (h : ∀ i, ∑ j, a j * M j i = 0) :
    ∑ j, a j * (∑ i, M j i * R i) = 0 := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h, zero_mul, Finset.sum_const_zero]

/-- §15 pressure comparison. No estimate on either counterterm is needed. -/
theorem signed_cancellation (G : κ → Graph ι) (a F : κ → ℝ)
    {w : ι → ℝ} {C : ι → ι → ℝ} (hw : ∀ j, (G j).w = w) (hC : ∀ j, (G j).C = C)
    (hs : ∀ i, ∑ j, a j * (G j).lam i ^ 2 = 0)
    (ht : ∀ i, ∑ j, a j * (G j).lam i ^ 3 = 0) :
    ∑ j, a j * (F j - 12 * (G j).A₂ + 288 * (G j).A₃) = ∑ j, a j * F j := by
  have h2 : ∑ j, a j * (G j).A₂ = 0 := by
    simp only [Graph.A₂_row, hw, hC]
    exact signed_rows a (fun j i => (G j).lam i ^ 2) (squareRow w C) hs
  have h3 : ∑ j, a j * (G j).A₃ = 0 := by
    simp only [Graph.A₃_row, hw, hC]
    exact signed_rows a (fun j i => (G j).lam i ^ 3) (cubeRow w C) ht
  simp only [mul_add, mul_sub, mul_left_comm (a _) (12 : ℝ), mul_left_comm (a _) (288 : ℝ),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, h3,
    mul_zero, sub_zero, add_zero]

theorem signed_pressure_tendsto {α : Type*} {I : α → Type*} [∀ x, Fintype (I x)]
    {l : Filter α} (G : ∀ x, κ → Graph (I x)) (a b : κ → ℝ) (F : α → κ → ℝ)
    {w : ∀ x, I x → ℝ} {C : ∀ x, I x → I x → ℝ}
    (hw : ∀ x j, (G x j).w = w x) (hC : ∀ x j, (G x j).C = C x)
    (hs : ∀ x i, ∑ j, a j * (G x j).lam i ^ 2 = 0)
    (ht : ∀ x i, ∑ j, a j * (G x j).lam i ^ 3 = 0)
    (h : ∀ j, Tendsto (fun x => F x j - 12 * (G x j).A₂ + 288 * (G x j).A₃) l (𝓝 (b j))) :
    Tendsto (fun x => ∑ j, a j * F x j) l (𝓝 (∑ j, a j * b j)) := by
  refine (tendsto_finsetSum _ fun j _ => (h j).const_mul (a j)).congr' ?_
  exact Eventually.of_forall fun x =>
    signed_cancellation (G x) a (F x) (hw x) (hC x) (hs x) (ht x)

end Pressure


section Smears

/-- A normalized bounded observable can be integrated by its level sets. -/
lemma tail_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    IntegrableOn (fun t : ℝ => μ.real {ω | t ≤ f ω}) (Ioc 0 1) := by
  have hanti : Antitone (fun t : ℝ => μ.real {ω | t ≤ f ω}) :=
    fun _ _ h => measureReal_mono fun _ hx => h.trans hx
  refine (integrableOn_const (C := (1 : ℝ)) (by finiteness :
    volume (Ioc (0 : ℝ) 1) ≠ ⊤)).mono' hanti.measurable.aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

lemma unit_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (hb : ∀ ω, f ω ∈ Icc (0 : ℝ) 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all μ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2)

theorem tv_test_bound {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {e : ℝ} (htv : ∀ A, MeasurableSet A → |ν.real A - μ.real A| ≤ e)
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ ω, f ω ∈ Icc (0 : ℝ) 1) :
    |(∫ ω, f ω ∂ν) - ∫ ω, f ω ∂μ| ≤ e := by
  have h (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      (∫ ω, f ω ∂ρ) = ∫ t in Ioc (0 : ℝ) 1, ρ.real {ω | t ≤ f ω} :=
    (unit_integrable ρ hf hb).integral_eq_integral_Ioc_meas_le
      (ae_of_all ρ fun ω => (hb ω).1) (ae_of_all ρ fun ω => (hb ω).2)
  rw [h ν, h μ, ← integral_sub (tail_integrable ν f) (tail_integrable μ f), ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := e) (by finiteness) ?_).trans_eq ?_
  · intro t _
    rw [Real.norm_eq_abs]
    exact htv _ (measurableSet_le measurable_const hf)
  · simp [Real.volume_real_Ioc]

/-- The mean-square estimate needed for a single bounded Lipschitz test.
D can be the sum of squared errors on the finite list of smears. -/
theorem test_square_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g D : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hi : Integrable D μ)
    (hd : ∀ ω, (f ω - g ω) ^ 2 ≤ D ω) :
    ((∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, D ω ∂μ := by
  let a := (∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ
  have hu : ∀ ω, 2 * a * (f ω - g ω) - a ^ 2 ≤ D ω := fun ω => by
    nlinarith [hd ω, sq_nonneg (f ω - g ω - a)]
  have hfg : Integrable (fun ω => f ω - g ω) μ := hf.sub hg
  have hp := integral_mono ((hfg.const_mul (2 * a)).sub (integrable_const (a ^ 2))) hi hu
  change (∫ ω, 2 * a * (f ω - g ω) - a ^ 2 ∂μ) ≤ _ at hp
  rw [integral_sub (hfg.const_mul (2 * a)) (integrable_const _), integral_const_mul,
    integral_sub hf hg, integral_const, probReal_univ, one_smul] at hp
  change a ^ 2 ≤ _
  unfold a at *
  linarith only [hp]

/-- Comparison of true field and trial observables. For f = f(Φ), g = f(X_q)
the last hypothesis is the unit Lipschitz inequality and the mean-square
smear bound. This version also applies to a finite vector of tests. -/
theorem smear_bound {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {e r : ℝ} (htv : ∀ A, MeasurableSet A → |ν.real A - μ.real A| ≤ e)
    {f g D : Ω → ℝ} (hf : Integrable f μ) (hg : Measurable g)
    (hb : ∀ ω, g ω ∈ Icc (0 : ℝ) 1) (hi : Integrable D μ)
    (hd : ∀ ω, (f ω - g ω) ^ 2 ≤ D ω) (hr : (∫ ω, D ω ∂μ) ≤ r) :
    |(∫ ω, f ω ∂μ) - ∫ ω, g ω ∂ν| ≤ Real.sqrt r + e := by
  have h := (test_square_bound hf (unit_integrable μ hg hb) hi hd).trans hr
  have h1 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs] at h1
  have h2 := tv_test_bound htv hg hb
  rw [abs_sub_comm] at h2
  exact (abs_sub_le ..).trans (add_le_add h1 h2)


/-- A test of a finite vector of smears, on a path space which may depend
on the graph. For the last parameter r one only needs an eventual bound
along the graph filter, as in the iterated limit in §14. -/
theorem smear_approx {α : Type*} {l : Filter α}
    {P : α → Type*} [∀ a, MeasurableSpace (P a)]
    {μ ν : ∀ a, Measure (P a)} [∀ a, IsProbabilityMeasure (μ a)] [∀ a, IsProbabilityMeasure (ν a)]
    {f g D : ∀ a, P a → ℝ} {e r b : ℝ}
    (htv : ∀ a A, MeasurableSet A → |(ν a).real A - (μ a).real A| ≤ e)
    (hf : ∀ a, Integrable (f a) (μ a)) (hg : ∀ a, Measurable (g a))
    (hb : ∀ a ω, g a ω ∈ Icc (0 : ℝ) 1) (hi : ∀ a, Integrable (D a) (μ a))
    (hd : ∀ a ω, (f a ω - g a ω) ^ 2 ≤ D a ω)
    (hr : ∀ᶠ a in l, (∫ ω, D a ω ∂μ a) ≤ r)
    (ht : Tendsto (fun a => ∫ ω, g a ω ∂ν a) l (𝓝 b)) :
    Approximated l (fun a => ∫ ω, f a ω ∂μ a) (Real.sqrt r + e) := by
  exact ⟨_, _, ht, hr.mono fun a ha =>
    smear_bound (htv a) (hf a) (hg a) (hb a) (hi a) (hd a) ha⟩

/-- Removal of q at the level of bounded Lipschitz expectations.
The two fixed-scale premises are supplied by `smear_approx` using
`stopped_comparison` and `normalized_test_tendsto` after identifying
the trial marginal. -/
theorem smear_limit {α : Type*} {l : Filter α} [l.NeBot] {field : α → ℝ}
    {r : ℝ → ℝ} (m n c : ℝ) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ q in atTop, Approximated l field (Real.sqrt (r q) + tvLoss m n c q)) :
    ∃ b, Tendsto field l (𝓝 b) := by
  have h0 : Tendsto (fun q => Real.sqrt (r q) + tvLoss m n c q) atTop (𝓝 0) := by
    simpa using hr.sqrt.add (losses_zero m n c).2
  exact remove_scale h0 h

end Smears

end Ordered.Scale
