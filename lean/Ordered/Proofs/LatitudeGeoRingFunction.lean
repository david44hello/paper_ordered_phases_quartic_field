-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingMean

/-! Strong convergence of functions of the spherical graph operators. The Lipschitz comparison with the time averages gives the difference of the two operators, and the scalar functions may depend on the mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Charts

namespace Spectral
variable {Z : Type*} [MeasurableSpace Z] {σ : Measure Z} [IsFiniteMeasure σ]
  {κ ι : Type*} [Countable κ] [Fintype ι] [DecidableEq ι] (E : Frame σ κ) (V : System σ ι)

omit [Countable κ] in
theorem spec_mem (g : ι → ℝ) : MemLp (spec V g) 2 (σ.prod σ) := by
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ?_
  have h := Square.square_norm (μ := σ) (spec_meas V g)
  rw [spec_norm] at h
  by_contra hc
  rw [not_lt,top_le_iff] at hc
  rw [hc] at h
  simp at h

theorem compare_norm {F G : Z × Z → ℝ} (hF : Measurable F) (hG : Measurable G) {b b' : κ → ℝ}
    (h : Acts E F b) (h' : Acts E G b') {g g' : ι → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ i k, |g i - b k| ≤ L*|g' i - b' k|) (h0 : ∀ k, |b k| ≤ L*|b' k|) :
    eLpNorm (spec V g - F) 2 (σ.prod σ) ≤
      ENNReal.ofReal L * eLpNorm (spec V g' - G) 2 (σ.prod σ) := by
  refine (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).mp ?_
  rw [mul_pow,Square.square_norm ((spec_meas V g).sub hF),
    Square.square_norm ((spec_meas V g').sub hG),← ENNReal.ofReal_pow hL]
  exact compare E V hF hG h h' hl h0

omit [Countable κ] in
theorem scalar_norm {g g' : ι → ℝ} {L : ℝ} (hL : 0 ≤ L) (h : ∀ i, |g i| ≤ L*|g' i|) :
    eLpNorm (spec V g) 2 (σ.prod σ) ≤ ENNReal.ofReal L * eLpNorm (spec V g') 2 (σ.prod σ) := by
  refine (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).mp ?_
  rw [mul_pow,Square.square_norm (spec_meas V g),Square.square_norm (spec_meas V g'),
    spec_norm,spec_norm,← ENNReal.ofReal_pow hL,← ENNReal.ofReal_mul (sq_nonneg L)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs (g i),← sq_abs (g' i),← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

end Spectral

namespace Physical
open FiniteParts FiniteParts.Flux Curvature RingModes AxisCells Square

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)
variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
variable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S)
  {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
  (hn : ∀ r, 2 ≤ n r) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
  (hN : Tendsto N atTop atTop) (hN2 : ∀ r, 2 ≤ N r)

abbrev specAt (g : ℕ → ℝ → ℝ) (r : ℕ) : Angles × Angles → ℝ :=
  Spectral.spec (P.ringSystem (hn r) (m r)) fun α => g r (frequency P.radius_pos (hn r) α)

include hS hn' hm hN hN2 in
theorem ring_average_limit : Tendsto (fun r => eLpNorm
    (P.specAt hn (m := m) (fun _ w => P.period*(1/w^2)) r - P.meanPer a K) 2
      (P.angleMeasure.prod P.angleMeasure)) atTop (𝓝 0) := by
  let ν := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
  have h := P.base_strong a K hℓ hT S hS hn hn' hm hN hN2
  let H := fun p : Coordinates × Coordinates => P.per a K p.1 p.2
  let C := fun r (p : Coordinates × Coordinates) => (P.ring_valid (n r) (m r) (N r)).C
    (P.label (n r) (m r) (N r) p.1) (P.label (n r) (m r) (N r) p.2)
  have mC (r) : Measurable (C r) := h.meas r
  have mH : Measurable H := P.per_measurable a K
  have hle := P.pair_lower hℓ hT
  have hC (r) : MemLp (C r) 2 (P.boxMeasure.prod P.boxMeasure) := (h.mem r).mono_measure hle
  have hH : MemLp H 2 (P.boxMeasure.prod P.boxMeasure) := P.per_mem a K
  let c := (P.timeMeasure.prod P.timeMeasure) univ
  have hc : c ≠ ∞ := measure_ne_top _ _
  have hb (r) : eLpNorm (P.specAt hn (m := m) (fun _ w => P.period*(1/w^2)) r - P.meanPer a K) 2
      (P.angleMeasure.prod P.angleMeasure) ≤ c^(1/(2:ℝ)) * eLpNorm (C r - H) 2 (ν.prod ν) := by
    have e1 : P.specAt hn (m := m) (fun _ w => P.period*(1/w^2)) r = P.mean (C r) :=
      funext fun w => (P.mean_ring (N := N r) (hn r) w).symm
    rw [e1,show P.meanPer a K = P.mean H from rfl,
      eLpNorm_congr_ae (P.mean_sub (mC r) mH (hC r) hH)]
    refine le_trans ?_ (mul_le_mul' le_rfl (eLpNorm_mono_measure _ hle))
    refine (ENNReal.pow_le_pow_left_iff (n := 2) (by norm_num)).mp ?_
    have hh : (c^(1/(2:ℝ)))^2 = c := by
      rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
      norm_num
    rw [mul_pow,hh,square_norm (P.mean_measurable ((mC r).sub mH)),square_norm ((mC r).sub mH)]
    exact P.mean_norm ((mC r).sub mH)
  have ht := ENNReal.Tendsto.const_mul (a := c^(1/(2:ℝ))) h.norm
    (.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc))
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hb

theorem meanPer_mem : MemLp (P.meanPer a K) 2 (P.angleMeasure.prod P.angleMeasure) := by
  have mH := P.per_measurable a K
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ?_
  have h := (P.mean_norm mH).trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _)
    (square_finite mH (P.per_mem a K)))
  rw [← square_norm (P.mean_measurable mH)] at h
  by_contra hc
  rw [not_lt,top_le_iff] at hc
  rw [show eLpNorm (P.mean fun p => P.per a K p.1 p.2) 2 (P.angleMeasure.prod P.angleMeasure) = ∞
    from hc] at h
  simp at h

include hS hn' hm hN hN2 in
/-- Convergence for scalar functions which are Lipschitz in 1/w², with mesh dependent approximations. -/
theorem function_strong {g : ℝ → ℝ} {gr : ℕ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h1 : ∀ u w, 1 ≤ u → 1 ≤ w → |g u - g w| ≤ L*|1/u^2 - 1/w^2|)
    (h2 : ∀ w, 1 ≤ w → |g w| ≤ L*|1/w^2|)
    (h3 : ∀ δ > 0, ∀ᶠ r in atTop, ∀ w, 1 ≤ w → w^2*|gr r w - g w| ≤ δ)
    {F : Angles × Angles → ℝ} (hF : Measurable F)
    (hF2 : MemLp F 2 (P.angleMeasure.prod P.angleMeasure))
    (hA : Spectral.Acts (P.ringFrame a K) F (fun k => g (cylinderFreq P.R k.1))) :
    Strong (P.angleMeasure.prod P.angleMeasure) 2 (P.specAt hn (m := m) gr) F := by
  have hT0 := P.period_pos
  let W := P.meanPer a K
  let x := fun r => eLpNorm (P.specAt hn (m := m) (fun _ w => P.period*(1/w^2)) r - W) 2
    (P.angleMeasure.prod P.angleMeasure)
  have hx : Tendsto x atTop (𝓝 0) := P.ring_average_limit a K hℓ hT S hS hn hn' hm hN hN2
  let B := eLpNorm W 2 (P.angleMeasure.prod P.angleMeasure)
  have hB : B ≠ ∞ := (P.meanPer_mem a K).eLpNorm_ne_top
  have hdiv {u w c : ℝ} : c*|1/u^2-1/w^2| = c/P.period*|P.period*(1/u^2)-P.period*(1/w^2)| := by
    rw [← mul_sub,abs_mul,abs_of_pos hT0]; field_simp
  have hdiv' {w c : ℝ} : c*|1/w^2| = c/P.period*|P.period*(1/w^2)| := by
    rw [abs_mul,abs_of_pos hT0]; field_simp
  have b1 (r) : eLpNorm (P.specAt hn (m := m) (fun _ => g) r - F) 2
      (P.angleMeasure.prod P.angleMeasure) ≤ ENNReal.ofReal (L/P.period) * x r :=
    Spectral.compare_norm (P.ringFrame a K) _ hF (P.mean_measurable (P.per_measurable a K)) hA
      (P.mean_acts a K) (by positivity)
      (fun α k => (h1 _ _ (P.freq_ge (hn r) (m r) α) (Resolution.freq_one _)).trans_eq hdiv)
      (fun k => (h2 _ (Resolution.freq_one _)).trans_eq hdiv')
  have b2 (r) : eLpNorm (P.specAt hn (m := m) (fun _ w => P.period*(1/w^2)) r) 2
      (P.angleMeasure.prod P.angleMeasure) ≤ x r + B := by
    have h := eLpNorm_add_le (μ := P.angleMeasure.prod P.angleMeasure) (p := 2)
      (f := P.specAt hn (m := m) (fun _ w => P.period*(1/w^2)) r - W) (g := W) (by norm_num)
    rwa [sub_add_cancel] at h
  refine ⟨fun r => Spectral.spec_meas _ _,fun r => Spectral.spec_mem _ _,hF2,?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  have he' : e ≠ ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  let q := e/2/(1+B)
  have hq : 0 < q := ENNReal.div_pos (ENNReal.div_pos he.ne' (by norm_num)).ne'
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hB⟩)
  have hq' : q ≠ ∞ := ENNReal.div_ne_top (ENNReal.div_ne_top he' (by norm_num)) (by simp)
  have hy := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L/P.period)) hx (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hy
  have hδ : 0 < P.period * q.toReal := mul_pos hT0 (ENNReal.toReal_pos hq.ne' hq')
  filter_upwards [h3 _ hδ,ENNReal.tendsto_nhds_zero.mp hx 1 one_pos,
    ENNReal.tendsto_nhds_zero.mp hy (e/2) (ENNReal.div_pos he.ne' (by norm_num))] with r r1 r2 r3
  have b3 : eLpNorm (P.specAt hn (m := m) gr r - P.specAt hn (m := m) (fun _ => g) r) 2
      (P.angleMeasure.prod P.angleMeasure) ≤ q*(1+B) := by
    have hs : P.specAt hn (m := m) gr r - P.specAt hn (m := m) (fun _ => g) r =
        Spectral.spec (P.ringSystem (hn r) (m r)) ((fun α => gr r (frequency P.radius_pos (hn r) α)) -
          fun α => g (frequency P.radius_pos (hn r) α)) := Spectral.spec_sub _ _ _
    rw [hs]
    refine (Spectral.scalar_norm (P.ringSystem (hn r) (m r)) (L := q.toReal) ENNReal.toReal_nonneg
      (g' := fun α => P.period*(1/(frequency P.radius_pos (hn r) α)^2)) (fun α => ?_)).trans ?_
    · have hw := P.freq_ge (hn r) (m r) α
      have h5 := r1 _ hw
      have hp : 0 < (frequency P.radius_pos (hn r) α)^2 := by positivity
      rw [Pi.sub_apply,abs_of_nonneg (show 0 ≤ P.period*(1/(frequency P.radius_pos (hn r) α)^2) by positivity)]
      rw [show q.toReal*(P.period*(1/(frequency P.radius_pos (hn r) α)^2)) =
        P.period*q.toReal/(frequency P.radius_pos (hn r) α)^2 by ring,le_div_iff₀ hp]
      linarith
    · rw [ENNReal.ofReal_toReal hq']
      exact mul_le_mul' le_rfl ((b2 r).trans (add_le_add r2 le_rfl))
  have hsplit : P.specAt hn (m := m) gr r - F =
      (P.specAt hn (m := m) gr r - P.specAt hn (m := m) (fun _ => g) r) +
        (P.specAt hn (m := m) (fun _ => g) r - F) := by abel
  rw [hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  refine (add_le_add b3 ((b1 r).trans r3)).trans ?_
  have h6 : q*(1+B) ≤ e/2 := (ENNReal.div_mul_cancel (by simp)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hB⟩)).le
  exact ((add_le_add h6 le_rfl).trans_eq (ENNReal.add_halves e)).trans (min_le_left _ _)

end Physical
end Ordered.Charts
end
