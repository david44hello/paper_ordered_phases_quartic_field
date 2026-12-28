-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionControl

/-! A deterministic drift estimate for both the physical and auxiliary
stops. It implies convergence of the time integral and bounded-driver
containment uniformly in the auxiliary radius. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {q : ℝ}

namespace Control

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {u : Control E I q} {M : Modes E I} {X : Paths E Ω q}
  {J : ℝ → E →L[ℝ] H} {d : ℝ}

/-- Fixed-graph coercivity only. The constant need not persist under refinement. -/
structure Bound (u : Control E I q) (M : Modes E I) (J : ℝ → E →L[ℝ] H) (d : ℝ) : Prop where
  start : 1 ≤ q
  nonneg : 0 ≤ d
  decreasing : DecreasingNorm J
  lower : ∃ k : ℝ, 0 ≤ k ∧ ∀ t ≥ q, ∀ x, ‖x‖ ≤ k * ‖J t x‖
  force : ∀ t ≥ q, ∀ x, u.gate t x < 0 →
    ‖J t (M.push t (u.a t x))‖ ≤ d * t ^ driftExponent

namespace Bound

variable (h : Bound u M J d)
include h

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace H] in
lemma cut (n : ℕ) : Bound (u.cut n) M J d :=
  ⟨h.start, h.nonneg, h.decreasing, h.lower, fun t ht x hx => h.force t ht x (max_lt_iff.mp hx).1⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace H] in
lemma rate (X : Paths E Ω q) (x : Ω) (t : ℝ) (ht : q ≤ t) :
    ‖J t (u.drift M X x t)‖ ≤ d * t ^ driftExponent := by
  have hd := h.nonneg
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one (h.start.trans ht)
  rw [drift, max_eq_right ht, map_neg, norm_neg]
  by_cases ha : u.live X x t
  · rw [u.value_eq X ht ha]
    exact h.force t ht _ (u.below X ht ha)
  · simp only [value, ite_eq_right ha, Modes.push, PiLp.zero_apply, mul_zero, zero_smul,
      Finset.sum_const_zero, map_zero, norm_zero]
    positivity

omit [CompleteSpace H]
lemma integrable (X : Paths E Ω q) (x : Ω) : IntegrableOn (u.drift M X x) (Ioi q) := by
  obtain ⟨k,hk,hk'⟩ := h.lower
  have hd := h.nonneg
  have hq := zero_lt_one.trans_le h.start
  have hm : Measurable (u.drift M X x) :=
    (u.drift_meas M X).comp (measurable_const.prodMk measurable_id)
  refine ((integrableOn_Ioi_rpow_of_lt driftExponent_lt hq).const_mul (k * d)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (hk' _ ht.le _).trans
    ((mul_le_mul_of_nonneg_left (h.rate X x t ht.le) hk).trans_eq (mul_assoc ..).symm)

lemma converges (X : Paths E Ω q) (x : Ω) :
    Tendsto (fun s => ∫ t in Ioc q s, u.drift M X x t) atTop
      (𝓝 (∫ t in Ioi q, u.drift M X x t)) := by
  apply (intervalIntegral_tendsto_integral_Ioi q (h.integrable X x) tendsto_id).congr'
  filter_upwards [eventually_ge_atTop q] with t ht
  exact intervalIntegral.integral_of_le ht

lemma sde (X : Paths E Ω q) (x : Ω) (hc : cutoff q ‖J q (X.X q x)‖ ≠ 0) :
    TrialPath J q d (fun s => X.X s x) (u.innovation M X x) (u.drift M X x) := by
  refine ⟨hc, h.rate X x, fun s hs => ⟨(h.integrable X x).mono_set Ioc_subset_Ioi_self, ?_⟩⟩
  unfold innovation
  rw [max_eq_right hs]
  abel

lemma endpoint (X : Paths E Ω q) (x : Ω) {y : E}
    (hy : Tendsto (u.innovation M X x) atTop (𝓝 y)) :
    Tendsto (fun t => X.X t x) atTop
      (𝓝 (X.X q x + y + ∫ t in Ioi q, u.drift M X x t)) := by
  apply ((tendsto_const_nhds.add hy).add (h.converges X x)).congr'
  filter_upwards [eventually_ge_atTop q] with t ht
  simp only [innovation, max_eq_right ht]
  abel

end Bound

/-- Driver event in the product sigma algebra. -/
def small (q : ℝ) (k : ℕ) : Set (E × (ℝ → E)) :=
  {z | ‖z.1‖ ≤ k ∧ z.2 ∈ bounded q k}

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma small_mono (q : ℝ) : Monotone (small (E := E) q) := by
  intro k n h z hz
  exact ⟨hz.1.trans (Nat.cast_le.mpr h),fun i => (hz.2 i).trans (Nat.cast_le.mpr h)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma small_meas (q : ℝ) (k : ℕ) : MeasurableSet (small (E := E) q k) :=
  (measurableSet_le measurable_fst.norm measurable_const).inter
    ((bounded_meas q k).preimage measurable_snd)

lemma Bound.stay (h : Bound u M J d) (X : Paths E Ω q) (k : ℕ) :
    ∃ n, (u.cut n).driver M X ⁻¹' small q k ⊆ X.ball n := by
  obtain ⟨K,hK,hK'⟩ := h.lower
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ) + k + K * powerTail d driftExponent q)
  refine ⟨n,fun x hx t ht => ?_⟩
  have hall (s : ℝ) (hs : q ≤ s) (he : ‖(u.cut n).innovation M X x s‖ ≤ k) :
      ‖X.X s x‖ ≤ (k:ℝ) + k + K * powerTail d driftExponent q := by
    let b := (u.cut n).drift M X x
    have hi : IntegrableOn b (Ioc q s) :=
      ((h.cut n).integrable X x).mono_set Ioc_subset_Ioi_self
    have hsum : X.X s x = X.X q x + (u.cut n).innovation M X x s + ∫ t in Ioc q s, b t := by
      unfold innovation b
      rw [max_eq_right hs]
      abel
    rw [hsum]
    refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hx.1 he))
      ((hK' s hs _).trans (mul_le_mul_of_nonneg_left ?_ hK)))
    exact integrated_drift h.decreasing h.start h.nonneg hi ((h.cut n).rate X x)
  exact ((dense_bound (X.cont x).norm _).mpr (fun j =>
    hall _ (Subtype.property _) (hx.2 j)) t ht).trans_lt hn

end Control
end Ordered.ScaleEvolution
end
