-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionDrift

/-! Only bounded-energy Girsanov is invoked. We prove the global
probability and innovation law by exhausting the coordinate balls. -/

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

variable {free : Measure Ω} {X : Paths E Ω q} {M : Modes E I}

def Paths.incr (X : Paths E Ω q) (x : Ω) (t : ℝ) := X.X (max q t) x - X.X q x

lemma Paths.incr_meas (X : Paths E Ω q) : Measurable X.incr :=
  Measurable.of_eval fun _ => (X.meas _).sub (X.meas _)

/-- The source law of the starting point and the independent future noise. -/
def source (free : Measure Ω) (X : Paths E Ω q) (ψ : E → ℝ) :=
  ((tilt free (ψ ∘ X.X q)).map (X.X q)).prod (free.map X.incr)

structure Start (free : Measure Ω) (X : Paths E Ω q) (ψ : E → ℝ) : Prop where
  meas : Measurable ψ
  nonneg : ∀ z, 0 ≤ ψ z
  int : Integrable (ψ ∘ X.X q) free
  one : (∫ x, ψ (X.X q x) ∂free) = 1

variable {ψ : E → ℝ}

lemma Start.probability [IsProbabilityMeasure free] (h : Start free X ψ) :
    IsProbabilityMeasure (source free X ψ) := by
  let := tilt_probability h.int (fun _ => h.nonneg _) h.one
  let := (Measure.isProbabilityMeasure_map_iff (X.meas q).aemeasurable
    (μ := tilt free (ψ ∘ X.X q))).mpr inferInstance
  let := (Measure.isProbabilityMeasure_map_iff X.incr_meas.aemeasurable (μ := free)).mpr inferInstance
  unfold source
  infer_instance

lemma source_small [IsProbabilityMeasure free] (h : Start free X ψ)
    (hend : ∀ᵐ x ∂free, ∃ y, Tendsto (fun t => X.X t x) atTop (𝓝 y)) :
    ∀ᵐ z ∂source free X ψ, ∃ k, z ∈ Control.small q k := by
  let := tilt_probability h.int (fun _ => h.nonneg _) h.one
  let := (Measure.isProbabilityMeasure_map_iff X.incr_meas.aemeasurable (μ := free)).mpr inferInstance
  have hm : MeasurableSet {z : E × (ℝ → E) | ∃ k, z ∈ Control.small q k} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion (Control.small_meas q)
  refine (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ fun z => ?_)
  refine (ae_map_iff X.incr_meas.aemeasurable
    (hm.preimage (measurable_const.prodMk measurable_id))).mpr ?_
  filter_upwards [hend] with x hx
  obtain ⟨y,hy⟩ := hx
  obtain ⟨B,hB⟩ := bounded_of_limit (X.cont x) hy
  obtain ⟨k,hk⟩ := exists_nat_ge (max ‖z‖ (B + ‖X.X q x‖))
  refine ⟨k,(le_max_left ..).trans hk, fun j => ?_⟩
  exact (norm_sub_le ..).trans ((add_le_add_left (hB _ (le_max_left _ _)) _).trans
    ((le_max_right ..).trans hk))

/-- Doleans density for the negative Brownian shift. -/
def exponential (X : Paths E Ω q) (last : (Ω → ℝ → Noise I) → Ω → ℝ)
    (ψ : E → ℝ) (u : Control E I q) (x : Ω) :=
  ψ (X.X q x) * Real.exp (-last (u.value X) x - u.energy X x / 2)

/-- General stochastic input for a free Gaussian martingale with diffusion
M.push. The stochastic integral is with respect to its standard driver.
The locality clause is the zero-bracket localization of the difference.
The change clause is ordinary Girsanov for deterministic bracket bounds,
including an arbitrary normalized initial tilt. -/
structure Girsanov (M : Modes E I) (X : Paths E Ω q) (free : Measure Ω) where
  last : (Ω → ℝ → Noise I) → Ω → ℝ
  meas : ∀ u : Control E I q, Measurable (last (u.value X))
  locality : ∀ a b : Ω → ℝ → Noise I, (∃ u : Control E I q, a = u.value X) →
    (∃ u : Control E I q, b = u.value X) →
    ∀ᵐ x ∂free, (∀ t ≥ q, a x t = b x t) → last a x = last b x
  change : ∀ ψ, Start free X ψ → ∀ u : Control E I q,
    (∃ B, ∀ x, IntegrableOn (fun t => ‖u.value X x t‖ ^ 2) (Ioi q) ∧ u.energy X x ≤ B) →
    (tilt free (exponential X last ψ u)).map (u.driver M X) = source free X ψ

namespace Girsanov

variable (g : Girsanov M X free) (u : Control E I q)

def trial (ψ : E → ℝ) := tilt free (exponential X g.last ψ u)

omit [FiniteDimensional ℝ E] in
lemma weight_meas (h : Start free X ψ) : Measurable (exponential X g.last ψ u) :=
  (h.meas.comp (X.meas q)).mul
    (((g.meas u).neg.sub ((u.energy_meas X).div_const 2)).exp)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma local_equal (ψ : E → ℝ) (n : ℕ) (A : Set Ω) (hA : MeasurableSet A) (ha : A ⊆ X.ball n) :
    g.trial u ψ A = g.trial (u.cut n) ψ A := by
  apply tilt_local hA
  filter_upwards [g.locality (u.value X) ((u.cut n).value X) ⟨u,rfl⟩ ⟨_,rfl⟩] with x hx
  intro h
  have he := u.cut_eq X (ha h)
  have hl := hx fun t _ => congrFun he.symm t
  simp only [exponential, Control.energy, he, hl]

/-- A fixed graph suffices. The bound may depend on n. -/
def LocalEnergy (u : Control E I q) :=
  ∀ n : ℕ, ∃ B : ℝ, ∀ t ≥ q, ∀ x : E, ‖x‖ < n → ‖u.a t x‖ ^ 2 ≤ B * (t⁻¹) ^ 2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma energy_bound (hq : 0 < q) (he : LocalEnergy u) (n : ℕ) :
    ∃ B, ∀ x, IntegrableOn (fun t => ‖(u.cut n).value X x t‖ ^ 2) (Ioi q) ∧
      (u.cut n).energy X x ≤ B := by
  obtain ⟨C,hC⟩ := he n
  refine ⟨∫ t in Ioi q, |C| * (t⁻¹)^2, fun x => ?_⟩
  have hi := (decay_int hq).const_mul |C|
  have hb : ∀ᵐ t ∂volume.restrict (Ioi q), ‖(u.cut n).value X x t‖ ^ 2 ≤ |C| * (t⁻¹)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases hl : (u.cut n).live X x t
    · have hlt := (u.cut n).below X ht.le hl
      rw [(u.cut n).value_eq X ht.le hl]
      exact (hC t ht.le _ (sub_neg.mp (max_lt_iff.mp hlt).2)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    · simp only [Control.value, ite_eq_right hl, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
  have hm : Measurable ((u.cut n).value X x) :=
    ((u.cut n).value_meas X).comp (measurable_const.prodMk measurable_id)
  have hj := hi.mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (hb.mono fun t ht => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ht)
  exact ⟨hj, integral_mono_ae hj hi hb⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {J : ℝ → E →L[ℝ] H} {d : ℝ}

theorem law [IsProbabilityMeasure free] (h : Start free X ψ)
    (hend : ∀ᵐ x ∂free, ∃ y, Tendsto (fun t => X.X t x) atTop (𝓝 y))
    (hb : u.Bound M J d) (he : LocalEnergy u) :
    IsProbabilityMeasure (g.trial u ψ) ∧
    (g.trial u ψ).map (u.driver M X) = source free X ψ := by
  let := h.probability
  have ht : ∀ᵐ x ∂g.trial u ψ, ∃ n, x ∈ X.ball n := by
    apply (tilt_ac free _).ae_le
    filter_upwards [hend] with x hx
    exact X.exhaust hx.choose_spec
  exact localized_law (νn := fun n => g.trial (u.cut n) ψ)
    (Zn := fun n => (u.cut n).driver M X)
    X.ball_mono X.ball_meas ht (Control.small_mono q) (Control.small_meas q)
    (source_small h hend) (u.driver_meas M X) (fun n => (u.cut n).driver_meas M X)
    (fun n => g.change ψ h _ (energy_bound u (zero_lt_one.trans_le hb.start) he n))
    (g.local_equal u ψ) (fun _ _ hx => (u.driver_eq M X hx).symm) (hb.stay X)

end Girsanov
end Ordered.ScaleEvolution
end
