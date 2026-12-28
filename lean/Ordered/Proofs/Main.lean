-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Ordering
public import Ordered.Proofs.Approximation
public import Ordered.Proofs.Predictions
public import Ordered.Proofs.Smoothing

/-! The finite-ball and infinite-volume deductions. All unfinished
analytic arguments are explicit hypotheses, distinct from cited results. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped ENNReal

namespace Ordered

variable {p : Parameters} {K : Specification} {lo hi P Q : State}
  {U W : Set Space} {A B₀ C R : ℝ}

theorem shrink_bound (hw : W ⊆ U) {a : ℝ≥0∞}
    (h : marginal P U ≤ a • marginal Q U) :
    marginal P W ≤ a • marginal Q W := by
  refine Measure.le_iff.mpr fun E hE => ?_
  have hs : MeasurableSet[regionSigma U] (observe W ⁻¹' E) :=
    regionSigma_mono hw _ ⟨E,hE,rfl⟩
  obtain ⟨Y,hm,hy⟩ := hs
  have hb := h Y
  simp only [marginal,smul_apply,smul_eq_mul,Measure.map_apply (measurable_observe U) hm,hy] at hb
  simp only [marginal,smul_apply,smul_eq_mul,Measure.map_apply (measurable_observe W) hE,hb]

theorem combine_bound {T : State}
    (h : marginal P U ≤ ENNReal.ofReal (Real.exp A) • marginal T U)
    (k : marginal T U ≤ ENNReal.ofReal (Real.exp B₀) • marginal Q U) :
    marginal P U ≤ ENNReal.ofReal (Real.exp (A+B₀)) • marginal Q U := by
  rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_smul]
  intro E
  exact (h E).trans (mul_le_mul_right (k E) _)

/-- Comparison across the collar on the reference torus, after removing
the cut and passing to the continuum. -/
def FiniteComparison (p : Parameters) (K : Specification) (a : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ (s : ℕ) (T : State), Reference p s T ∧
    64*R ≤ (side s : ℝ) ∧ (side s : ℝ) ≤ 128*R ∧
    ∀ (H : ℝ) (P : State), Interior p K H P → 8*R ≤ H →
      marginal P (B (5*R)) ≤ ENNReal.ofReal (Real.exp (a * R^2)) • marginal T (B (5*R))

/-- One direction of the surface estimate in Section 3 suffices at this step.
The cube of radius L/4 uses the coordinate maximum norm. -/
def SurfaceLower (p : Parameters) (hi : State) (a : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ s : ℕ, (side s : ℝ) = L → ∀ T : State, Reference p s T →
    let W := Metric.ball (0:Space) (L/4)
    marginal T W ≤ ENNReal.ofReal (Real.exp (a*L^2)) • marginal hi W

/-- On each placed annulus the bulk comparison and tilted approximations
must involve exactly the same reference Q. -/
def PhysicalChains (hi : State) (b d : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ v : E, ∀ a : Motion.Axes v, ∀ c : E, ‖c‖ ≤ R →
    ∃ Q : State, Dominated hi Q c R b ∧ Chain.Approximations Q c a.rotation R d

theorem ball_comparison {a b : ℝ} (hb : 0 ≤ b) (hf : FiniteComparison p K a)
    (hs : SurfaceLower p hi b) :
    ∀ᶠ R : ℝ in atTop, ∀ H P, Interior p K H P → 8*R ≤ H →
      marginal P (B (5*R)) ≤ ENNReal.ofReal (Real.exp ((a+128^2*b)*R^2)) • marginal hi (B (5*R)) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hs
  filter_upwards [hf,eventually_ge_atTop L,eventually_ge_atTop 1] with R href hR hr
  obtain ⟨s,T,hT,hs₁,hs₂,h⟩ := href
  intro H P hp hH
  have ht := hL (side s : ℝ) (by linarith) s rfl T hT
  have sub : B (5*R) ⊆ Metric.ball (0:Space) ((side s : ℝ)/4) :=
    (Comparison.B_subset_cube _).trans (Metric.ball_subset_ball (by linarith))
  have hside : b * (side s : ℝ)^2 ≤ 128^2*b*R^2 := by
    have hi' := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (side s)) hs₂ 2) hb
    linarith
  rw [add_mul]
  apply combine_bound (h H P hp hH)
  refine (shrink_bound sub ht).trans ?_
  intro U
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hside)) _

theorem annular_of_chains {a b d : ℝ} (hd : 0 ≤ d)
    (hc : ∀ᶠ R : ℝ in atTop, ∀ H P, Interior p K H P → 8*R ≤ H →
      marginal P (B (5*R)) ≤ ENNReal.ofReal (Real.exp (a*R^2)) • marginal hi (B (5*R)))
    (hp : PhysicalChains hi b d) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ AnnularEstimate p K r₀ (a+b) (Chain.factor d) := by
  obtain ⟨r₀,h⟩ := eventually_atTop.mp (hc.and hp)
  refine ⟨max 1 r₀,le_max_left _ _,?_⟩
  intro R _ hr v axis c hw
  have hr' : 1 ≤ R := by linarith [le_max_left (1:ℝ) r₀]
  obtain ⟨hball,hchain⟩ := h R (by linarith [le_max_right (1:ℝ) r₀])
  obtain ⟨Q,hQ,hap⟩ := hchain v axis c hw
  refine ⟨Q,Chain.sineLaw hr' hd hap,?_⟩
  intro H P hI hH
  unfold Dominated
  rw [add_mul]
  exact combine_bound (shrink_bound (annulus_subset hw (by linarith)) (hball H P hI hH)) hQ

/-- Theorem 25.1, given Gibbs covariance, the collar comparison, the
one-sided cube comparison and the paired bulk chain approximation. -/
theorem finite_ball {a b c d : ℝ} (pub : Goel p K lo hi)
    (cov : Covariant p K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : FiniteComparison p K a) (hs : SurfaceLower p hi b) (hp : PhysicalChains hi c d) :
    Quantitative p K := by
  obtain ⟨r₀,hr,h⟩ := annular_of_chains hd (ball_comparison hb hf hs) hp
  exact quantitative_of_annular (by positivity) (Chain.factor_pos hd) hr h
    (readings_of_covariance pub cov hr) (Smoothing.smoothing p K r₀)

/-- Theorem 1.1 with its remaining arguments exposed on the same model. -/
theorem ordered_states {a b c d : ℝ} (pub : Goel p K lo hi) (hsub : p.mass < criticalMass p)
    (cov : Covariant p K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : FiniteComparison p K a) (hs : SurfaceLower p hi b) (hp : PhysicalChains hi c d)
    {w : Blocks} (hm : PeriodicBound p K w) (hl : MeanLimit p K w) :
    Classification p K lo hi :=
  classification_of_limits pub hsub cov hm hl (finite_ball pub cov ha hb hc hd hf hs hp)

end Ordered
end
