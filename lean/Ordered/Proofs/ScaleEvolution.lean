-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWick
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Formal logarithm and the triangular scale evolution

This calculation lives in
the real algebra of time-dependent test functions. A concrete instantiation
must supply closure, the diffusion product rule and Gaussian propagation.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace Ordered.Scale

/-- The ordinary product rules of a diffusion. For §12, L is the time
derivative plus half the covariance Laplacian, and energy f g pairs the
gradients after applying C_s to both. -/
structure Diffusion (A : Type*) [CommRing A] [Algebra ℝ A] where
  L : A →ₗ[ℝ] A
  energy : A →ₗ[ℝ] A →ₗ[ℝ] A
  product : ∀ f g, L (f * g) = f * L g + g * L f + energy f g
  leibniz : ∀ f g h, energy f (g * h) = g * energy f h + h * energy f g
  symm : ∀ f g, energy f g = energy g f

namespace Diffusion

variable {A : Type*} [CommRing A] [Algebra ℝ A] (D : Diffusion A)

/-- a,b,c are the first three coefficients of the averaged exponential,
before taking the negative logarithm. -/
def P (a : A) := -a
def R (a b : A) := -b + ((1 : ℝ) / 2) • (a * a)
def S (a b c : A) := -c + a * b - ((1 : ℝ) / 3) • (a * (a * a))

lemma evaluate (x : A →ₐ[ℝ] ℝ) (a b c : A) :
    x (P a) = -x a ∧ x (R a b) = logCoefficient₂ (x a) (x b) ∧
      x (S a b c) = logCoefficient₃ (x a) (x b) (x c) := by
  simp only [P, R, S, map_neg, map_add, map_sub, map_smul, map_mul, smul_eq_mul,
    logCoefficient₂, logCoefficient₃]
  exact ⟨trivial, by ring, by ring⟩

/-- Extract the three equations without assuming the evolution of any
negative-logarithm coefficient. -/
theorem triangular {a b c : A} (ha : D.L a = 0) (hb : D.L b = 0) (hc : D.L c = 0) :
    D.L (P a) = 0 ∧ D.L (R a b) = ((1 : ℝ) / 2) • D.energy (P a) (P a) ∧
    D.L (S a b c) = D.energy (P a) (R a b) := by
  simp only [P, R, S, map_neg, map_add, map_sub, map_smul, LinearMap.neg_apply,
    D.product, D.leibniz, ha, hb, hc, neg_zero, mul_zero, zero_add, neg_neg]
  refine ⟨trivial, trivial, ?_⟩
  algebra

/-- At terminal time no averaging is left. -/
theorem terminal (E : A →ₐ[ℝ] A) {a b c u w : A}
    (ha : E a = -u) (hb : E b = ((1 : ℝ) / 2) • (u * u) - w)
    (hc : E c = u * w - ((1 : ℝ) / 6) • (u * (u * u))) :
    E (P a) = u ∧ E (R a b) = w ∧ E (S a b c) = 0 := by
  simp only [P, R, S, map_neg, map_add, map_sub, map_smul, map_mul, ha, hb, hc, neg_neg]
  refine ⟨trivial, ?_, ?_⟩
  · rw [neg_mul_neg]
    abel
  · algebra

/-- Gaussian averaging from q to t evaluated at one initial point, with
its standard differentiation and endpoint laws. The derivative law must
hold for the test algebra. This hypothesis is independent of U and W. -/
structure Propagation (D : Diffusion A) (q : ℝ) where
  T : ℝ → A →ₗ[ℝ] ℝ
  start : A →ₐ[ℝ] ℝ
  terminalMap : A →ₐ[ℝ] A
  limitAverage : A →ₗ[ℝ] ℝ
  initial : ∀ p, T q p = start p
  derivative : ∀ p t, q ≤ t → HasDerivAt (fun s => T s p) (T t (D.L p)) t
  limit : ∀ p, Tendsto (fun t => T t p) atTop (𝓝 (limitAverage (terminalMap p)))

theorem third_integral {q : ℝ} (T : Propagation D q) {a b c u w : A}
    (ha : D.L a = 0) (hb : D.L b = 0) (hc : D.L c = 0)
    (hea : T.terminalMap a = -u) (heb : T.terminalMap b = ((1 : ℝ) / 2) • (u * u) - w)
    (hec : T.terminalMap c = u * w - ((1 : ℝ) / 6) • (u * (u * u)))
    (hi : IntegrableOn (fun t => T.T t (D.energy (P a) (R a b))) (Set.Ioi q)) :
    T.start (S a b c) = -(∫ t in Set.Ioi q, T.T t (D.energy (P a) (R a b))) := by
  have hterm := (terminal T.terminalMap hea heb hec).2.2
  have hlim := T.limit (S a b c)
  rw [hterm, map_zero] at hlim
  have hd := T.derivative (S a b c)
  rw [(D.triangular ha hb hc).2.2] at hd
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hlim
  rw [h, T.initial, zero_sub, neg_neg]

/-- At x = 0 identify the entire vacuum constant with the sum of the
three propagated coefficients, using the explicit Gaussian calculation. -/
theorem zero_field {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {g : Graph ι}
    (h : WickRule μ g.K Y) (x : A →ₐ[ℝ] ℝ) {a b c : A}
    (ha : x a = ∫ ω, -g.U Y ω ∂μ)
    (hb : x b = ∫ ω, expCoefficient₂ (g.U Y ω) (g.W Y ω) ∂μ)
    (hc : x c = ∫ ω, expCoefficient₃ (g.U Y ω) (g.W Y ω) ∂μ) :
    x (P a + R a b + S a b c) = g.V₀ := by
  obtain ⟨hp, hr, hs⟩ := evaluate x a b c
  have he := Graph.formal_coefficients h
  rw [map_add, map_add, hp, hr, hs, ha, hb, hc, he.1, he.2.1, he.2.2, Graph.V₀]

end Diffusion
end Ordered.Scale
