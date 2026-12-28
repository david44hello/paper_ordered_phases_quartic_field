-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Ordered.Proofs.TruePairStochastic
public import Ordered.Proofs.TruePairMartingale

/-! Normal noise at the endpoint of the block. Only one-dimensional
projections of the terminal law enter the estimate. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open ProbabilityTheory
namespace Block

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {g : Model I} {p : Heat g}
  {μ : Measure Ω} {X : Ω → I → ℝ} {K : Kernel I} {a P D V : ℝ}

def variance (a : ℝ) (w f : I → ℝ) := 2*a*square w f
def normalMoment := ∫ x, x^128 ∂gaussianReal 0 1
lemma normal_nonneg : 0 ≤ normalMoment := integral_nonneg fun x => by positivity

/-- The law of each projected Brownian variable at time 2a, including
the zero-variance case. -/
structure Normal (g : Model I) (μ : Measure Ω) (a : ℝ) (X : Ω → I → ℝ) : Prop where
  meas : Measurable X
  proj : ∀ f : I → ℝ, μ.map (smear g.w f ∘ X) =
    (gaussianReal 0 1).map (fun z => Real.sqrt (variance a g.w f) * z)

lemma var_pos (g : Model I) (ha : 0 ≤ a) (f : I → ℝ) : 0 ≤ variance a g.w f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (g.volume i).le (sq_nonneg _))

lemma Normal.moment (h : Normal g μ a X) (ha : 0 ≤ a) (f : I → ℝ) :
    (∫ ω, smear g.w f (X ω)^128 ∂μ) = normalMoment * variance a g.w f ^ 64 := by
  have hu : Measurable (fun x : ℝ => x^128) := by fun_prop
  have he := integral_map (μ := μ) ((measurable_smear g.w f).comp h.meas).aemeasurable
    (hu.aestronglyMeasurable)
  rw [h.proj, integral_map (by fun_prop) hu.aestronglyMeasurable] at he
  refine he.symm.trans ?_
  have hv : Real.sqrt (variance a g.w f)^128 = variance a g.w f ^ 64 := by
    rw [show 128 = 2*64 by rfl,pow_mul,Real.sq_sqrt (var_pos g ha f)]
  simp_rw [mul_pow,hv,integral_const_mul]
  exact mul_comm _ _

/-- Free weighted trace bounds on the two frozen operators. -/
structure NoiseRows (p : Heat g) (a P D : ℝ) (K : Kernel I) : Prop where
  row : ∀ i, variance a g.w (K i) ≤ P * Real.sqrt a
  trace : ∀ u ∈ Ioc 0 a⁻¹,
    avg g.w (p.H u) (fun i j => variance a g.w (fun k => K i k - K j k)) ≤
      D * Real.sqrt a * (Real.sqrt a * Real.sqrt u)

def jVar (g : Model I) (K : Kernel I) (a : ℝ) (i j : I) :=
  variance a g.w (fun k => K i k - K j k)

def jNormal (g : Model I) (K : Kernel I) (a : ℝ) (i j : I) :=
  normalMoment * jVar g K a i j ^ 64

lemma NoiseRows.pair (h : NoiseRows p a P D K) (ha : 0 ≤ a) (i j : I) :
    jVar g K a i j ≤ 4 * (P * Real.sqrt a) := by
  have hc : square g.w (fun k => K i k - K j k) ≤
      2 * (square g.w (K i) + square g.w (K j)) := by
    simp only [square,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := g.volume k
    linear_combination g.w k * sq_nonneg (K i k + K j k)
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*a)).trans ?_
  have hi := h.row i
  have hj := h.row j
  unfold variance at hi hj
  linarith only [hi,hj]

def noiseConst (P D V : ℝ) :=
  V * (normalMoment * P^64) + 4 * (normalMoment * (4*P)^63 * D)

lemma NoiseRows.inc (h : NoiseRows p a P D K) (ha : 0 < a) (hp : 0 ≤ P)
    {u : ℝ} (hu : u ∈ Ioc 0 a⁻¹) :
    avg g.w (p.H u) (jNormal g K a) ≤
      (normalMoment * (4*P)^63 * D * a^32) * Real.sqrt a * Real.sqrt u := by
  have hn := normal_nonneg
  let c := normalMoment * (4 * (P * Real.sqrt a))^63
  have hc : 0 ≤ c := by unfold c; positivity
  have hpt (i j) : jNormal g K a i j ≤ c * jVar g K a i j := by
    rw [jNormal,show 64 = 63+1 by rfl,pow_succ,← mul_assoc]
    have hv : 0 ≤ jVar g K a i j := var_pos g ha.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hv (h.pair ha.le i j) 63) hn) hv
  have he : avg g.w (p.H u) (jNormal g K a) ≤ c * avg g.w (p.H u) (jVar g K a) := by
    simp only [avg,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_left (hpt i j) (mul_nonneg
      (mul_nonneg (g.volume i).le (g.volume j).le) (p.nonneg _ hu.1.le i j))).trans_eq (by ring)
  refine (he.trans (mul_le_mul_of_nonneg_left (h.trace u hu) hc)).trans ?_
  have hpow : Real.sqrt a ^ 63 * Real.sqrt a = a^32 := by
    rw [← pow_succ,show 63+1 = 2*32 by rfl,pow_mul,Real.sq_sqrt ha.le]
  have hc' : c * (D * Real.sqrt a) = normalMoment * (4*P)^63 * D * a^32 := by
    unfold c
    rw [← mul_assoc 4 P,mul_pow,← hpow]
    ring
  rw [mul_assoc (normalMoment * (4*P)^63 * D * a^32),← hc',← mul_assoc c]

theorem NoiseRows.terminal (h : NoiseRows p a P D K) (ha : 0 < a) (hp : 0 ≤ P)
    (hv : ∑ i, g.w i ≤ V) (hx : Normal g μ a X)
    (hi : ∀ f : (I → ℝ) →ₗ[ℝ] ℝ, Integrable (fun ω => f (X ω)^128) μ) :
    (∫ ω, p.cost a (act g K (X ω)) ∂μ) ≤ noiseConst P D V * a^32 := by
  have hj (k : Index I) : Integrable (fun ω =>
      p.weight a k * (coord k (act g K (X ω)))^128) μ :=
    (hi (read g K k)).const_mul _
  have he : (∫ ω, p.cost a (act g K (X ω)) ∂μ) =
      (∑ i, g.w i * (normalMoment * variance a g.w (K i)^64)) +
        avg g.w (p.W a) (jNormal g K a) := by
    unfold Heat.cost
    rw [integral_finsetSum _ (fun k _ => hj k), Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    · rw [integral_const_mul]
      exact congrArg (g.w i * ·) (hx.moment ha.le (K i))
    · have hdiff (x : I → ℝ) : coord (.inr (i,j)) (act g K x) =
          smear g.w (fun u => K i u - K j u) x := by
        simp only [coord_apply,act,smear,mul_sub,sub_mul,Finset.sum_sub_distrib]
      simp_rw [hdiff,integral_const_mul,hx.moment ha.le]
      rfl
  have hdiag (i : I) : jNormal g K a i i = 0 := by simp [jNormal,jVar,variance,square]
  have h₁ := p.integrate ha hdiag (fun u hu => h.inc ha hp hu)
  have hn := normal_nonneg
  have h₂ : (∑ i, g.w i * (normalMoment * variance a g.w (K i)^64)) ≤
      V * (normalMoment * P^64) * a^32 := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (var_pos g ha.le _) (h.row i) 64) hn) (g.volume i).le).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq ?_
    rw [mul_pow,show Real.sqrt a ^ 64 = a^32 by
      rw [show 64 = 2*32 by rfl,pow_mul,Real.sq_sqrt ha.le]]
    ring
  rw [he]
  exact (add_le_add h₂ h₁).trans_eq (by unfold noiseConst; ring)

end Block
end Ordered.TruePair
end
