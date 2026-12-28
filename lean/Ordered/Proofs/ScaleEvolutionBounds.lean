-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionNoise

/-! Convert the three spatial gradient bounds into both estimates needed
for stopping. The norm N can be the graph L^(128/7) norm in mode
coordinates. The embedding and smoothing are for arbitrary vectors. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

def Modes.resolve (M : Modes E I) (t : ℝ) (z : Noise I) : Noise I :=
  WithLp.toLp 2 (fun i => M.r t i * z i)

lemma log_power {t : ℝ} (ht : 1 ≤ t) {a : ℝ} (ha : a ≤ rExp) :
    t ^ (a+1) * Real.log (2*t) ≤ 8 * t ^ (pExp+1) := by
  have ht' := zero_lt_one.trans_le ht
  have h := Real.log_le_rpow_div (x := 2*t) (ε := 1/4) (by positivity) (by norm_num)
  rw [Real.mul_rpow (by norm_num) ht'.le] at h
  have ht2 : (2:ℝ)^(1/4:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1:ℝ)/4 ≤ 1)
  have hle := Real.rpow_le_rpow_of_exponent_le ht
    (by unfold pExp; norm_num [rExp] at ha ⊢; linarith : a + 1 + 1/4 ≤ pExp + 1)
  rw [Real.rpow_add ht'] at hle
  calc
    _ ≤ t ^ (a+1) * (8 * t^(1/4:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [h,mul_le_mul_of_nonneg_right ht2 (by positivity : 0 ≤ t^(1/4:ℝ))]
    _ ≤ _ := by linarith only [hle]

open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {q : ℝ}

namespace Scheme
attribute [local instance] Scheme.freeProb Scheme.standardProb

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (S : Scheme E H I Ω q)

/-- Deterministic graph input only, with the powers recorded before
applying the resolvent. The coefficients c can absorb volume embeddings
and the factors 2^k from the stopped region. -/
structure Estimates (N : Noise I → ℝ) (b c h : ℝ) : Prop where
  bpos : 0 ≤ b
  cpos : 0 ≤ c
  hpos : 0 ≤ h
  add : ∀ z w, N (z+w) ≤ N z + N w
  embed : ∀ z, ‖z‖ ≤ b * N z
  smooth : ∀ t ≥ q, ∀ z,
    ‖S.J t (S.M.push t (S.M.resolve t z))‖ ≤ h * t ^ ((-2:ℝ) + 21/(2*128)) * N z
  spatial : ∀ t ≥ q, ∀ y, ‖S.J t y‖ < barrier t →
    let a := (y,S.M.amp t)
    N (S.M.grad S.P a) ≤ c * t ^ (pExp + 1) ∧
    N (S.M.grad S.R a) ≤ c * t ^ (rExp + 1) * Real.log (2*t) ∧
    N (S.M.grad S.Z a) ≤ c * t ^ (zExp + 1) * Real.log (2*t)

variable {S} {N : Noise I → ℝ} {b c h : ℝ}

namespace Estimates
variable (e : S.Estimates N b c h)
include e

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma bound : S.u.Bound S.M S.J (h * (17*c)) := by
  have hc := e.cpos
  have hh := e.hpos
  refine ⟨S.hq, by positivity, S.decreasing, S.lower, ?_⟩
  intro t ht y hy
  have ht' := S.hq.trans ht
  let a := (y,S.M.amp t)
  let z := S.M.grad S.V a
  obtain ⟨hp,hr,hz⟩ := e.spatial t ht y (sub_neg.mp hy)
  have he : z = S.M.grad S.P a + S.M.grad S.R a + S.M.grad S.Z a := by
    have hP : Test S.P := S.A.testP S.M S.std
    have hR : Test S.R := S.A.testR S.M S.std
    have hZ : Test S.Z := S.A.testS S.M S.std
    change S.M.grad (fun x => S.P x + S.R x + S.Z x) a = _
    ext i
    simp only [Modes.grad, (hP.add hR).D_add hZ, hP.D_add hR, PiLp.add_apply]
  refine drift_rate ht' hh (e.smooth t ht z) ?_
  rw [he, show (3:ℝ)/4 + 3/100 = pExp + 1 by unfold pExp; ring]
  refine (e.add _ _).trans ((add_le_add (e.add _ _) hz).trans ?_)
  refine (add_le_add_left (add_le_add hp hr) _).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (log_power ht' (le_refl rExp)) hc
  have h₂ := mul_le_mul_of_nonneg_left (log_power ht' (by norm_num [zExp,rExp] :
    zExp ≤ rExp)) hc
  linarith only [h₁,h₂]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma estimateG {t : ℝ} (ht : q ≤ t) {f : Params E I → ℝ} {y : E} {a w : ℝ}
    (hf : N (S.M.grad f (y,S.M.amp t)) ≤ c * t ^ (a+1) * w) :
    ‖S.M.G f t y‖ ≤ (b*c) * t ^ a * w := by
  have hp := S.pos.trans_le ht
  have hG : ‖S.M.G f t y‖ ≤ ‖S.M.grad f (y,S.M.amp t)‖ * t⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact S.M.G_le hp _
  refine hG.trans ((mul_le_mul_of_nonneg_right ((e.embed _).trans
    (mul_le_mul_of_nonneg_left hf e.bpos)) (by positivity : 0 ≤ t⁻¹)).trans_eq ?_)
  rw [Real.rpow_add hp,Real.rpow_one]
  field_simp

omit [BorelSpace E] in
theorem error (x : Ω) (hx : x ∈ noStop q S.data.size) (t : ℝ) (ht : q ≤ t) :
    |S.data.residual x t| ≤ errorRate (4 * (b*c)^2) t := by
  obtain ⟨hp,hr,hz⟩ := e.spatial t ht (S.X.X t x) (hx t ht)
  have hd := S.A.evolution S.M S.std (S.pos.trans_le ht).le (S.X.X t x)
  change |S.M.L (S.A.V S.M S.γ) t (S.X.X t x) -
      ‖S.M.G (S.A.V S.M S.γ) t (S.X.X t x)‖ ^ 2 / 2| ≤ _
  rw [hd.1,hd.2]
  have hp' := e.estimateG ht (f := S.P) (y := S.X.X t x) (a := pExp) (w := 1)
    (by simpa only [mul_one] using hp)
  rw [mul_one] at hp'
  exact generator_error_bound (S.hq.trans ht) (mul_nonneg e.bpos e.cpos)
    hp' (e.estimateG ht hr) (e.estimateG ht hz)

end Estimates

end Scheme
end Ordered.ScaleEvolution
end
