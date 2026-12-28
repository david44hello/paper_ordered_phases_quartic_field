-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.StripFlux
public import Ordered.Proofs.FinitePartsScalar
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.RingTheory.PiTensorProduct

/-! The quadratic consequence of the source prediction inequality in
Section 7. We need no selection or convergence of minimizing predictors.
The exponential moment on the periodic graph has a quadratic lower
bound uniform in the prediction. Taylor expansion is needed only at one
coordinate of the fixed, deleted graph. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace Ordered.Thermal.Prediction

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ}

theorem exponential (x : ℝ) : 1+x^2/2 ≤ (Real.exp x + Real.exp (-x))/2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (FiniteParts.abs_le_abs_sinh (x/2)) 2
  rw [sq_abs,sq_abs] at hs
  rw [← Real.cosh_eq]
  linarith [FiniteParts.two_sinh_half_sq x]

theorem lower (hX : MemLp X 2 μ)
    (hp : Integrable (fun ω => Real.exp (X ω)) μ)
    (hn : Integrable (fun ω => Real.exp (-X ω)) μ)
    (he : (∫ ω, Real.exp (X ω) ∂μ) = ∫ ω, Real.exp (-X ω) ∂μ) :
    1 + (∫ ω, X ω ^ 2 ∂μ)/2 ≤ ∫ ω, Real.exp (X ω) ∂μ := by
  have h₂ := hX.integrable_sq
  have h := integral_mono
    (show Integrable (fun ω => 1+X ω^2/2) μ from (integrable_const _).add (h₂.div_const 2))
    (show Integrable (fun ω => (Real.exp (X ω) + Real.exp (-X ω))/2) μ from
      (hp.add hn).div_const _)
    (fun ω => exponential (X ω))
  rw [integral_add (integrable_const _) (h₂.div_const 2),integral_div,
    integral_div,integral_add hp hn,← he] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith

theorem quadratic (hy : ∀ t : ℝ, Integrable (fun u => Real.exp (t*Y u)) ν)
    (hz : (∫ u, Y u ∂ν) = 0) :
    Tendsto (fun t => (mgf Y ν t - 1) / t^2) (𝓝[>] (0:ℝ))
      (𝓝 ((∫ u, Y u ^ 2 ∂ν)/2)) := by
  have he : interior (integrableExpSet Y ν) = univ := by
    rw [show integrableExpSet Y ν = univ from eq_univ_of_forall hy,interior_univ]
  have h0 : (0:ℝ) ∈ interior (integrableExpSet Y ν) := he.symm ▸ mem_univ _
  have hd : ContDiff ℝ 2 (mgf Y ν) := contDiff_iff_contDiffAt.mpr fun t =>
    (analyticAt_mgf (X := Y) (μ := ν) (t := t) (by rw [he]; exact mem_univ _)).contDiffAt
  have hg (t : ℝ) : taylorWithinEval (mgf Y ν) 2 univ 0 t =
      1 + t^2 * (∫ u, Y u ^ 2 ∂ν)/2 := by
    have h1 : iteratedDeriv 1 (mgf Y ν) 0 = 0 := by
      simpa only [iteratedDeriv_one] using (deriv_mgf_zero h0).trans hz
    have h2 : iteratedDeriv 2 (mgf Y ν) 0 = (∫ u, Y u ^ 2 ∂ν) := iteratedDeriv_mgf_zero h0 2
    have h3 : mgf Y ν 0 = 1 := by simp [mgf]
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ,iteratedDerivWithin_univ,h1,h2,h3,smul_eq_mul,Nat.factorial]
    ring
  have ht := Real.taylor_tendsto (x₀ := (0:ℝ)) (n := 2)
    convex_univ (mem_univ _) hd.contDiffOn
  simp only [nhdsWithin_univ,hg,sub_zero] at ht
  have hh := (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).add_const
    ((∫ u, Y u ^ 2 ∂ν)/2)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he' : t ≠ 0 := ne_of_gt ht
  field_simp
  ring

/-- Zhao (A.4) for a single nonnegative site source can be used in
exponentiated form. All dependence on the source and the chosen boundary
test is confined to the residual family. -/
theorem deleted {A B : ℝ} (hy : ∀ t : ℝ, Integrable (fun u => Real.exp (t*Y u)) ν)
    (hz : (∫ u, Y u ∂ν) = 0)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ F : Ω → ℝ, MemLp F 2 μ ∧
      Integrable (fun ω => Real.exp (F ω)) μ ∧ Integrable (fun ω => Real.exp (-F ω)) μ ∧
      (∫ ω, Real.exp (F ω) ∂μ) = (∫ ω, Real.exp (-F ω) ∂μ) ∧
      (∫ ω, Real.exp (F ω) ∂μ) ≤ mgf Y ν t ∧ t^2 * (A-B) ≤ (∫ ω, F ω ^ 2 ∂μ)) :
    A - (∫ u, Y u ^ 2 ∂ν) ≤ B := by
  suffices (A-B)/2 ≤ (∫ u, Y u ^ 2 ∂ν)/2 by linarith
  apply ge_of_tendsto (quadratic hy hz)
  filter_upwards [h,self_mem_nhdsWithin] with t hh ht
  obtain ⟨F,hF,hp,hn,he,hb,hq⟩ := hh
  have h₁ := (lower hF hp hn he).trans hb
  rw [le_div_iff₀ (sq_pos_of_pos (show 0<t from ht))]
  linarith

theorem completed_square {a b B t : ℝ} (hB : 0 ≤ B)
    (hb : 0 ≤ b) (h : a^2 ≤ B*b) :
    0 ≤ t^2*B - 2*t*a + b := by
  by_cases hf : 0 < b
  · apply nonneg_of_mul_nonneg_right _ hf
    nlinarith only [sq_nonneg (t*a-b),mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h)]
  · have h0 : b = 0 := by linarith
    have hz : a = 0 := by rw [h0,mul_zero] at h; nlinarith
    rw [hz,h0]
    linarith [mul_nonneg (sq_nonneg t) hB]

theorem residual {F : Ω → ℝ} {B : ℝ} (hX : MemLp X 2 μ) (hF : MemLp F 2 μ)
    (hB : 0 ≤ B) (t : ℝ)
    (h : (∫ ω, X ω * F ω ∂μ)^2 ≤ B * ∫ ω, F ω ^ 2 ∂μ) :
    t^2 * ((∫ ω, X ω ^ 2 ∂μ) - B) ≤ ∫ ω, (t*X ω - F ω)^2 ∂μ := by
  have hxf : Integrable (fun ω => X ω * F ω) μ := hX.integrable_mul hF
  have hx : Integrable (fun ω => X ω ^ 2) μ := hX.integrable_sq
  have hf : Integrable (fun ω => F ω ^ 2) μ := hF.integrable_sq
  have he (ω) : (t*X ω - F ω)^2 = t^2 * X ω^2 - (2*t)*(X ω*F ω) + F ω^2 := by ring
  simp_rw [he]
  have hi : Integrable (fun ω => t^2 * X ω^2 - (2*t)*(X ω*F ω)) μ :=
    (hx.const_mul _).sub (hxf.const_mul _)
  rw [integral_add hi hf,
    integral_sub (hx.const_mul _) (hxf.const_mul _),integral_const_mul,integral_const_mul]
  have hb : 0 ≤ ∫ ω, F ω^2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  linarith [completed_square (t := t) hB hb h]

theorem two_faces {U V : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hx : MemLp X 2 μ) (hu : MemLp U 2 μ) (hv : MemLp V 2 μ)
    (h₁ : (∫ ω, X ω * U ω ∂μ)^2 ≤ C * ∫ ω, U ω ^ 2 ∂μ)
    (h₂ : (∫ ω, X ω * V ω ∂μ)^2 ≤ C * ∫ ω, V ω ^ 2 ∂μ)
    (hp : 0 ≤ ∫ ω, U ω * V ω ∂μ) :
    (∫ ω, X ω * (U ω + V ω) ∂μ)^2 ≤ (2*C) * ∫ ω, (U ω + V ω)^2 ∂μ := by
  have hxu : Integrable (fun ω => X ω * U ω) μ := hx.integrable_mul hu
  have hxv : Integrable (fun ω => X ω * V ω) μ := hx.integrable_mul hv
  have hxu₂ : Integrable (fun ω => U ω ^ 2) μ := hu.integrable_sq
  have hxv₂ : Integrable (fun ω => V ω ^ 2) μ := hv.integrable_sq
  have hcross : Integrable (fun ω => 2*(U ω*V ω)) μ :=
    (hu.integrable_mul hv).const_mul _
  have hi : Integrable (fun ω => U ω^2 + V ω^2) μ := hxu₂.add hxv₂
  have he (ω : Ω) : (U ω + V ω)^2 = U ω ^ 2 + V ω ^ 2 + 2*(U ω*V ω) := by ring
  simp_rw [he,mul_add]
  rw [integral_add hxu hxv,integral_add hi hcross,integral_add hxu₂ hxv₂, integral_const_mul]
  nlinarith only [h₁,h₂,mul_nonneg hc hp,
    sq_nonneg ((∫ ω, X ω * U ω ∂μ) - (∫ ω, X ω * V ω ∂μ))]

variable {I : Type} [Fintype I]

def linear (v : I → Ω → ℝ) (b : I → ℝ) (ω : Ω) := ∑ i, b i * v i ω

def error (X : Ω → ℝ) (v w : I → Ω → ℝ) (t : ℝ) (b c : I → ℝ) (ω : Ω) :=
  t*X ω - (linear v b ω + linear w c ω)

/-- All the source tests are supported on the two boundary slices.
The law ν is the law with the two faces pinned to zero. -/
def Source (μ : Measure Ω) (ν : Measure Ω') (X : Ω → ℝ) (v w : I → Ω → ℝ)
    (Y : Ω' → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ b c : I → ℝ, (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧
    (∫ ω, Real.exp (error X v w t b c ω) ∂μ) ≤ mgf Y ν t

theorem estimate {v w : I → Ω → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hx : MemLp X 2 μ)
    (hv : ∀ b, MemLp (linear v b) 2 μ) (hw : ∀ b, MemLp (linear w b) 2 μ)
    (hy : ∀ t : ℝ, Integrable (fun u => Real.exp (t*Y u)) ν)
    (hz : (∫ u, Y u ∂ν) = 0)
    (hmg : ∀ (t : ℝ) (b c : I → ℝ), let F := error X v w t b c
      Integrable (fun ω => Real.exp (F ω)) μ ∧ Integrable (fun ω => Real.exp (-F ω)) μ ∧
      (∫ ω, Real.exp (F ω) ∂μ) = ∫ ω, Real.exp (-F ω) ∂μ)
    (hZ : Source μ ν X v w Y)
    (h₁ : ∀ b, (∀ i, 0 ≤ b i) →
      (∫ ω, X ω * linear v b ω ∂μ)^2 ≤ C * ∫ ω, linear v b ω ^ 2 ∂μ)
    (h₂ : ∀ b, (∀ i, 0 ≤ b i) →
      (∫ ω, X ω * linear w b ω ∂μ)^2 ≤ C * ∫ ω, linear w b ω ^ 2 ∂μ)
    (hp : ∀ b c, (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ c i) →
      0 ≤ ∫ ω, linear v b ω * linear w c ω ∂μ) :
    (∫ ω, X ω ^ 2 ∂μ) - (∫ u, Y u ^ 2 ∂ν) ≤ 2*C := by
  apply deleted (μ := μ) hy hz
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨b,c,hb,hc',h⟩ := hZ t ht
  obtain ⟨hi,hj,he⟩ := hmg t b c
  have hu : MemLp (fun ω => linear v b ω + linear w c ω) 2 μ := (hv b).add (hw c)
  have hsq := two_faces hc hx (hv b) (hw c) (h₁ b hb) (h₂ c hc') (hp b c hb hc')
  exact ⟨error X v w t b c,(hx.const_mul t).sub hu,hi,hj,he,h,
    residual hx hu (by positivity) t hsq⟩

end Ordered.Thermal.Prediction
end
