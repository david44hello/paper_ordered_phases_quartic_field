-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionQuadratic

/-! Change variables in the finite-dimensional density. Only proportionality
is needed before normalization, so the basis determinant need not be evaluated. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open TruePair LatticeGibbs.Quartic
open scoped Classical ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

lemma proportional {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : ℝ≥0∞}
    (h : μ = r • ν) : μ = ν := by
  have he := congrArg (fun m : Measure Ω => m univ) h
  have hr : r = 1 := by simpa [smul_apply] using he.symm
  rwa [hr,one_smul] at h

lemma linear_tilt {f g w : (I → ℝ) → ℝ} {L : (I → ℝ) →ₗ[ℝ] (I → ℝ)}
    (hL : LinearMap.det L ≠ 0) (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hg : Measurable g) (hw : Measurable w) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ x, f x * w (L x) = c * g (L x))
    (h₁ : IsProbabilityMeasure (tilt ((tilt volume f).map L) w))
    (h₂ : IsProbabilityMeasure (tilt volume g)) :
    tilt ((tilt volume f).map L) w = tilt volume g := by
  have hl := L.continuous_of_finiteDimensional.measurable
  have h₃ : tilt (tilt volume f) (w ∘ L) = ENNReal.ofReal c • tilt volume (g ∘ L) := by
    unfold tilt
    rw [← withDensity_mul _ hf.ennreal_ofReal (hw.comp hl).ennreal_ofReal,
      ← withDensity_smul _ (hg.comp hl).ennreal_ofReal]
    congr 1
    funext x
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul, Function.comp_apply]
    rw [← ENNReal.ofReal_mul (hp x),he, ENNReal.ofReal_mul hc]
  apply proportional (r := ENNReal.ofReal c * ENNReal.ofReal |(LinearMap.det L)⁻¹|)
  rw [← map_tilt hl hw,h₃,Measure.map_smul,map_tilt hl hg,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL,mul_smul]
  · exact congrArg (ENNReal.ofReal c • ·) (withDensity_smul_measure _ _)
  · exact hl.aemeasurable

lemma Modes.synth_det {w : I → ℝ} {M : Modes (I → ℝ) I} (ho : M.Orthonormal w) :
    LinearMap.det M.synth.toLinearMap ≠ 0 := by
  let P : (I → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun k =>
    ∑ i, (w i * M.b k i) • LinearMap.proj i
  have hi : P * M.synth.toLinearMap = 1 := by
    ext y k
    change P (M.synth _) _ = _
    simp only [P,LinearMap.pi_apply,LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply,smul_eq_mul]
    exact M.project ho _ _
  have he : LinearMap.det P * LinearMap.det M.synth.toLinearMap = 1 := by
    rw [← map_mul, hi,map_one]
  exact right_ne_zero_of_mul_eq_one he

namespace ReferenceGraph
variable {d : ℝ} (a : TruePair.Reference.Data I d) {M : Modes (I → ℝ) I}

def fieldWeight (F : ℝ) (x : I → ℝ) :=
  Real.exp (-F - ((Action.sites a.ref).U x + (Action.sites a.ref).W x))

lemma field_meas (F : ℝ) : Measurable (fieldWeight a F) :=
  (measurable_const.sub ((Action.sites a.ref).quartic.smooth.continuous.measurable.add
    (Action.sites a.ref).quadratic.smooth.continuous.measurable)).exp

theorem gibbs (ho : M.Orthonormal a.model.w) (hC : M.kernel 0 = a.model.C)
    (F : ℝ) (hn : IsProbabilityMeasure (tilt (M.normal (M.r 0)) (fieldWeight a F))) :
    tilt (M.normal (M.r 0)) (fieldWeight a F) = a.model.law := by
  have he : M.normal (M.r 0) =
      (tilt volume (PhysicalSpin.Noise.pdf M.mass)).map M.synth.toLinearMap := by
    have hh : independentNormal (M.r 0) = PhysicalSpin.Noise.law M.mass := by
      rw [PhysicalSpin.Noise.gaussian M.pos]
      simp only [independentNormal,PhysicalSpin.Noise.var,Modes.r,add_zero]
    rw [Modes.normal,hh]
    rfl
  rw [he] at hn ⊢
  let Z := partitionFn a.J 0 a.r a.l
  have hz : 0 < Z := partitionFn_pos _ _ _ _ a.model.quartic
  let c := (PhysicalSpin.Noise.norm M.mass)⁻¹ * Real.exp (-F - constantTerm a) * Z
  have hp := PhysicalSpin.Noise.norm_pos M.pos
  have hc : 0 ≤ c := by unfold c; positivity
  refine linear_tilt (g := density a.J 0 a.r a.l) (Modes.synth_det ho)
    (PhysicalSpin.Noise.pdf_cont _).measurable (fun _ => (PhysicalSpin.Noise.pdf_pos M.pos _).le)
    (continuous_density _ _ _ _).measurable (field_meas a F) hc ?_ hn
    (show IsProbabilityMeasure a.model.law from inferInstance)
  intro y
  have h := combined a ho hC y
  have ha : -PhysicalSpin.Noise.energy M.mass y +
      (-F - ((Action.sites a.ref).U (M.synth y) + (Action.sites a.ref).W (M.synth y))) =
      -F - constantTerm a + logWeight a.J 0 a.r a.l (M.synth y) := by linarith only [h]
  change (PhysicalSpin.Noise.norm M.mass)⁻¹ * Real.exp (-PhysicalSpin.Noise.energy M.mass y) *
      Real.exp (-F - ((Action.sites a.ref).U (M.synth y) + (Action.sites a.ref).W (M.synth y))) =
    c * (Z⁻¹ * Real.exp (logWeight a.J 0 a.r a.l (M.synth y)))
  rw [mul_assoc, ← Real.exp_add, ha, Real.exp_add]
  unfold c
  field_simp

end ReferenceGraph
end Ordered.ScaleEvolution
end
