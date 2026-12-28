-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionGaussian
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Topology.UniformSpace.Uniformizable

/-! Gaussian integration by parts from invariance of two independent
copies under rotation. Differentiation uses finite separation again. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open ProbabilityTheory
open scoped Classical ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

section Moments

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [IsGaussian μ] {f : E → ℝ}

lemma Test.moments (hf : Test f) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp f p μ := by
  induction hf generalizing p with
  | const c => exact memLp_const _
  | linear l => exact l.comp_memLp' (IsGaussian.memLp_id μ p hp)
  | add _ _ ih ik => exact (ih p hp).add (ik p hp)
  | mul _ _ ih ik =>
    have : ENNReal.HolderTriple (2*p) (2*p) p := ⟨by
      rw [ENNReal.mul_inv (Or.inr hp) (Or.inl (by simp)), ← add_mul,
        ENNReal.inv_two_add_inv_two, one_mul]⟩
    exact (ih (2*p) (ENNReal.mul_ne_top (by simp) hp)).mul
      (ik (2*p) (ENNReal.mul_ne_top (by simp) hp))

lemma Test.integrable (hf : Test f) : Integrable f μ :=
  memLp_one_iff_integrable.mp (hf.moments μ 1 (by simp))

end Moments

namespace Standard

abbrev Vec (I : Type) := I → ℝ

def turn (i : I) (f : Vec I → ℝ) (a : ℝ × ℝ) (z : Vec I × Vec I) :=
  f (a.1 • z.1 + a.2 • z.2) * (-a.2 * z.1 i + a.1 * z.2 i)

lemma turn_split (i : I) {f : Vec I → ℝ} (hf : Test f) : Split (turn i f) := by
  have ht : Split (fun (a : ℝ × ℝ) (z : Vec I × Vec I) => f (a.1 • z.1 + a.2 • z.2)) := by
    induction hf with
    | const c => simpa using (Split.pure (E := ℝ × ℝ) (Z := Vec I × Vec I)
        (Test.const c) (Test.const 1))
    | linear l =>
      simp only [map_add, map_smul, smul_eq_mul]
      exact (Split.pure (Test.linear (ContinuousLinearMap.fst ℝ ℝ ℝ))
        (Test.linear (l.comp (ContinuousLinearMap.fst ℝ (Vec I) (Vec I))))).add
          (Split.pure (Test.linear (ContinuousLinearMap.snd ℝ ℝ ℝ))
            (Test.linear (l.comp (ContinuousLinearMap.snd ℝ (Vec I) (Vec I)))))
    | add _ _ ha hb => exact ha.add hb
    | mul _ _ ha hb => exact ha.mul hb
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i
  exact ht.mul ((Split.pure (Test.linear (-ContinuousLinearMap.snd ℝ ℝ ℝ))
    (Test.linear (L.comp (ContinuousLinearMap.fst ℝ (Vec I) (Vec I))))).add
      (Split.pure (Test.linear (ContinuousLinearMap.fst ℝ ℝ ℝ))
        (Test.linear (L.comp (ContinuousLinearMap.snd ℝ (Vec I) (Vec I))))))

lemma turn_D (i : I) {f : Vec I → ℝ} (hf : Test f) (z : Vec I × Vec I) :
    D (0,1) (fun a => turn i f a z) (1,0) =
      z.2 i * D z.2 f z.1 - z.1 i * f z.1 := by
  let g := fun a => turn i f a z
  have hp : HasDerivAt (fun t : ℝ => ((1:ℝ),t)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have ha := (((turn_split i hf).left z).diff (1,0)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hv : HasDerivAt (fun t : ℝ => z.1 + t • z.2) z.2 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const z.2).const_add z.1)
  have hw := (hf.diff (z.1 + (0:ℝ) • z.2)).hasFDerivAt.comp_hasDerivAt 0 hv
  have hb := hw.mul (((hasDerivAt_id' (0:ℝ)).neg.mul_const (z.1 i)).add_const (z.2 i))
  simp only [Function.comp_def, turn, one_smul, one_mul, zero_smul, add_zero] at ha hb
  exact (ha.unique hb).trans (by simp [D, Pi.neg_apply]; ring)

lemma rotation (μ : Measure (Vec I)) [IsGaussian μ] (h0 : (∫ z, z ∂μ) = 0)
    (i : I) {f : Vec I → ℝ} (hf : Test f) :
    (∫ z, z.2 i * D z.2 f z.1 - z.1 i * f z.1 ∂μ.prod μ) = 0 := by
  let A := Split.mean (μ.prod μ) (turn i f)
  have he (t : ℝ) : A (Real.cos t,Real.sin t) = A (1,0) := by
    have hr := IsGaussian.map_rotation_eq_self (μ := μ) h0 t
    have hm := ((turn_split i hf).right (1,0)).smooth.continuous.measurable
    have hh := integral_map (μ := μ.prod μ)
      (ContinuousLinearMap.rotation t).continuous.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hr] at hh
    simpa only [A,Split.mean,turn, ContinuousLinearMap.rotation_apply, one_smul, zero_smul,
      add_zero, neg_zero, zero_mul, one_mul, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      using hh.symm
  obtain ⟨hA,hd⟩ := (turn_split i hf).integrate (μ := μ.prod μ)
    (fun _ ht => ht.integrable _)
  have hp : HasDerivAt (fun t => (Real.cos t, Real.sin t)) (0,1) 0 := by
    simpa using (Real.hasDerivAt_cos 0).prodMk (Real.hasDerivAt_sin 0)
  have ha := (hA.diff (Real.cos 0,Real.sin 0)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hz : D (0,1) A (1,0) = 0 := by
    change HasDerivAt (fun t => A (Real.cos t,Real.sin t)) _ 0 at ha
    simp only [he, Real.cos_zero,Real.sin_zero] at ha
    exact ha.unique (hasDerivAt_const _ _)
  have hh := (hd (0,1) (1,0)).2
  simp_rw [turn_D i hf] at hh
  exact hh.symm.trans hz

theorem of_gaussian (μ : Measure (Vec I)) [IsGaussian μ] (h0 : (∫ z, z ∂μ) = 0)
    (cov : ∀ (i : I) (l : Vec I →L[ℝ] ℝ), (∫ y, y i * l y ∂μ) = l (e i)) :
    Standard μ := by
  refine ⟨fun _ hf => hf.integrable μ, fun i f hf => ?_⟩
  have hd := ((turn_split i hf).integrate (μ := μ.prod μ)
    (fun _ ht => ht.integrable _)).2 (0,1) (1,0) |>.1
  simp_rw [turn_D i hf] at hd
  have he := rotation μ h0 i hf
  rw [integral_prod _ hd] at he
  have hi (l : Vec I →L[ℝ] ℝ) : Integrable (fun y => y i * l y) μ :=
    ((Test.linear (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : I => ℝ) i)).mul (Test.linear l)).integrable μ
  have hx (x : Vec I) : (∫ y, y i * D y f x - x i * f x ∂μ) = D (e i) f x - x i * f x := by
    unfold D
    rw [integral_sub (hi _) (integrable_const _),cov,integral_const]
    simp
  simp_rw [hx] at he
  have hf' : Integrable (fun y => y i * f y) μ :=
    ((Test.linear (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : I => ℝ) i)).mul hf).integrable μ
  rw [integral_sub ((hf.dir (e i)).integrable μ) hf'] at he
  exact (sub_eq_zero.mp he).symm

end Standard
end Ordered.ScaleEvolution
end
