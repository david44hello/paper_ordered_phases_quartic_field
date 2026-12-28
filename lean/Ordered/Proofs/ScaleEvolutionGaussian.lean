-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionPolynomial
public import Std.Tactic.BVDecide.Normalize.Prop

/-! Spectral Gaussian convolution on a finite real vector space.
Only the integration-by-parts rule for standard normal coordinates is used. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace ContDiff

namespace Ordered.ScaleEvolution
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

variable [FiniteDimensional ℝ E]

/-- Displacement in the specified modes, including their standard deviations. -/
def shift (b : I → E) (a : E × (I → ℝ)) (y : I → ℝ) :=
  a.1 + ∑ i, (a.2 i * y i) • b i

def e (i : I) : I → ℝ := Pi.single i 1

structure Standard (μ : Measure (I → ℝ)) : Prop where
  moment : ∀ f, Test f → Integrable f μ
  parts : ∀ i f, Test f → (∫ y, y i * f y ∂μ) = ∫ y, D (e i) f y ∂μ

variable (b : I → E) {f : E → ℝ} (μ : Measure (I → ℝ))

omit [FiniteDimensional ℝ E] in
lemma Test.translate (hf : Test f) : Split (fun a y => f (shift b a y)) := by
  induction hf with
  | const c => simpa using (Split.pure (E := E × (I → ℝ)) (Z := I → ℝ)
      (Test.const c) (Test.const 1))
  | linear l =>
    simp only [shift, map_add, map_sum, map_smul, smul_eq_mul]
    have h : Split (fun (a : E × (I → ℝ)) (_ : I → ℝ) => l a.1) := by
      simpa using Split.pure (Z := I → ℝ) (Test.linear (l.comp
        (ContinuousLinearMap.fst ℝ E (I → ℝ)))) (Test.const 1)
    refine h.add (Split.sum fun i => ?_)
    have h₁ := Test.linear ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ E (I → ℝ)))
    have h₂ := Test.linear (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)
    simpa [mul_assoc] using Split.pure h₁ (h₂.mul (Test.const (l (b i))))
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

/-- Gaussian convolution with arbitrary mode amplitudes as polynomial variables. -/
def avg (b : I → E) (μ : Measure (I → ℝ)) (f : E → ℝ) :=
  Split.mean μ (fun a y => f (shift b a y))

variable {μ}

omit [FiniteDimensional ℝ E] in
theorem Test.avg (hf : Test f) (h : Standard μ) : Test (ScaleEvolution.avg b μ f) :=
  ((hf.translate b).integrate h.moment).1

def shiftMap (y : I → ℝ) : E × (I → ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => shift b a y
    map_add' := by
      intro a c
      simp only [shift, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, add_smul,
        Finset.sum_add_distrib]
      abel
    map_smul' := by
      intro r a
      simp only [shift, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, smul_add, Finset.smul_sum, mul_smul, mul_assoc]
  }

def noiseMap (σ : I → ℝ) : (I → ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => ∑ i, (σ i * y i) • b i
    map_add' := by
      intro y z
      simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro r y
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
        smul_smul, mul_left_comm]
  }

lemma shiftD (hf : Test f) (y : I → ℝ) (a u : E × (I → ℝ)) :
    D u (fun c => f (shift b c y)) a = D (shift b u y) f (shift b a y) := by
  have h := ((hf.diff (shift b a y)).hasFDerivAt.comp a (shiftMap b y).hasFDerivAt).fderiv
  exact congrArg (fun L : E × (I → ℝ) →L[ℝ] ℝ => L u) h

omit [FiniteDimensional ℝ E] in
lemma noiseD (hf : Test f) (a : E × (I → ℝ)) (y : I → ℝ) (i : I) :
    D (e i) (fun z => f (shift b a z)) y = a.2 i * D (b i) f (shift b a y) := by
  have ht : HasFDerivAt (shift b a) (noiseMap b a.2) y :=
    (noiseMap b a.2).hasFDerivAt.const_add a.1
  have h := ((hf.diff (shift b a y)).hasFDerivAt.comp y ht).fderiv
  have he : noiseMap b a.2 (e i) = a.2 i • b i := by
    change ∑ j, (a.2 j * e i j) • b j = _
    simp [e, Pi.single_apply]
  change fderiv ℝ (f ∘ shift b a) y (e i) = _
  rw [h, ContinuousLinearMap.comp_apply, he, map_smul]
  rfl

theorem avg_spatial (h : Standard μ) (hf : Test f) (v : E) :
    D (v, 0) (avg b μ f) = avg b μ (D v f) := by
  funext a
  have he := (((hf.translate b).integrate h.moment).2 (v, 0) a).2
  simp_rw [shiftD b hf, show ∀ y, shift b (v, 0) y = v by simp [shift]] at he
  exact he

theorem avg_amplitude (h : Standard μ) (hf : Test f) (a : E × (I → ℝ)) (u : I → ℝ) :
    D (0, u) (avg b μ f) a =
      ∑ i, (u i * a.2 i) * avg b μ (D (b i) (D (b i) f)) a := by
  let F := fun i y => D (b i) f (shift b a y)
  have ht (i) : Test (F i) := ((hf.dir (b i)).translate b).right a
  have hi (i) : Integrable (fun y => y i * F i y) μ :=
    h.moment _ ((Test.linear (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : I => ℝ) i)).mul (ht i))
  have he := (((hf.translate b).integrate h.moment).2 (0, u) a).2
  have hd (y : I → ℝ) : D ((0, u) : E × (I → ℝ)) (fun c => f (shift b c y)) a =
      ∑ i, u i * (y i * F i y) := by
    rw [shiftD b hf]
    simp only [D, shift, zero_add, map_sum, map_smul, smul_eq_mul, mul_assoc, F]
  simp_rw [hd] at he
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (u i))] at he
  refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_const_mul, h.parts i _ (ht i)]
  simp only [F, noiseD b (hf.dir (b i)), integral_const_mul, mul_assoc, avg, Split.mean]

end Ordered.ScaleEvolution
end
