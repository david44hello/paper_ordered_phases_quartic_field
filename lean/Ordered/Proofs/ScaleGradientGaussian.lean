-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionApplication

/-! First three translated Gaussian moments in a single site reading. Integration by parts suffices. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Site
variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

def read (a : ℝ) (b : I → ℝ) (z : I → ℝ) := a + ∑ i, b i * z i

def vec (b : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, b i • ContinuousLinearMap.proj i

theorem apply_vec (b z : I → ℝ) : vec b z = ∑ i, b i * z i := by
  change (ContinuousLinearMap.apply ℝ ℝ z) (vec b) = _
  rw [vec,map_sum]
  rfl

theorem polynomial (a : ℝ) (b : I → ℝ) : Test (read a b) := by
  have he : read a b = fun z => a + vec b z := by ext; rw [apply_vec]; rfl
  rw [he]
  exact (Test.const _).add (Test.linear _)

theorem partial_read (a : ℝ) (b z : I → ℝ) (i : I) : D (e i) (read a b) z = b i := by
  have h : HasFDerivAt (read a b) (vec b) z := by
    rw [show read a b = fun z => a + vec b z by ext; rw [apply_vec]; rfl]
    exact (vec b).hasFDerivAt.const_add a
  rw [D,h.fderiv,apply_vec]
  simp [e,Pi.single_apply,mul_ite]

theorem step (h : Standard μ) (a : ℝ) (b : I → ℝ) (f : (I → ℝ) → ℝ) (hf : Test f) :
    (∫ z, read a b z * f z ∂μ) = a * (∫ z, f z ∂μ) +
      ∑ i, b i * ∫ z, D (e i) f z ∂μ := by
  have hp (i : I) : Integrable (fun z => b i * (z i * f z)) μ :=
    (h.moment _ ((Test.linear (ContinuousLinearMap.proj i)).mul hf)).const_mul _
  have he (z) : read a b z * f z = a * f z + ∑ i, b i * (z i * f z) := by
    simp only [read,add_mul,Finset.sum_mul,mul_assoc]
  simp_rw [he]
  rw [integral_add ((h.moment _ hf).const_mul _) (integrable_finsetSum _ fun i _ => hp i),
    integral_const_mul, integral_finsetSum _ (fun i _ => hp i)]
  simp_rw [integral_const_mul,h.parts _ f hf]

theorem first (h : Standard μ) (a : ℝ) (b : I → ℝ) : (∫ z, read a b z ∂μ) = a := by
  simpa [Test.D_const] using step h a b _ (Test.const 1)

theorem second (h : Standard μ) (a : ℝ) (b : I → ℝ) :
    (∫ z, read a b z ^ 2 ∂μ) = a^2 + ∑ i, b i ^ 2 := by
  simp only [sq]
  rw [step h _ _ _ (polynomial a b),first h]
  simp [partial_read]

theorem third (h : Standard μ) (a : ℝ) (b : I → ℝ) :
    (∫ z, read a b z ^ 3 ∂μ) = a^3 + 3*a * ∑ i, b i ^ 2 := by
  have he (i) : D (e i) (fun z => read a b z ^ 2) = fun z => 2 * b i * read a b z := by
    simp only [sq,Test.D_mul (polynomial a b) (polynomial a b),partial_read]
    ext z
    ring
  simp_rw [show ∀ z, read a b z ^ 3 = read a b z * read a b z ^ 2 from fun z => by ring]
  rw [step h a b _ ((polynomial a b).pow 2),second h]
  simp_rw [he,integral_const_mul,first h]
  have hh : ∑ i, b i * (2*b i*a) = 2*a * ∑ i, b i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hh]
  ring

end Site

end Ordered.ScaleEvolution
end
