-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsMehler
public import Ordered.Proofs.FreeIntervalsClosure
public import Ordered.Proofs.FreeIntervalsPolynomial

/-! §22. All real parts of first-chaos fields on the canonical stationary
line form one centered Gaussian process. No joint-smear law is needed. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open ProbabilityTheory Ordered.RingModes.Noise
namespace OU

open MeridianDensity SlabTransfer MeridianDensity.Rings

variable (R : Rate)

def lift (t : ℝ) : GaussianSpan.H μ →ₗᵢ[ℝ] GaussianSpan.H law :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (stationary R t)

include R in
theorem eval_gaussian : IsGaussianProcess eval μ := by
  have h := gaussian_map eval_meas (x_meas R 0)
    (show IsGaussianProcess (fun i => eval i ∘ x R 0) law from
      (gaussian R).comp_right (fun i => (0,i)))
  rw [(stationary R 0).map_eq] at h
  exact h

def z (i : ℕ) : GaussianSpan.H μ :=
  ((eval_gaussian R).hasGaussianLaw_eval i).memLp_two.toLp _

theorem z_ae (i : ℕ) : ⇑(z R i) =ᵐ[μ] eval i := MemLp.coeFn_toLp _

def sliceSpan := (Submodule.span ℝ (range (z R))).topologicalClosure

def onLine (p : ℝ × ℕ) := lift R p.1 (z R p.2)

theorem onLine_ae (p : ℝ × ℕ) : ⇑(onLine R p) =ᵐ[law] coord R p.1 p.2 :=
  (Lp.coeFn_compMeasurePreserving _ (stationary R p.1)).trans
    ((stationary R p.1).quasiMeasurePreserving.ae_eq_comp (z_ae R p.2))

theorem lift_mem (t : ℝ) {f : GaussianSpan.H μ} (hf : f ∈ sliceSpan R) :
    lift R t f ∈ (Submodule.span ℝ (range (onLine R))).topologicalClosure := by
  let U := Submodule.span ℝ (range (onLine R))
  let T := U.topologicalClosure.comap (lift R t).toLinearMap
  have hc : IsClosed (T : Set (GaussianSpan.H μ)) :=
    U.isClosed_topologicalClosure.preimage (lift R t).continuous
  have he : Submodule.span ℝ (range (z R)) ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact U.le_topologicalClosure (Submodule.subset_span ⟨(t,i),rfl⟩)
  exact (Submodule.topologicalClosure_minimal _ he hc) hf

theorem zero_mean {f : GaussianSpan.H μ} (hf : f ∈ sliceSpan R) : (∫ x, f x ∂μ) = 0 := by
  have hc : IsClosed {g : GaussianSpan.H μ | (∫ x, g x ∂μ) = 0} :=
    isClosed_eq GaussianSpan.mean_continuous continuous_const
  refine closure_minimal (s := (Submodule.span ℝ (range (z R)) : Set (GaussianSpan.H μ)))
    ?_ hc hf
  intro u hu
  change (∫ x, u x ∂μ) = 0
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  unfold Finsupp.sum
  rw [integral_congr_ae (Lp.coeFn_finsetSum _ _)]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ fun i _ => (Lp.memLp _).integrable (by norm_num)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_congr_ae (Lp.coeFn_smul _ _)]
  simp only [Pi.smul_apply]
  rw [integral_smul,integral_congr_ae (z_ae R i)]
  have he := integral_map ((x_meas R 0).aemeasurable (μ := law))
    (eval_meas i).aestronglyMeasurable
  rw [(stationary R 0).map_eq] at he
  rw [he.trans (mean R 0 i),smul_zero]

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E}

/-- The real parts of one-particle vectors lie in the usual first
Wiener chaos of the product measure. -/
def FirstSpan (J : Space E ≃ₗᵢ[ℂ] H μ) : Prop :=
  ∀ u : H μ, (∀ m, m ≠ 1 → J.symm u m = 0) →
    Complex.reCLM.compLpL 2 μ u ∈ sliceSpan R

omit [FiniteDimensional ℂ E] in
theorem slice_gaussian {I : Type} {X : I → State → ℝ}
    (hm : ∀ i, Measurable (X i)) (J : Space E ≃ₗᵢ[ℂ] H μ) (hJ : FirstSpan R J)
    (u : I → H μ) (hu : ∀ i m, m ≠ 1 → J.symm (u i) m = 0)
    (hx : ∀ i, ⇑(u i) =ᵐ[μ] fun x => (X i x : ℂ)) : IsGaussianProcess X μ := by
  refine GaussianSpan.process (eval_gaussian R) (z_ae R) hm (fun i =>
    ⟨_,hJ _ (hu i),?_⟩)
  filter_upwards [Complex.reCLM.coeFn_compLpL (u i),hx i] with x h₁ h₂
  rw [h₁,h₂]
  exact Complex.ofReal_re _

theorem readings {S : Slice P μ ι} {F : Flow S law} (he : F.x = x R)
    (hJ : FirstSpan R S.J) (A : Smooth S) : F.GaussianReadings := by
  constructor
  · intro i
    have hm := hJ (vector S false i) (A.coordinates false i).degree
    refine (integral_congr_ae ?_).trans (zero_mean R hm)
    filter_upwards [Complex.reCLM.coeFn_compLpL (vector S false i),vector_ae S false i]
      with y hy hv
    rw [hy,hv]
    rfl
  refine GaussianSpan.process (gaussian R) (onLine_ae R)
    (fun p => F.read_meas _ _ _ _) ?_
  rintro ⟨b,i,t,r⟩
  let v := rotateOp S.J r (vector S b i)
  have hm := hJ v ((A.coordinates b i).rotate r).degree
  refine ⟨_,lift_mem R t hm,?_⟩
  have hc := Lp.coeFn_compMeasurePreserving (Complex.reCLM.compLpL 2 μ v) (stationary R t)
  have hc' := (stationary R t).quasiMeasurePreserving.ae_eq_comp
    (Complex.reCLM.coeFn_compLpL v)
  have hv : ⇑v ∘ x R t =ᵐ[law] fun ω => (F.read b i t r ω : ℂ) := by
    rw [← he]
    exact (F.pull_ae t v).symm.trans (F.read_ae b i t r)
  filter_upwards [hc,hc',hv] with ω h₁ h₂ h₃
  exact (h₁.trans h₂).trans (congrArg Complex.re h₃)

end OU

end Ordered.MeridianApprox.FreeIntervals
end
