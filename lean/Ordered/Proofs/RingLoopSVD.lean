-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsAssembly
public import Ordered.Proofs.FreeIntervalsProcess
public import Ordered.Proofs.RingLoopSVDReal
public import Ordered.Proofs.RingLoopSVDValues

/-! The real singular system of a square-integrable real kernel. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity MeridianDensity.Rings
open RingModes Longitude Pressure

namespace SVD
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem system (hinf : ¬ FiniteDimensional ℂ (SlabTransfer.H μ)) {A : Op μ} {k : Ω × Ω → ℝ}
    (h : SlabTransfer.Represents k A) (hm : MemLp k 2 (μ.prod μ)) : Nonempty (System A A) := by
  obtain ⟨v,hv,hr,ha,he⟩ := expansion hinf h hm
  refine ⟨⟨v,hv,hr,fun u => ?_⟩⟩
  simp only [singular_eq hv ha (fun _ => norm_nonneg _) he]
  exact he u

end SVD

theorem real_svd {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (SlabTransfer.H μ)]
    (hinf : ¬ FiniteDimensional ℂ (SlabTransfer.H μ)) : RealSVD μ := by
  intro A k h hm
  refine ⟨SVD.system hinf h hm,?_⟩
  obtain ⟨D⟩ := SVD.system hinf h.adjoint (LineOperator.HS.swap_mem hm)
  exact ⟨⟨D.v,D.orth,D.real,fun u => by
    simpa only [SVD.singular_adjoint] using D.norm u⟩⟩

namespace SVD
open ProbabilityTheory

/-- Any admissible frequencies. They only serve to quote the moments of the slice. -/
def rate : OU.Rate where
  ω i := i + 1
  gap i := by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  growth := ⟨1,0,one_pos,fun i => by linarith⟩

def coordinate (i : ℕ) : SlabTransfer.V OU.μ := (OU.eval_mem rate i).toLp _

theorem coordinate_orthonormal : Orthonormal ℝ coordinate := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← OU.eval_cov rate i j,covariance_eq_sub (OU.eval_mem rate i) (OU.eval_mem rate j),
    OU.eval_mean rate i,zero_mul,sub_zero,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(OU.eval_mem rate i).coeFn_toLp,(OU.eval_mem rate j).coeFn_toLp] with x hx hy
  rw [coordinate,coordinate,hx,hy,RCLike.inner_apply']
  rfl

theorem slice_infinite : ¬ FiniteDimensional ℂ (SlabTransfer.H OU.μ) := by
  intro h
  exact not_finite_iff_infinite.mpr inferInstance
    (include_orthonormal coordinate_orthonormal).linearIndependent.finite

instance slice_separable : TopologicalSpace.SeparableSpace (SlabTransfer.H OU.μ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

end SVD

/-- The real singular systems on the Gaussian slice of the ring model. -/
theorem real_svd_ou : RealSVD OU.μ := real_svd SVD.slice_infinite

end Ordered.RingLoop
end
