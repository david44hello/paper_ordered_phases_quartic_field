-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleDirectionIntegral

/-! An exact directional formula at every starting scale, including integrability of the averaged source. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ m : ℝ}

open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Modes
variable (M : Modes E I) {μ : Measure (I → ℝ)} (h : Standard μ)
  {f g : Params E I → ℝ}

include h
theorem inner_int (hf : Test f) (hg : Test g) (q t : ℝ) (x : E) :
    Integrable (fun y => ⟪M.G f t (M.translate q x t y),
      M.G g t (M.translate q x t y)⟫_ℝ) μ := by
  have hv : Test (M.liftG f g t) := Test.sum fun i =>
    (Test.const (M.r t i^2)).mul ((hf.dir _).mul (hg.dir _))
  have hi := h.moment _ ((hv.translate M.v).right (M.point q x t))
  simp only [M.shifted,liftG] at hi
  simp only [M.inner_sum]
  exact hi

theorem direction_int (hf : Test f) (hg : Test g) (hq : 0 < q) (u x : E) :
    IntegrableOn (fun t => ∫ y, M.pairDir f g t u (M.translate q x t y) ∂μ) (Ioi q) := by
  refine ((M.propagate_int h (hf.dir (u,0)) hg hq x).add
    (M.propagate_int h hf (hg.dir (u,0)) hq x)).congr (ae_of_all _ fun t => ?_)
  exact (integral_add (M.inner_int h (hf.dir (u,0)) hg q t x)
    (M.inner_int h hf (hg.dir (u,0)) q t x)).symm

theorem differentiated [FiniteDimensional ℝ E] [IsProbabilityMeasure μ]
    (A : Action E) (hq : 0 < q) (u x : E) :
    D u (M.atScale (A.S M μ) q) x =
      -(∫ t in Ioi q, ∫ y, M.pairDir (A.P M μ) (A.R M μ) t u (M.translate q x t y) ∂μ) := by
  have hi := M.direction_int h (A.testP M h) (A.testR M h) hq u x
  have he : (fun t => ∫ y, M.L (D (u,0) (A.S M μ)) t (M.translate q x t y) ∂μ) =ᵐ[volume.restrict (Ioi q)]
      (fun t => ∫ y, M.pairDir (A.P M μ) (A.R M μ) t u (M.translate q x t y) ∂μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [M.force h A (hq.trans ht).le]
  have hz := zero_endpoint (A.testS M h) (fun z => (A.endpoint M z).2.2.1) u
  rw [M.spatial (A.testS M h),M.propagated_zero h ((A.testS M h).dir _) hz hq x
    (hi.congr he.symm),integral_congr_ae he]

end Modes

end Ordered.ScaleEvolution
end
