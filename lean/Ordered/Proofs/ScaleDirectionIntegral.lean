-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleDirection

/-! The gradient of the third polynomial is the time integral of the differentiated generator. Propagate the differentiated polynomial so no differentiation under an improper integral is required. -/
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
variable (M : Modes E I) {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] (h : Standard μ)
  {f g : Params E I → ℝ}

lemma zero_endpoint (hf : Test f) (hz : ∀ x, f (x,0) = 0) (u x : E) :
    D (u,0) f (x,0) = 0 := by
  have h0 : (fun y => f (y,0)) = fun _ => 0 := funext hz
  have ha := (hf.diff (x,0)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (0 : I → ℝ) x))
  have ht := congrArg (fun L : E →L[ℝ] ℝ => L u) ha.fderiv
  change D u (fun y => f (y,0)) x = D (u,0) f (x,0) at ht
  rw [h0,Test.D_const] at ht
  exact ht.symm

include h
theorem propagated_zero [FiniteDimensional ℝ E] (hf : Test f) (hz : ∀ x, f (x,0) = 0)
    (hq : 0 < q) (x : E)
    (hi : IntegrableOn (fun t => ∫ y, M.L f t (M.translate q x t y) ∂μ) (Ioi q)) :
    M.atScale f q x = -(∫ t in Ioi q, ∫ y, M.L f t (M.translate q x t y) ∂μ) := by
  let F := fun t => avg M.v μ f (M.point q x t)
  have hc := (hf.avg M.v h).smooth.continuous
  have he : F q = M.atScale f q x := by
    have ez (y : I → ℝ) : M.translate q x q y = x := by simp [translate, shift, inc]
    simp [F,avg,Split.mean,M.shifted,ez,atScale]
  have hl : Tendsto F atTop (𝓝 0) := by
    have hy (y : I → ℝ) : f (shift M.v ((x, 0), M.amp q) y) = 0 := by
      have ha : shift M.v ((x, 0), M.amp q) y = (shift M.b (x, M.amp q) y, 0) := by
        ext <;> simp [shift,v,Prod.fst_sum,Prod.snd_sum]
      rw [ha,hz]
    have lim := (hc.tendsto _).comp (M.point_limit q x)
    have hz' : avg M.v μ f ((x,0),M.amp q) = 0 := by simp [avg,Split.mean,hy]
    rw [hz'] at lim
    exact lim
  have hc' : ContinuousOn F (Ici q) := hc.comp_continuousOn (M.point_cont hq x)
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto (hc' q self_mem_Ici)
    (fun _ ht => M.propagate h hf hq x ht) hi hl
  rw [eq,he,zero_sub,neg_neg]

def pairDir (f g : Params E I → ℝ) (t : ℝ) (u x : E) :=
  ⟪M.G (D (u,0) f) t x, M.G g t x⟫_ℝ + ⟪M.G f t x, M.G (D (u,0) g) t x⟫_ℝ

theorem force [FiniteDimensional ℝ E] (A : Action E) {t : ℝ} (ht : 0 ≤ t) (u x : E) :
    M.L (D (u,0) (A.S M μ)) t x = M.pairDir (A.P M μ) (A.R M μ) t u x := by
  rw [← M.dir_L (A.testS M h),funext (A.LS M h ht),
    M.dir_G (A.testP M h) (A.testR M h)]
  rfl

end Modes

end Ordered.ScaleEvolution
end
