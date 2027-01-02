-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleSourceLimit
public import Ordered.Proofs.ScaleAdmissibleOps
public import Ordered.Proofs.ScaleNoiseTrace

/-! The scalar averaged source on a single mesh, including its derivative and measurability in both variables. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
open scoped InnerProductSpace
namespace Site
variable (B : Concrete I d q) {t : ℝ}

def scalar (t : ℝ) (x : I → ℝ) := ⟪B.M.G (P B) t x,B.M.G (R B) t x⟫_ℝ

def response (t : ℝ) (x : I → ℝ) :=
  ∫ z, scalar B t (B.M.translate q x t z) ∂white I

lemma lift_test (t : ℝ) : Test (B.M.liftG (P B) (R B) t) :=
  Test.sum fun i => (Test.const (B.M.r t i ^ 2)).mul
    (((Duhamel.testP B).dir (B.M.v i)).mul ((Duhamel.testR B).dir (B.M.v i)))

lemma response_eq (t : ℝ) (x : I → ℝ) :
    response B t x = avg B.M.v (white I) (B.M.liftG (P B) (R B) t) (B.M.point q x t) := by
  simp only [response,scalar,avg,Split.mean,Modes.shifted,Modes.liftG,Modes.inner_sum]

lemma response_diff (t : ℝ) : Differentiable ℝ (response B t) := by
  rw [funext (response_eq B t)]
  exact ((lift_test B t).avg B.M.v (white_standard I)).diff.comp
    ((differentiable_id.prodMk (differentiable_const (B.M.amp t))).prodMk
      (differentiable_const (B.M.inc q t)))

lemma response_meas : Measurable (fun p : ℝ × (I → ℝ) => response B p.1 p.2) := by
  have hr (i : I) : Measurable (fun p : (ℝ × (I → ℝ)) × (I → ℝ) => B.M.r p.1.1 i) := by
    unfold Modes.r
    fun_prop
  have ha : Measurable (fun p : (ℝ × (I → ℝ)) × (I → ℝ) => B.M.amp p.1.1) :=
    Measurable.of_eval fun i => (hr i).sqrt
  have hx : Measurable (fun p : (ℝ × (I → ℝ)) × (I → ℝ) =>
      B.M.translate q p.1.2 p.1.1 p.2) := by
    unfold Modes.translate shift Modes.inc Modes.r
    fun_prop
  suffices Measurable (fun p : (ℝ × (I → ℝ)) × (I → ℝ) =>
      scalar B p.1.1 (B.M.translate q p.1.2 p.1.1 p.2)) from
    this.stronglyMeasurable.integral_prod_right'.measurable
  simp only [scalar,Modes.inner_sum]
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((hr i).pow_const 2).mul
      ((((Duhamel.testP B).dir _).smooth.continuous.measurable.comp (hx.prodMk ha)).mul
        (((Duhamel.testR B).dir _).smooth.continuous.measurable.comp (hx.prodMk ha)))

theorem response_dir (t : ℝ) (x u : I → ℝ) :
    D u (response B t) x = smear B.a.ref.w (averageForce B q x t) u := by
  let f := B.M.liftG (P B) (R B) t
  let g := avg B.M.v (white I) f
  have hf := lift_test B t
  have hg : Test g := hf.avg B.M.v (white_standard I)
  have h := (hg.diff (B.M.point q x t)).hasFDerivAt.comp x
    (((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (B.M.amp t) x)).prodMk
      (hasFDerivAt_const (B.M.inc q t) x))
  have he : D u (response B t) x = D ((u,0),0) g (B.M.point q x t) := by
    rw [funext (response_eq B t)]
    exact congrArg (fun L : (I → ℝ) →L[ℝ] ℝ => L u) h.fderiv
  have hd (y : I → ℝ) : D (u,0) f (y,B.M.amp t) = smear B.a.ref.w (force B t y) u := by
    change B.M.atScale (D (u,0) f) t y = _
    rw [← B.M.spatial hf,← B.M.liftG_eq,B.M.dir_G (Duhamel.testP B) (Duhamel.testR B)]
    exact Duhamel.pair B t y u
  rw [he]
  unfold g
  rw [avg_spatial _ (white_standard I) hf]
  unfold f at hd
  simp only [avg,Split.mean,B.M.shifted,hd,averageForce,smear]
  have hi := integrable_pi_iff.mp (force_integrable B q t x)
  rw [integral_finsetSum _ (fun i _ => ((hi i).const_mul (B.a.ref.w i)).mul_const (u i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const,integral_const_mul]
  exact congrArg (fun r => B.a.ref.w i * r * u i)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).integral_comp_comm
      (force_integrable B q t x))

end Site

end Ordered.ScaleEvolution
end
