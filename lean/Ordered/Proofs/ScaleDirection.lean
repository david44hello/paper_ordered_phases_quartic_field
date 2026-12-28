-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionPropagation

/-! Spatial differentiation of the Gaussian evolution commutes with the heat generator. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Test
variable {f g : E → ℝ}

theorem commute (hf : Test f) (u v : E) : D u (D v f) = D v (D u f) := by
  induction hf with
  | const c => simp only [D_const]
  | linear l =>
    have hx (a : E) : D a (fun x => l x) = fun _ => l a := by funext x; simp [D]
    simp only [hx,D_const]
  | add h k ih ik =>
    rw [h.D_add k,h.D_add k,(h.dir _).D_add (k.dir _),(h.dir _).D_add (k.dir _),ih,ik]
  | mul h k ih ik =>
    simp only [h.D_mul k,(h.mul (k.dir _)).D_add (k.mul (h.dir _)),
      h.D_mul (k.dir _),k.D_mul (h.dir _),ih,ik]
    funext x
    ring

theorem D_sum {F : I → E → ℝ} (h : ∀ i, Test (F i)) (v : E) :
    D v (fun x => ∑ i, F i x) = fun x => ∑ i, D v (F i) x := by
  funext x
  unfold D
  rw [(HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((h i).diff x).hasFDerivAt)).fderiv]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ v) _ _

theorem D_scale (hf : Test f) (a : ℝ) (u : E) :
    D u (fun x => a * f x) = fun x => a * D u f x := by
  simp only [(Test.const a).D_mul hf,D_const,mul_zero,add_zero]

end Test

namespace Modes
variable (M : Modes E I) {f g : Params E I → ℝ}

def liftL (f : Params E I → ℝ) (s : ℝ) (x : Params E I) :=
  D (0,M.speed s) f x + (1/2:ℝ) * ∑ i, M.r s i ^ 2 * D (M.v i) (D (M.v i) f) x

lemma liftL_eq (s : ℝ) : M.L f s = M.atScale (M.liftL f s) s := by
  funext x
  simp only [L,liftL,atScale]
  ring

lemma dir_L (hf : Test f) (s : ℝ) (u : E) :
    D u (M.L f s) = M.L (D (u,0) f) s := by
  have h (i) := (Test.const (M.r s i^2)).mul ((hf.dir (M.v i)).dir (M.v i))
  have ht := Test.sum h
  have ht' : Test (M.liftL f s) := (hf.dir _).add ((Test.const (1/2)).mul ht)
  rw [liftL_eq,liftL_eq,M.spatial ht']
  unfold liftL
  simp only [(hf.dir _).D_add ((Test.const _).mul ht),ht.D_scale,
    Test.D_sum h,Test.D_scale ((hf.dir _).dir _),
    Test.commute hf (u,0),Test.commute (hf.dir _) (u,0)]

def liftG (f g : Params E I → ℝ) (s : ℝ) (x : Params E I) :=
  ∑ i, M.r s i ^ 2 * (D (M.v i) f x * D (M.v i) g x)

lemma liftG_eq (s : ℝ) :
    (fun x => ⟪M.G f s x, M.G g s x⟫_ℝ) = M.atScale (M.liftG f g s) s :=
  funext fun x => M.inner_sum _ _ _ x

theorem dir_G (hf : Test f) (hg : Test g) (s : ℝ) (u x : E) :
    D u (fun y => ⟪M.G f s y, M.G g s y⟫_ℝ) x =
      ⟪M.G (D (u,0) f) s x, M.G g s x⟫_ℝ + ⟪M.G f s x, M.G (D (u,0) g) s x⟫_ℝ := by
  have h (i) := (Test.const (M.r s i^2)).mul ((hf.dir (M.v i)).mul (hg.dir (M.v i)))
  have ht' : Test (M.liftG f g s) := Test.sum h
  rw [liftG_eq,M.spatial ht',M.inner_sum,M.inner_sum,← Finset.sum_add_distrib]
  unfold liftG
  simp only [atScale,Test.D_sum h,Test.D_scale ((hf.dir _).mul (hg.dir _)),
    (hf.dir _).D_mul (hg.dir _),Test.commute hf (u,0),Test.commute hg (u,0)]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Modes

end Ordered.ScaleEvolution
end
