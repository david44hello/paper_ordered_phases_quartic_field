-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleDirectionForce
public import Ordered.Proofs.ScaleEvolutionSpatial

/-! Identify a differentiated scalar source with the volume pairing of two Hessian actions. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open scoped InnerProductSpace
namespace Modes
variable (M : Modes (I → ℝ) I) {f g : Params (I → ℝ) I → ℝ}
    {G : TruePair.Model I} {s : ℝ}

def second (f : Params (I → ℝ) I → ℝ) (s : ℝ) (x w : I → ℝ) :=
  M.siteGrad (D (w,0) f) s x

def smoothed (f : Params (I → ℝ) I → ℝ) (s : ℝ) (x : I → ℝ) :=
  M.push s (M.resolve s (M.grad f (x,M.amp s)))

def sourceGrad (f g : Params (I → ℝ) I → ℝ) (s : ℝ) (x : I → ℝ) :=
  M.second f s x (M.smoothed g s x) + M.second g s x (M.smoothed f s x)

theorem inner_dir (hf : Test f) (g : Params (I → ℝ) I → ℝ) (s : ℝ) (x : I → ℝ) :
    ⟪M.G f s x, M.G g s x⟫_ℝ = D (M.smoothed g s x) (M.atScale f s) x := by
  rw [M.inner_sum]
  unfold smoothed push D
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  have he : fderiv ℝ (M.atScale f s) x (M.b i) = D (M.v i) f (x,M.amp s) :=
    congrFun (M.spatial hf s (M.b i)) x
  rw [he]
  simp only [resolve,grad,D]
  ring

theorem swap (hf : Test f) (s : ℝ) (x u w : I → ℝ) :
    D w (M.atScale (D (u,0) f) s) x = D u (M.atScale (D (w,0) f) s) x := by
  rw [M.spatial (hf.dir _),M.spatial (hf.dir _),hf.commute]

theorem as_pair {w : I → ℝ} (ho : M.Orthonormal w) (hf : Test f) (hg : Test g)
    (s : ℝ) (x u : I → ℝ) :
    M.pairDir f g s u x = smear w (M.sourceGrad f g s x) u := by
  rw [pairDir,real_inner_comm _ (M.G f s x),M.inner_dir (hf.dir _),M.inner_dir (hg.dir _),
    M.swap hf,M.swap hg,M.differential ho (hf.dir _),M.differential ho (hg.dir _)]
  simp only [sourceGrad,second,smear,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem along (hf : Test f) (s : ℝ) (x w : I → ℝ) :
    HasDerivAt (fun t : ℝ => M.siteGrad f s (x + t • w)) (M.second f s x w) 0 := by
  have hd : HasDerivAt (fun t : ℝ => (x + t • w, M.amp s)) (w,0) 0 := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x).prodMk
      (hasDerivAt_const (0:ℝ) (M.amp s)))
  have he : HasDerivAt (fun t : ℝ => (M.grad f (x+t • w,M.amp s)).ofLp)
      (M.grad (D (w,0) f) (x,M.amp s)).ofLp 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    change HasDerivAt (fun t : ℝ => D (M.v i) f (x+t • w, M.amp s))
      (D (M.v i) (D (w,0) f) (x,M.amp s)) 0
    rw [hf.commute]
    simpa only [Function.comp_def,zero_smul,add_zero] using!
      (((hf.dir (M.v i)).diff _).hasFDerivAt.comp_hasDerivAt 0 hd)
  exact M.synth.hasFDerivAt.comp_hasDerivAt 0 he

end Modes

end Ordered.ScaleEvolution
end
