-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleConformalLaw

/-! Transform the discrete smear tests by the same volume and field change. The exponent five halves cancels exactly against the volume and field factors. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
namespace Conformal
variable {G : Mesh I} {f : I → ℝ} {k₀ : I → ℝ}

def test (f u : I → ℝ) (i : I) := u i / (f i^2 * √(f i))

lemma test_eq (G : Mesh I) (hf : ∀ i, 0 < f i) (u x : I → ℝ) :
    smear (G.change f).w (test f u) x = smear G.w u (Mesh.liftField f x) := by
  have he (i) : f i^2 * √(f i) * test f u i = u i := by
    have hi := hf i
    rw [test,mul_div_cancel₀ _ (by positivity : f i^2 * √(f i) ≠ 0)]
  exact (G.smear f hf (test f u) x).trans (Finset.sum_congr rfl fun i _ => by rw [he])

def vector (G : Mesh I) (u : Fin l → I → ℝ) (x : I → ℝ) (i : Fin l) :=
  smear G.w (u i) x

theorem test_law (hv : G.Valid) (hf : ∀ i, 0 < f i) (hk : ∀ i, 0 < k₀ i)
    (m : I → ℝ) (u : Fin l → I → ℝ) :
    (gas (G.change f) (coupling f k₀) (mass G f m)).map
      (vector (G.change f) (fun i => test f (u i))) = (gas G k₀ m).map (vector G u) := by
  have hm : Measurable (vector G u) := Measurable.of_eval fun _ => measurable_smear _ _
  have he : Measurable (Mesh.liftField f) := (change hf).toContinuousLinearEquiv.continuous.measurable
  rw [← law hv hf hk m,Measure.map_map hm he]
  exact congrArg (fun y => Measure.map y _) (funext fun x => funext fun i =>
    test_eq G hf (u i) x)

def residual (G : Mesh I) (hv : G.Valid) (k m : I → ℝ) (i : I) :=
  m i - 1 + 12*k i*hv.C i i - 96*k i*G.row hv.C k i

theorem recover (hv : G.Valid) (k m : I → ℝ) :
    G.bare hv.C k (residual G hv k m) = m := by
  funext i
  unfold Mesh.bare residual
  ring

end Conformal

end Ordered.ScaleEvolution
end
