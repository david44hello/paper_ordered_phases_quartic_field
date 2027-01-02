-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientGaussian

/-! Evaluate the directional derivative of the local quartic before averaging, then use only the first and third moments. -/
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
variable (g : Scale.Graph I) (i : I)

def cubic (a : ℝ) := 4*g.lam i*(a^3-3*g.C i i*a) + 2*g.b i*a

theorem site_deriv (a : ℝ) : HasDerivAt (g.site i) (cubic g i a) a := by
  have h := hasDerivAt_id' a
  unfold cubic
  unfold Scale.Graph.site
  simp only [wick,Bool.false_eq_true,ite_false,ite_true]
  convert! (((((h.pow 4).sub ((h.pow 2).const_mul (6*g.C i i))).add_const
    (3*g.C i i^2)).const_mul (g.lam i)).add
      (((h.pow 2).sub_const (g.C i i)).const_mul (g.b i))) using 1
  ring

theorem directional (x : I → ℝ) :
    D (e i) (Action.sites g).U x = g.w i * cubic g i (x i) := by
  let A := Action.sites g
  have h (j : I) : HasDerivAt (fun t : ℝ => g.w j * g.site j (x j + t * e i j))
      (g.w j * (cubic g j (x j)* e i j)) 0 := by
    have hf : HasDerivAt (fun t : ℝ => x j + t * e i j) (e i j) 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (e i j)).const_add (x j))
    have hd := (site_deriv g j (x j + 0 * e i j)).comp 0 hf
    simpa only [zero_mul,add_zero,Function.comp_def] using! hd.const_mul (g.w j)
  have h1 : HasDerivAt (fun t : ℝ => A.U (x + t • e i)) (g.w i * cubic g i (x i)) 0 := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h j
    change HasDerivAt (fun t : ℝ => ∑ j, g.w j * g.site j (x j + t * e i j))
      (g.w i * cubic g i (x i)) 0
    simpa [e,Pi.single_apply,mul_ite] using! hs
  have hd : HasDerivAt (fun t : ℝ => x + t • e i) (e i) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const (e i)).const_add x)
  have h2 := ((A.quartic.diff _).hasFDerivAt.comp_hasDerivAt 0 hd)
  simp only [zero_smul,add_zero] at h2
  exact h2.unique h1

theorem average_cubic {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] (h : Standard μ)
    (a : ℝ) (b : I → ℝ) :
    (∫ z, cubic g i (read a b z) ∂μ) =
      4*g.lam i*(a^3-3*(g.C i i - ∑ j, b j ^ 2)*a) + 2*g.b i*a := by
  have hr := h.moment _ (polynomial a b)
  have hc := h.moment _ ((polynomial a b).pow 3)
  have ht := hr.const_mul (3*g.C i i)
  have hd : Integrable (fun z => read a b z^3 - 3*g.C i i*read a b z) μ := hc.sub ht
  unfold cubic
  rw [integral_add (hd.const_mul _) (hr.const_mul _),integral_const_mul,
    integral_const_mul,integral_sub hc ht,integral_const_mul,first h,third h]
  ring

end Site

end Ordered.ScaleEvolution
end
