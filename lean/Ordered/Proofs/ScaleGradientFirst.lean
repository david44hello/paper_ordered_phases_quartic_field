-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSite
public import Ordered.Proofs.ScaleGradientScale

/-! Identify the volume derivative of the quartic convolution at every scale with the locally subtracted cubic and prove its uniform bound. -/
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
variable {s : ℝ} (M : Modes (I → ℝ) I)

def coefficients (s : ℝ) (i : I) (k : I) := M.amp s k * M.b k i

theorem shift_read (x z : I → ℝ) (i : I) :
    shift M.b (x,M.amp s) z i = read (x i) (coefficients M s i) z := by
  simp only [shift,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read,coefficients]
  exact congrArg (x i + ·) (Finset.sum_congr rfl fun _ _ => by ring)

theorem variance (hs : 0 ≤ s) (i : I) :
    ∑ k, coefficients M s i k ^ 2 = M.kernel s i i := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coefficients,mul_pow,Modes.amp,Real.sq_sqrt (M.r_pos hs k).le]
  ring

theorem derivative_cubic (g : Scale.Graph I) (hw : ∀ i, 0 < g.w i)
    (ho : M.Orthonormal g.w) (hs : 0 ≤ s) (x : I → ℝ) (i : I) :
    M.siteGrad ((Action.sites g).P M (white I)) s x i =
      4*g.lam i*(x i^3-3*(g.C i i-M.kernel s i i)*x i)+2*g.b i*x i := by
  let A := Action.sites g
  have hh := white_standard I
  let f := A.P M (white I)
  have ht : Test f := A.testP M hh
  have hm := M.differential ho ht s x (e i)
  have hsm (y : I → ℝ) : smear g.w y (e i) = g.w i * y i := by
    simp [smear,e,Pi.single_apply,mul_ite]
  apply mul_left_cancel₀ (hw i).ne'
  rw [hsm,M.spatial ht] at hm
  refine hm.symm.trans ?_
  unfold f Action.P
  rw [avg_spatial M.b hh A.quartic]
  change (∫ z, D (e i) (Action.sites g).U (shift M.b (x,M.amp s) z) ∂white I) = _
  simp_rw [directional,shift_read]
  rw [integral_const_mul,average_cubic g i hh,variance M hs]

theorem gradient (B : Concrete I d q) (hs : 1 ≤ s) (y : I → ℝ) :
    Volume.lp B.a.model.w (128/3)
      (B.M.siteGrad ((Action.sites B.a.ref).P B.M (white I)) s y) ≤
      Polynomial.localC d * s^((3:ℝ)/4) * fieldSize s (B.heat.size s y)^3 := by
  have he := funext (derivative_cubic B.M B.a.ref B.a.volume B.ortho
    (zero_le_one.trans hs) y)
  rw [he]
  exact Polynomial.first_bound B hs y

end Site

namespace Concrete
variable (B : Concrete I d q)

/-- Only the two nonlocal polynomial gradients remain to estimate here. -/
structure Higher (c : ℝ) : Prop where
  cpos : 0 ≤ c
  bounds : ∀ t ≥ q, ∀ y,
    let r := fieldSize t (B.heat.size t y)
    let A := Action.sites B.a.ref
    Volume.lp B.a.model.w (128/5) (B.M.siteGrad (A.R B.M (white I)) t y) ≤
      c * t ^ ((1:ℝ)/4) * Real.log (2*t) * r^5 ∧
    Volume.lp B.a.model.w (128/7) (B.M.siteGrad (A.S B.M (white I)) t y) ≤
      c * t ^ (-(1:ℝ)/4 + 9/(2*128)) * Real.log (2*t) * r^7

theorem first (h : B.Higher c) : B.PolynomialBounds (max (Polynomial.localC d) c) := by
  refine ⟨h.cpos.trans (le_max_right _ _),fun t ht y => ?_⟩
  have hs := B.hq.trans ht
  have hp := zero_lt_one.trans_le hs
  have hl : 0 ≤ Real.log (2*t) := Real.log_nonneg (by linarith)
  have hm : 0 ≤ B.heat.size t y := Real.rpow_nonneg (B.heat.cost_pos hp y) _
  have hr : 0 ≤ fieldSize t (B.heat.size t y) := by unfold fieldSize; positivity
  have h1 := le_max_left (Polynomial.localC d) c
  have h2 := le_max_right (Polynomial.localC d) c
  obtain ⟨hR,hS⟩ := h.bounds t ht y
  refine ⟨(Site.gradient B hs y).trans ?_,hR.trans ?_,hS.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (by positivity)) hl) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (by positivity)) hl) (by positivity)

end Concrete

end Ordered.ScaleEvolution
end
