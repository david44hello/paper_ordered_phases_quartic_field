-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionGenerator
public import Ordered.Proofs.ScaleWick

/-! Concrete graph actions and the first three negative log coefficients of
the Gaussian convolution. The auxiliary standard deviations are polynomial
variables, also at the endpoint where they are all zero. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace ContDiff

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

structure Action (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : E → ℝ
  W : E → ℝ
  quartic : Test U
  quadratic : Test W

namespace Action

/-- Graph coordinates can be ordinary evaluations or weighted spectral readings. -/
def graph (g : Graph I) (read : I → E →L[ℝ] ℝ) : Action E where
  U := g.U (fun i x => read i x)
  W := g.W (fun i x => read i x)
  quartic := by
    unfold Graph.U single
    refine Test.sum fun i => (Test.const _).mul ?_
    simp only [Graph.site, wick, Bool.false_eq_true, ite_false, ite_true]
    have h := Test.linear (read i)
    exact ((Test.const _).mul (((h.pow 4).sub ((Test.const _).mul (h.pow 2))).add
      (Test.const _))).add ((Test.const _).mul ((h.pow 2).sub (Test.const _)))
  quadratic := by
    unfold Graph.W pair
    refine Test.sum fun i => Test.sum fun j => (Test.const _).mul ?_
    simp only [wick, Bool.false_eq_true, ite_false]
    exact (Test.const _).mul (((Test.linear (read i)).pow 2).sub (Test.const _))

variable (A : Action E) (M : Modes E I) (μ : Measure (I → ℝ))

def B (x : E) := expCoefficient₂ (A.U x) (A.W x)
def C (x : E) := expCoefficient₃ (A.U x) (A.W x)

lemma testB : Test A.B := by
  unfold B expCoefficient₂
  simp only [div_eq_mul_inv]
  exact ((A.quartic.pow 2).mul (Test.const _)).sub A.quadratic

lemma testC : Test A.C := by
  unfold C expCoefficient₃
  simp only [div_eq_mul_inv]
  exact (A.quartic.mul A.quadratic).sub ((A.quartic.pow 3).mul (Test.const _))

def P := avg M.b μ A.U
def R (a : Params E I) :=
  (1 / 2 : ℝ) * (A.P M μ a * A.P M μ a) + (-1 : ℝ) * avg M.b μ A.B a
def S (a : Params E I) :=
  A.P M μ a * A.R M μ a + (-1 / 6 : ℝ) * ((A.P M μ a * A.P M μ a) * A.P M μ a) +
    (-1 : ℝ) * avg M.b μ A.C a
def V (a : Params E I) := A.P M μ a + A.R M μ a + A.S M μ a

variable {μ} (h : Standard μ)

include h in
lemma testP : Test (A.P M μ) := A.quartic.avg M.b h

include h in
lemma testR : Test (A.R M μ) :=
  ((Test.const _).mul ((A.testP M h).mul (A.testP M h))).add
    ((Test.const _).mul (A.testB.avg M.b h))

include h in
lemma testS : Test (A.S M μ) := by
  have hp := A.testP M h
  exact ((hp.mul (A.testR M h)).add ((Test.const _).mul ((hp.mul hp).mul hp))).add
    ((Test.const _).mul (A.testC.avg M.b h))

include h in
lemma testV : Test (A.V M μ) :=
  ((A.testP M h).add (A.testR M h)).add (A.testS M h)

theorem endpoint [IsProbabilityMeasure μ] (x : E) :
    A.P M μ (x, 0) = A.U x ∧ A.R M μ (x, 0) = A.W x ∧
    A.S M μ (x, 0) = 0 ∧ A.V M μ (x, 0) = A.U x + A.W x := by
  have hzero (f : E → ℝ) : avg M.b μ f (x, 0) = f x := by
    simp [avg, Split.mean, shift]
  simp only [V, S, R, P, hzero, B, C, expCoefficient₂, expCoefficient₃]
  exact ⟨trivial, by ring, by ring, by ring⟩

include h in
theorem terminal [IsProbabilityMeasure μ] {X : ℝ → E} {x : E}
    (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun s => M.atScale (A.V M μ) s (X s)) atTop (𝓝 (A.U x + A.W x)) := by
  rw [← (A.endpoint M (μ := μ) x).2.2.2]
  exact ((A.testV M h).smooth.continuous.tendsto _).comp (hx.prodMk_nhds M.amp_zero)

variable [FiniteDimensional ℝ E] {s : ℝ} (hs : 0 ≤ s) (x : E)
include h hs

lemma LP : M.L (A.P M μ) s x = 0 := M.harmonic h A.quartic hs x

lemma LR : M.L (A.R M μ) s x = ‖M.G (A.P M μ) s x‖ ^ 2 / 2 := by
  have hp := A.testP M h
  unfold R
  rw [M.L_add ((Test.const _).mul (hp.mul hp)) ((Test.const _).mul (A.testB.avg M.b h)),
    M.L_scale (hp.mul hp), M.L_scale (A.testB.avg M.b h),
    M.harmonic h A.testB hs, M.L_mul hp hp, A.LP M h hs, real_inner_self_eq_norm_sq]
  ring

lemma LS : M.L (A.S M μ) s x = ⟪M.G (A.P M μ) s x, M.G (A.R M μ) s x⟫_ℝ := by
  have hp := A.testP M h
  have hr := A.testR M h
  have hpp := hp.mul hp
  unfold S
  rw [M.L_add ((hp.mul hr).add ((Test.const _).mul (hpp.mul hp)))
      ((Test.const _).mul (A.testC.avg M.b h)),
    M.L_add (hp.mul hr) ((Test.const _).mul (hpp.mul hp)),
    M.L_scale (hpp.mul hp), M.L_scale (A.testC.avg M.b h), M.harmonic h A.testC hs,
    M.L_mul hp hr, M.L_mul hpp hp, M.L_mul hp hp, A.LP M h hs, A.LR M h hs,
    M.G_mul hp hp, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- Exact generator and martingale integrand for the full potential. -/
theorem evolution :
    M.L (A.V M μ) s x = ‖M.G (A.P M μ) s x‖ ^ 2 / 2 +
      ⟪M.G (A.P M μ) s x, M.G (A.R M μ) s x⟫_ℝ ∧
    M.G (A.V M μ) s x =
      M.G (A.P M μ) s x + M.G (A.R M μ) s x + M.G (A.S M μ) s x := by
  have hp := A.testP M h
  have hr := A.testR M h
  have hz := A.testS M h
  unfold V
  rw [M.L_add (hp.add hr) hz, M.L_add hp hr, A.LP M h hs, A.LR M h hs, A.LS M h hs,
    zero_add, M.G_add (hp.add hr) hz, M.G_add hp hr]
  exact ⟨rfl, rfl⟩

end Action
end Ordered.ScaleEvolution
end
