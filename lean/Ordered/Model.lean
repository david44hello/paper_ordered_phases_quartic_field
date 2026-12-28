-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Ordered.Inputs.Published
public import QuarticField.Extremal

/-! Local observations and the two conclusions. A finite-ball law is written in smear
coordinates. Coordinates outside the ball may be padded arbitrarily. Only restrictions
to interior charts and traces read on these charts are used. -/
@[expose] public section
noncomputable section

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff
namespace Ordered

abbrev E := EuclideanSpace ℝ (Fin 3)
def coord : E ≃L[ℝ] Space := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

/-- The lattice coordinates use the sup norm. The ball in this paper is Euclidean. -/
def ball (a : E) (r : ℝ) : Set Space := coord.symm ⁻¹' Metric.ball a r
abbrev B (r : ℝ) := ball 0 r
abbrev O := E ≃ₗᵢ[ℝ] E
def move (g : O) (h : E) : Space ≃ₜ Space :=
  coord.symm.toHomeomorph.trans <| g.toHomeomorph.trans <|
    (Homeomorph.addRight h).trans coord.toHomeomorph

def pull (g : O) (h : E) (f : Test) : Test :=
  ⟨fun x => f (move g h x), f.contDiff.comp
    (coord.contDiff.comp ((g.contDiff.comp coord.symm.contDiff).add contDiff_const)),
    f.hasCompactSupport.comp_homeomorph (move g h), fun _ _ => trivial⟩

def act (g : O) (h : E) (X : Field) : Field := fun f => X (pull g h f)

theorem measurable_act (g : O) (h : E) : Measurable (act g h) :=
  Measurable.of_eval fun f => measurable_pi_apply (pull g h f)

def shift (h : E) := translateField (-coord h)

theorem measurable_shift (h : E) : Measurable (shift h) := measurable_translateField _

def Euclidean (P : State) : Prop := ∀ g h, P.map (act g h) = P

def IsBall (D : Domain) : Prop := ∃ a r, 0 < r ∧ D.val = ball a r

/-- All strictly interior charts. Absolute continuity is imposed on their joint
smear laws, including the countable families that realize Sobolev restrictions. -/
def NormalInside (p : Parameters) (P : State) (H : ℝ) : Prop :=
  ∀ W : Set Space, IsOpen W → Bornology.IsBounded W → closure W ⊆ B H →
    ∃ s T, Encloses W s ∧ Reference p s T ∧ marginal P W ≪ marginal T W

/-- A trace in the finite ball agrees with a local reading of the common trace
on every enclosing chart with buffer inside the ball. -/
def ChartTrace (p : Parameters) (K : Specification) (D : Domain)
    (H : ℝ) (P : State) (γ : TraceMap) : Prop :=
  ReadFrom P (exterior D.val ∩ B H) γ ∧
  ∀ W : Set Space, IsOpen W → frontier D.val ⊆ W → closure W ⊆ B H →
    ∀ᶠ s in atTop, Encloses D.val s → ∀ T, Reference p s T →
      ∃ read : Inside W → Trace, Measurable read ∧
        read ∘ observe W =ᵐ[P.toMeasure] γ ∧ read ∘ observe W =ᵐ[T.toMeasure] K.trace D

/-- The open exterior is taken within the observation ball. The representative
of a boundary trace is allowed to depend on the ball and the law. -/
def Interior (p : Parameters) (K : Specification) (H : ℝ) (P : State) : Prop :=
  NormalInside p P H ∧ ∀ D : Domain, IsBall D → closure D.val ⊆ B H →
    ∃ γ, ChartTrace p K D H P γ ∧
      conditionalLaw P D.val (exterior D.val ∩ B H) γ (K.inside D)

/-- A measurable version. At every point of differentiability it agrees
with the ordinary directional derivative. -/
def dTest (F : Field → ℝ) (v : E) (X : Field) : ℝ :=
  limUnder atTop (fun n : ℕ => (n+1:ℝ) * (F (shift (((n+1:ℝ)⁻¹) • v) X) - F X))

theorem measurable_dTest {F : Field → ℝ} (hF : Measurable F) (v : E) :
    Measurable (dTest F v) := by
  unfold dTest
  exact (StronglyMeasurable.limUnder (fun n : ℕ =>
    (measurable_const.mul ((hF.comp (measurable_shift _)).sub hF)).stronglyMeasurable)).measurable

theorem dTest_eq {F : Field → ℝ} {v : E} {X : Field} {a : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (shift (t • v) X)) a 0) : dTest F v X = a := by
  have hs : shift 0 X = X := by
    funext f
    change X (translateTest (-coord 0) f) = X f
    apply congrArg X
    apply TestFunction.ext
    intro x
    change f (x + -(-coord 0)) = f x
    simp
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact show 0 < ((n:ℝ)+1)⁻¹ by positivity
  apply Tendsto.limUnder_eq
  simpa only [Function.comp_def, zero_add, inv_inv, zero_smul, hs, smul_eq_mul] using
    h.tendsto_slope_zero_right.comp ht

abbrev MotionCoord := (E →L[ℝ] E) × E
def origin : MotionCoord := (ContinuousLinearMap.id ℝ E, 0)
def pose (g : O) (h : E) : MotionCoord := (g.toContinuousLinearEquiv.toContinuousLinearMap, h)

/-- Smoothness in a chart of the motion group, written by local extension to
ambient matrix and translation coordinates. Smoothness is imposed on a
realization of the law. A simultaneous statement on a conull measurable
subset of the raw product would also constrain nonphysical assignments. -/
def SmoothAtIdentity (P : State) (F : Field → ℝ) : Prop :=
  ∃ (S : Set Field) (ν : ProbabilityMeasure (↥S)), ν.map Subtype.val = P ∧
  ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ᵐ X ∂ν.toMeasure,
    ∃ f : MotionCoord → ℝ, ContDiffOn ℝ ∞ f (Metric.ball origin δ) ∧
      (∀ g h, pose g h ∈ Metric.ball origin δ → f (pose g h) = F (act g h X.val)) ∧
      ∀ y ∈ Metric.ball origin δ, ‖fderiv ℝ f y‖ ≤ M ∧
        ∀ u v : MotionCoord, ‖fderiv ℝ (fderiv ℝ f) y u v‖ ≤ M * ‖u‖ * ‖v‖

def SmoothLocal (P : State) (r : ℝ) (F : Field → ℝ) : Prop :=
  (∃ u < r, Measurable[regionSigma (B u)] F) ∧
  (∃ M : ℝ, ∀ X, |F X| ≤ M) ∧ SmoothAtIdentity P F

def mean (P : State) (F : Field → ℝ) := ∫ X, F X ∂P.toMeasure
def variance (P : State) (F : Field → ℝ) := ∫ X, (F X - mean P F)^2 ∂P.toMeasure
def radius (r₀ r : ℝ) (h : E) := max r₀ (r + ‖h‖ + 1)

/-- Supremum over events convention, written as a bound for each event. -/
def TVLe {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω) (c : ℝ) : Prop :=
  ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ c

def Gradient (p : Parameters) (K : Specification) (C r₀ : ℝ) : Prop :=
  ∀ (H : ℝ) (P : State), Interior p K H P → ∀ r : ℝ, r₀ ≤ r → 64*r ≤ H →
    ∀ (v : E), ‖v‖ = 1 → ∀ F, SmoothLocal P r F →
      (mean P (dTest F v))^2 ≤ C / Real.log (H/r) * variance P F

def TranslationBound (p : Parameters) (K : Specification) (C r₀ : ℝ) : Prop :=
  ∀ (H : ℝ) (P : State), Interior p K H P → ∀ (r : ℝ), 0 < r → ∀ h : E,
    64 * radius r₀ r h ≤ H →
    TVLe (marginal P (B r)) (marginal (P.map (shift h)) (B r))
      (C * ‖h‖ / Real.sqrt (Real.log (H / radius r₀ r h)))

/-- Theorem 25.1 at fixed positive coupling, any mass and zero field. -/
def Quantitative (p : Parameters) (K : Specification) : Prop :=
  ∃ C r₀ : ℝ, 1 ≤ C ∧ 1 ≤ r₀ ∧ Gradient p K C r₀ ∧ TranslationBound p K C r₀

/-- Theorem 1.1 at fixed positive coupling and subcritical mass, zero field.
The coefficient multiplies the greatest state. -/
def Classification (p : Parameters) (K : Specification) (lo hi : State) : Prop :=
  ∀ P, DLR p K P → (∃! α : ℝ, α ∈ Icc (0:ℝ) 1 ∧ Mix hi lo P α) ∧ Euclidean P

end Ordered
end
