-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleLowInput
public import Ordered.Proofs.ScaleMeshGraph
public import Ordered.Proofs.ScaleGradientUniform
public import Ordered.Proofs.ScaleReferenceFamily
public import Ordered.Proofs.TruePairObservation

/-! Assemble the graph observations on the actual Gibbs and low laws. One Wiener law and the same stochastic calculus rules are used on every graph. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block ScaleMatching

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {q : ℝ}

structure Calculus where
  P : Measure Wiener.Sample
  [prob : IsProbabilityMeasure P]
  brownian : IsBrownianReal Wiener.eval P
  rules : ∀ (I : Type) [Fintype I], StochasticRules (I → ℝ) I (I → Wiener.Sample)

attribute [instance] Calculus.prob

structure Constants where
  sizeBound : ℝ
  heatBound : ℝ
  lower : ℝ

namespace Constants
variable (b : Constants)
def d := Physical.allowance b.heatBound b.sizeBound
def τ := ReferenceFamily.shift b.d b.heatBound
def h := Reference.fieldLevel b.d b.τ b.lower
def m := Reference.meanBound b.d b.τ b.lower
def smoothingCost := Smoothing.smoothingCost b.d
def block := blockConstant b.d b.τ b.m b.h
def normal := 2^128 * (4*Concrete.normalConstant b.d)
def polynomialCost := Concrete.polynomialCost b.d
def gradient := 4 * ((b.d+1)*(128*((b.d+1)*b.polynomialCost)))^2
def smoothing := b.smoothingCost * (17*(128*((b.d+1)*b.polynomialCost)))
def pair := pairConstant b.d b.τ b.m b.h
end Constants

structure GraphMatch (b : Constants) (q : ℝ) (v : Fin l → HeatTest V) (j : ℕ)
    (α : ProbabilityMeasure (Fin l → ℝ)) (γ : Measure Ω) (S : Sample Ω (Fin l → ℝ)) where
  I : Type
  [finite : Fintype I]
  mesh : Physical.Data I b.sizeBound b.heatBound b.lower
  start : 1 ≤ q
  test : V →ₗ[ℝ] (I → ℝ)
  ht : ∀ f, TruePair.square mesh.G.w (test f) ≤ ‖f‖^2
  trajectory : ∀ i t, 0 < t → test ((v i).heat j t) =
    Real.exp (-t) • TruePair.Block.act (mesh.concrete start).a.model
      (mesh.G.kernel t) (test ((v i).test j))
  physical : mesh.law.map ((mesh.concrete start).readings test v j) = α.toMeasure
  gaussian : (mesh.concrete start).Match test v j γ S

attribute [instance] GraphMatch.finite

namespace GraphMatch
variable {b : Constants} {v : Fin l → HeatTest V}
  {α : ProbabilityMeasure (Fin l → ℝ)} {S : Sample Ω (Fin l → ℝ)}
  (M : GraphMatch b q v j α γ S)

abbrev D : Concrete M.I b.d q := M.mesh.concrete M.start

def geometry : ReferenceFamily.Geometry M.D b.heatBound b.lower := M.mesh.actual M.start

theorem true_projection : M.D.a.model.law.map (M.D.readings M.test v j) = α.toMeasure := by
  exact (congrArg (Measure.map (M.D.readings M.test v j))
    (M.mesh.physical_law M.start)).trans M.physical

theorem equation : HeatEquation M.D.heat := M.geometry.equation

theorem criterion : Reference.Criterion M.D.a M.D.path b.τ b.h b.m :=
  M.geometry.criterion

theorem smooth [CompleteSpace V] (i : Fin l) :
    M.test (resolvent q ((v i).heat j)) =
      TruePair.Block.act M.D.a.model (M.D.M.kernel q) (M.test ((v i).test j)) :=
  TruePair.Projection.projected M.D.path M.equation M.D.hq M.test M.ht ((v i).test j)
    ((v i).heat j) ((v i).continuous j) ((v i).bound j) (M.trajectory i)

theorem estimates : M.D.Gradients b.polynomialCost b.smoothingCost :=
  M.D.gradients M.equation

include M in
theorem nonnegative : 0 ≤ b.block ∧ 0 ≤ b.normal ∧ 0 ≤ b.gradient ∧ 0 ≤ b.smoothing := by
  have hd := M.D.a.heat.sizes.nonneg
  have hn := Concrete.normal_nonnegative hd
  have hc := M.estimates.cpos
  have hk := M.estimates.kpos
  refine ⟨M.criterion.nonneg.2,?_,?_,?_⟩
  · unfold Constants.normal
    positivity
  · unfold Constants.gradient
    positivity
  · unfold Constants.smoothing
    positivity

def observation [CompleteSpace V] (T : Calculus) (hz : 0 < S.Z γ q) :
    Observation q b.block b.normal b.gradient b.smoothing b.pair v j α (S.law hz) :=
  M.D.observation M.test v j M.criterion M.equation M.estimates M.ht M.smooth M.true_projection
    (M.D.projected M.test v j T.brownian (T.rules M.I) M.gaussian hz)
    T.brownian (T.rules M.I)

end GraphMatch

def GraphPair (α β : ℕ → ProbabilityMeasure (Fin l → ℝ)) : Prop :=
  ∃ (b : Constants) (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (_ : CompleteSpace V) (v₁ v₂ : Fin l → HeatTest V),
    ∀ᶠ q : ℝ in atTop, 1 ≤ q → ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (γ : ProbabilityMeasure Ω) (w : Sample Ω (Fin l → ℝ)) (u v : Convergence γ.toMeasure w),
      (∀ᶠ j in atTop, Nonempty (GraphMatch b q v₁ j (α j) γ.toMeasure (u.sample j))) ∧
      ∀ᶠ j in atTop, Nonempty (GraphMatch b q v₂ j (β j) γ.toMeasure (v.sample j))

theorem GraphPair.coupled {α β : ℕ → ProbabilityMeasure (Fin l → ℝ)}
    (h : GraphPair α β) (T : Calculus) : Coupled α β := by
  obtain ⟨b,V,hV1,hV2,hV3,v₁,v₂,h⟩ := h
  obtain ⟨q,hq,hq'⟩ := (h.and (eventually_ge_atTop 1)).exists
  obtain ⟨Ω,mΩ,γ,w,u,v,h₁,_⟩ := hq hq'
  obtain ⟨j,⟨M⟩⟩ := h₁.exists
  obtain ⟨h1,h2,h3,h4⟩ := M.nonnegative
  refine ⟨b.block,b.normal,b.gradient,b.smoothing,b.pair,V,hV1,hV2,hV3,v₁,v₂,h1,h2,h3,h4,?_⟩
  filter_upwards [h,eventually_gt_atTop (16^128 * IncGaussian.K b.d)] with q hq hlarge
  intro hq'
  obtain ⟨Ω,mΩ,γ,w,u,v,h₁,h₂⟩ := hq hq'
  have hs : 16^128 * IncGaussian.K b.d / q < 1 :=
    (div_lt_one (zero_lt_one.trans_le hq')).mpr hlarge
  obtain ⟨u',hu⟩ := u.coupling hs
    (h₁.mono fun j h => h.some.gaussian.input h.some.equation)
  obtain ⟨v',hv⟩ := v.coupling hs
    (h₂.mono fun j h => h.some.gaussian.input h.some.equation)
  refine ⟨Ω,mΩ,γ,w,u',v',?_,?_⟩
  · filter_upwards [hu,h₁] with j hj h
    have he : Nonempty (GraphMatch b q v₁ j (α j) γ.toMeasure (u'.sample j)) := hj.symm ▸ h
    exact ⟨he.some.observation T (u'.positive hq' j)⟩
  · filter_upwards [hv,h₂] with j hj h
    have he : Nonempty (GraphMatch b q v₂ j (β j) γ.toMeasure (v'.sample j)) := hj.symm ▸ h
    exact ⟨he.some.observation T (v'.positive hq' j)⟩

end Ordered.ScaleEvolution
end
