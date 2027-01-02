-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionBounds

/-! Import this module for the stopped comparison. Scale.lean imports
ScaleEvolution.lean for the generator and propagation, so this constructor
must be downstream of both. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {q : ℝ}

namespace Scheme
attribute [local instance] Scheme.freeProb Scheme.standardProb

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (S : Scheme E H I Ω q)

variable [CompleteSpace H] {N : Noise I → ℝ} {b c h m n : ℝ}

/-- Build the model on the free path space. Required moments concern
only the original terminal tilt and the unshifted Gaussian increments. -/
def stopped (e : S.Estimates N b c h)
    (ht : BlockMoment S.trueLaw q m (S.X.size S.J))
    (hn : BlockMoment S.free q n S.freeNoise) :
    StoppedModel q m n (4 * (b*c)^2) (h * (17*c)) S.F S.L where
  Path := Ω
  E := E
  H := H
  free := S.free
  μ := S.trueLaw
  ν := S.trialLaw
  trueProb := S.true_probability
  trialProb := (S.law e.bound).1
  data := S.data
  J := S.J
  X := S.X.X
  N := S.N
  decreasing := S.decreasing
  size := rfl
  trueMoment := ht
  noiseMoment := S.noise_moment e.bound hn
  sde := (S.sde e.bound).mono fun _ hx => ⟨_,hx⟩
  measD := S.X.measD S.J S.pos S.continuous
  measG := S.X.measG S.J (S.X.measD S.J S.pos S.continuous)
  change := S.change e.bound
  error := e.error

end Scheme

end Ordered.ScaleEvolution
end
