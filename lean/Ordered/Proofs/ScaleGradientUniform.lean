-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleIncGaussian
public import Ordered.Proofs.ScaleThirdEstimate

/-! All three scale gradient estimates for a concrete graph. The common constant depends only on the reference bounds. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Concrete
variable (B : Concrete I d q)

def polynomialCost (d : ℝ) :=
  max (Polynomial.localC d) (max (Site.boundR d) (Site.costS d (IncGaussian.K d)))

theorem third (he : HeatEquation B.heat) :
    B.Third (Site.costS d (IncGaussian.K d)) :=
  Site.third_input B he (IncGaussian.K_nonneg d) (fun _ _ hs ht =>
    IncGaussian.bound B he hs ht)

theorem polynomial (he : HeatEquation B.heat) : B.PolynomialBounds (polynomialCost d) :=
  B.first (B.higher he (B.third he))

theorem gradients (he : HeatEquation B.heat) :
    B.Gradients (polynomialCost d) (Smoothing.smoothingCost d) :=
  ⟨B.polynomial he,Smoothing.constant_nonneg B.a.heat.sizes.nonneg
    (regular B.path B.a.heat rfl rfl).nonneg,fun _ ht => Smoothing.graph B he ht⟩

end Concrete

end Ordered.ScaleEvolution
end
