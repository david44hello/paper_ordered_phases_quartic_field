-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsTraces
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# Ordinary Gaussian intervals, §§22–23

The entry point `OU.Transform.traceInput` returns `Pressure.LoopInput`
on the countable product Gaussian slice using its own reflected bridge
traces. For independently named traces use `OU.Transform.fromPartitions`.
`OU.Transform.pressureInput` accepts arbitrary regular slice profiles.

* `OU.line` constructs the stationary path from one Brownian source and
  the static Mehler formula. `OU.Transform` states the standard isometry
  facts used for the spatial Fourier basis. The construction of the smears,
  the three covariance matrices and the angular tests is internal.
* `Couplings.Data` uses four fixed cutoffs. `Cutoff.energy` takes the
  measurable version on the positive half. `Couplings.Data.physical`
  identifies the prescribed coefficients at each time of the outward arc.
  `Couplings.Data.transfer` identifies other versions of the same limit.
* `Flow.convergence`, `Flow.split`, `Flow.reverse`, `Flow.trace_convergence`
  and `Flow.strong` work independently of the rotation argument.
* `Flow.Regular.segments_limit` proves the frozen approximation.
  `Flow.scale` supplies the power traces at arbitrary positive lengths
  from one reference length. `System.sew` constructs the collar tensors
  using the general singular-system input `RealSVD`.
* `Flow.reflected_eq` uses the conditional distribution of the two real
  weights given the endpoints. Identifying this bridge integral with
  the externally prescribed periodic scalar is the role of `Partitions`.

## Orientation at the reflected pair

For the stated Fourier convention the positive coordinates are θ−a,
φ−b. Reflecting the first reading gives −θ−a, so the even cross kernel
is evaluated at θ+φ+(a−b). The reflected speed in Mesh.FreeProcess implements this sign.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals

end Ordered.MeridianApprox.FreeIntervals
end
