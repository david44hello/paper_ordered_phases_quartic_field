-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsBridge
public import Ordered.Proofs.FreeIntervalsReverse

/-! §§22–23. Concrete heat gain and main adapter, in terms of the
ordinary reflected bridge partition integrals. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals

open MeridianDensity SlabTransfer MeridianDensity.Rings Pressure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NeZero (Module.finrank ℂ E)] {P : Rings E}
  {e : OrthonormalBasis (Index E) ℂ E}

namespace OU.Transform

variable (T : Transform P e)

def heatExponent (d : ℝ) := ENNReal.ofReal (2 + (1-Real.exp (-d))/2)

theorem heat_power {d : ℝ} (hd : 0 < d) :
    (T.S.kernel d hd).p = heatExponent d := rfl

theorem heat_gain {d : ℝ} (hd : 0 < d) : 2 < heatExponent d ∧ heatExponent d ≠ ∞ := by
  have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  simpa only [heatExponent,ENNReal.ofReal_ofNat] using
    (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 2 + (1-Real.exp (-d))/2)).mpr
      (by linarith : (2:ℝ) < 2 + (1-Real.exp (-d))/2)

def smoothing {d : ℝ} (hd : 0 < d) :
    letI : Fact (1 ≤ heatExponent d) := ⟨one_le_two.trans (heat_gain hd).1.le⟩
    Smoothing (untwisted P T.J hd) (heatExponent d) := (T.S.kernel d hd).gain.smoothing

theorem heat_mem {d : ℝ} (hd : 0 < d) (u : H OU.μ) :
    MemLp (untwisted P T.J hd u) (heatExponent d) OU.μ := by
  have : Fact (1 ≤ heatExponent d) := ⟨one_le_two.trans (heat_gain hd).1.le⟩
  exact (Lp.memLp ((T.smoothing hd).lift u)).ae_eq ((T.smoothing hd).ae u)

variable {R : ℝ} {D : Traces} {C : Couplings R} (Y : C.Data T.S)

/-- Only identification of the two reflected ordinary partition
integrals with the externally named physical integrals remains here. -/
structure Partitions (T : Transform P e) (Y : C.Data T.S) (D : Traces) (hR : 0 < R) : Prop where
  rising : T.F.reflectedPartition (Y.mixture.regular T.F).profile (halfTime_pos hR) = D.loop
  constant : ∀ a ∈ Icc 0 (halfTime R),
    T.F.reflectedPartition ((Y.mixture.regular T.F).frozen a)
      (half_pos (halfTime_pos hR)) = D.short (rise R a)

/-- Physical input for §23 with no hypotheses on any interacting operator. -/
def fromPartitions (hR : P.radius = R) (svd : RealSVD OU.μ)
    (hp : T.Partitions Y D (hR ▸ P.positive)) : LoopInput (H OU.μ) R D (rotateOp T.J) :=
  T.physical Y hR svd
    ((Y.mixture.regular T.F).of_partitions _ hp.rising hp.constant)

theorem transfer_eq (hR : P.radius = R) (svd : RealSVD OU.μ)
    (hp : T.Partitions Y D (hR ▸ P.positive)) :
    (T.fromPartitions Y hR svd hp).U = T.U Y := rfl

end OU.Transform

end Ordered.MeridianApprox.FreeIntervals
end
