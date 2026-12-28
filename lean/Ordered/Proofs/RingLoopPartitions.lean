-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderPaths
public import Ordered.Proofs.RingLoopWeight
public import Ordered.Proofs.RingLoopPartitionsTraces

/-! Section 23. The two bridge partition integrals of the constructed transfer
are the physical traces of the ring model. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set QuarticField
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate Real
namespace Ordered.RingLoop
open MeridianApprox MeridianApprox.FreeIntervals MeridianDensity.Rings
open RingModes Longitude Pressure

variable {R b lam mu : ℝ} {v : E} {B : Profile.Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam} {cylinder : Profile.Cylinder R}
    (A : Profile.Annular.Data B L hl R b D cylinder) (a : Motion.Axes v) (c : E)
    (cells : ∀ i, Latitude.Regular (A.count i)) (hc : Longitude.GaussianSites.DegreeFour) (i : ℕ)

/-- The two finite parts of the cylinder at the dilation a. -/
def couplings (A : Profile.Annular.Data B L hl R b D cylinder) : Couplings R where
  lam := lam
  positive := hl
  mass := mu
  B x := A.kernel.K.BR1 + (1-x)/(4*π)
  J x := A.kernel.K.JR1 - Real.log x/(16*π^2)
  hB := by fun_prop
  hJ := continuousOn_const.sub ((Real.continuousOn_log.mono fun x (hx : x ∈ Icc (1:ℝ) 5) =>
    (zero_lt_one.trans_le hx.1).ne').div_const _)

theorem couplings_quadratic (x : ℝ) :
    (couplings A).quadratic x = Profile.Annular.d A.kernel lam mu x / 2 := rfl

theorem partitions {T : Transform (A.fixed i)} (hT : Physical (A.fixed i) T)
    (Y : letI := rank_ne (A.fixed i).rings; (couplings A).Data T.S)
    (hY : Sharp (A.fixed i) Y) (hc : Longitude.GaussianSites.DegreeFour) :
    letI := rank_ne (A.fixed i).rings
    T.Partitions Y (D i) (A.fixed i).pos :=
  identified_partitions A.kernel (A.two i) hl rfl (couplings_quadratic A) (A.traces i) Y hY _

end Ordered.RingLoop
end
