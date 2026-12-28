-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervals
public import Ordered.Proofs.MeridianProcessLoop

/-! Construct the ordinary process data with the same reflected speed
as the Fourier computation. All real rotations use the Brownian law. -/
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

theorem freeProcess (M : Mesh T.S) (W : Window) {b : ℝ} (hb : 0 < b) :
    M.FreeProcess W hb := by
  intro k _ n time label _
  obtain ⟨D,md,sd,bd,cd,nd,σ,hσ,s,v,B,h⟩ := T.oriented M W hb k n time label
  refine ⟨D,md,sd,bd,cd,nd,σ,hσ,s,v,B,fun r => ?_⟩
  obtain ⟨x,hx,he⟩ := h r
  exact ⟨_,inferInstance,Ordered.RingModes.Noise.law,inferInstance,x,hx,he⟩

variable {R : ℝ} {D : Traces} {C : Couplings R} (Y : C.Data T.S)

def processLoop (hR : P.radius = R) (svd : RealSVD OU.μ)
    (hp : T.Partitions Y D (hR ▸ P.positive)) : ProcessLoop R D :=
  let L := T.fromPartitions Y hR svd hp
  { Ω := OU.State
    μ := OU.μ
    ι := Label E
    E := E
    P := P
    radius := hR
    S := T.S
    e := e
    hr := T.realizes
    energy := Y.V
    U := T.U Y
    diag := L.diag
    split := L.split
    segments := L.segments
    process := fun _ _ _ _ _ _ W => T.freeProcess _ W _
    converge := fun _ _ _ h _ => T.converge Y h
    left := L.left
    right := L.right
    left_kernel := L.left_kernel
    right_kernel := L.right_kernel
    sew := L.sew }

end OU.Transform
end Ordered.MeridianApprox.FreeIntervals
end
