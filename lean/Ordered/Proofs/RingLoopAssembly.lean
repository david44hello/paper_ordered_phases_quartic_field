-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopPaths
public import Ordered.Proofs.RingLoopSVD

/-! Sections 22–23. The operators and the inserted paths of the actual ring
model. No process, trace identity or path law is left as a hypothesis. -/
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

/-- The transfer of the ring model with its two traces and its path law. -/
theorem exists_loop (hR : 0 < R) :
    ∃ M : ProcessLoop R (D i), ∀ n : ℕ, 0 < n →
      CylinderData.PathsAt A a c cells hc i (M.input.annulus hR) M.rotation n := by
  letI := rank_ne (A.fixed i).rings
  obtain ⟨T,hT⟩ := exists_transform (A.fixed i)
  obtain ⟨Y,hY⟩ := exists_data (A.fixed i) hc hT (couplings A)
  have hp := partitions A i hT Y hY hc
  exact ⟨T.processLoop Y rfl real_svd_ou hp,fun n hn =>
    paths A a c cells hc i Y hY real_svd_ou hp hR hn⟩

end Ordered.RingLoop
end
