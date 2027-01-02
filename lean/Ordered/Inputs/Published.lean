-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Definitions
public import QuarticField.Orthants
public import QuarticField.Convexity

/-! The specification and endpoints at zero field. The mass parameter is unrestricted
except for the explicit subcritical alternative. -/
@[expose] public section
noncomputable section
open QuarticField MeasureTheory Set
namespace Ordered


theorem convex_of_trace {p : Parameters} {K : Specification}
    (hc : CommonTraceLaws p K) (hex : ∃ P, BoxLimit p P) (hd : UniformDensities p) :
    GibbsConvex p K := by
  obtain ⟨_, _, htr⟩ := hc
  intro P Q hp hq t ht
  obtain ⟨R, h⟩ := Mix.exists_state P Q ht
  have hr := h.normal ht hp.1 hq.1 hd hex
  refine ⟨R, ⟨hr, ?_⟩, h⟩
  intro D
  exact h.conditional (hp.2 D) (hq.2 D) ((htr D).1.2.1 R (Or.inr hr)).2


end Ordered
end
