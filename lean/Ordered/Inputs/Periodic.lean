-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TwoCopy
public import Ordered.Proofs.MeanReference
public import Ordered.Proofs.TwoCopyZhao

/-! The critical bare mass uses the infinite free susceptibility, and
the periodic counterterm in [Z] is evaluated at reference mass one. -/
@[expose] public section
open QuarticField
namespace Ordered

/-- [G] Lemma 3.1 and Section 7, and [Z] (3.1), (6.1), Proposition 5
hypotheses and Lemma 6. All bounds are on the full periodic lattice. -/
structure PeriodicInputs (p : Parameters) : Prop where
  pair : Mean.Goel31 p
  identification : TwoCopy.MassIdentification p
  lower : TwoCopy.Zhao31 p
  counterterm : TwoCopy.Zhao61 p
  separated : TwoCopy.ZhaoLemma6 p

end Ordered
