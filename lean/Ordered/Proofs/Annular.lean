-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Conclusions
public import Ordered.Proofs.WeakSlabs

/-! Matched limits and transfers. The chain data need only be available
for fixed cylinder tests on finitely many slabs, at sufficiently high ring
count. The ring law and limiting bulk law are chosen before the tests. -/
@[expose] public section
open MeasureTheory QuarticField Filter Set
namespace Ordered
open WeakSlabs

def Rings (P : State) (c b : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ v : E, ∀ a : Motion.Axes v, ∀ x : E, ‖x‖ ≤ R →
    ∃ (r : ℕ → RingLaw) (Q : State),
      Dominated P Q x R c ∧ WeakLists r Q (annulus x R) ∧ Transfer r x a.rotation R b

variable {p : Parameters} {K : Specification} {lo hi : State} {c b : ℝ}

theorem Rings.chains (hr : Rings hi c b) : PhysicalChains hi c b := by
  filter_upwards [hr,eventually_gt_atTop (0:ℝ)] with R h hR
  intro v a x hx
  obtain ⟨r,Q,hQ,hweak,hT⟩ := h v a x hx
  exact ⟨Q,hQ,hweak.approximations hR hT⟩

/-- Derivative and total variation estimates at all real masses given the
finite transfer representation and the common limit of the two charts. -/
theorem finite_ball_from_rings (pub : Goel p K lo hi)
    (surface : Surface.Inputs p) (tori : TorusInputs p) (pw : PeroniWeber p)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hr : Rings hi c b) : Quantitative p K :=
  translation_stability pub surface tori pw hc hb hr.chains

/-- Subcritical classification given the same finite transfer representation
and the common limit of the two charts. -/
theorem classification_from_rings (pub : Goel p K lo hi)
    (surface : Surface.Inputs p) (tori : TorusInputs p) (pw : PeroniWeber p)
    (hsub : p.mass < criticalMass p) (z : PeriodicInputs p)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hr : Rings hi c b) : Classification p K lo hi :=
  phase_classification pub surface tori pw hsub z hc hb hr.chains

end Ordered
