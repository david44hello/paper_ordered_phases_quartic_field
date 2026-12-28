-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkProjective
public import Ordered.Proofs.BulkAction
public import Ordered.Proofs.TransportSobolev

/-! Section 17, Lemma match:bulk.

* `match_bulk` treats every DLR state under covariance. For the upper
  Gibbs state `match_bulk_high` uses just [G] and the two Surface inputs.
* `of_common_limits` constructs a single Sobolev field law for the graph
  and ring limits and gives domination on precisely that annular law.
* `of_cubic` reduces the graph estimate to free data on the actual
  quartic models with (match:cubic) remainders. `CubicFamily.placed_eval`
  identifies the finite smear tests with normalized Wick-action integrals.
* `physical_chains` uses the existing WeakSlabs transfer theorem.

The construction of the underlying chart geometry, its free heat estimates
and convergence of finite lists in the two graph families are separate
inputs. All mesh errors are removed at fixed R and fixed torus side.
-/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

variable {p : Parameters} {K : Specification} {lo hi : State}

/-- Input supplied by matching the physical chart. All finite lists of
smears of the centered graph converge to those of Q in centered coordinates.
The moment bound is only needed for the cut sites at this fixed R. -/
def ChartLimit (p : Parameters) (Q : State) (c : E) (R : ℝ) : Prop :=
  ∃ a : Sequence p R, a.Moments ∧ a.Matches (place Q (-c))

/-- Uniform bulk domination for the upper state, with Q already in its
placed coordinates. No covariance input beyond [G] is needed here. -/
theorem high_of_moments (pub : Goel p K lo hi) (inputs : Surface.Inputs p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ (c : E) (Q : State),
      ChartLimit p Q c R → Dominated hi Q c R B := by
  obtain ⟨B,hB,h⟩ := uniform_moments pub inputs
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with R hR
  rintro c Q ⟨a,hm,hq⟩
  have he := place_bound c ((hR a hm _ hq).2 hi pub.endpoints.2.1)
  rwa [place_hi pub,place_cancel] at he

/-- A Sobolev realization on every smear of the observation annulus.
Only this marginal is specified, so coordinates elsewhere may be padded. -/
def Realized (Q : State) (c : E) (R : ℝ) : Prop :=
  ∃ S, FieldLaw S ∧ marginal S (annulus c R) = marginal Q (annulus c R)

theorem all_of_moments (pub : Goel p K lo hi) (inputs : Surface.Inputs p)
    (cov : Covariant p K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ (c : E) (Q : State), ChartLimit p Q c R →
      Realized Q c R ∧ ∀ P, DLR p K P → Dominated P Q c R B := by
  obtain ⟨B,hB,h⟩ := uniform_moments pub inputs
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with R hR
  rintro c Q ⟨a,hm,hq⟩
  obtain ⟨⟨S,hS,he⟩,hd⟩ := hR a hm _ hq
  refine ⟨⟨place S c, Transport.fieldLaw_act _ _ hS, ?_⟩,fun P hp => ?_⟩
  · simpa only [place_cancel] using place_marginal c he
  · simpa only [place_cancel] using place_dlr cov c hp hd

open WeakSlabs

/-- The concrete graph approximation needed at a fixed placement. -/
def Matched (p : Parameters) (Q : State) (c : E) (R : ℝ) : Prop :=
  ∃ a : Sequence p R, a.Diagonal ∧ WeakLists (a.placed c) Q (annulus c R)

theorem Matched.chart {Q : State} {c : E} {R : ℝ} (h : Matched p Q c R) :
    ChartLimit p Q c R := by
  obtain ⟨a,hd,hq⟩ := h
  exact ⟨a,a.moments_of_diagonal hd,a.matches_of_placed hq⟩

/-- Lemma match:bulk. The same B and lower radius cutoff work for
all Gibbs solutions, all translations and all matching sequences. -/
theorem match_bulk (pub : Goel p K lo hi) (inputs : Surface.Inputs p)
    (cov : Covariant p K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ (c : E) (Q : State), Matched p Q c R →
      Realized Q c R ∧ ∀ P, DLR p K P → Dominated P Q c R B := by
  obtain ⟨B,hB,h⟩ := all_of_moments pub inputs cov
  exact ⟨B,hB,h.mono fun R hR c Q hQ => hR c Q hQ.chart⟩

/-- In the application to the upper Gibbs state we need no covariance
input beyond its translation invariance in [G]. -/
theorem match_bulk_high (pub : Goel p K lo hi) (inputs : Surface.Inputs p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ (c : E) (Q : State),
      Matched p Q c R → Realized Q c R ∧ Dominated hi Q c R B := by
  obtain ⟨B,hB,h⟩ := uniform_moments pub inputs
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with R hR
  intro c Q hQ
  obtain ⟨a,hm,hq⟩ := hQ.chart
  obtain ⟨⟨S,hS,he⟩,hd⟩ := hR a hm _ hq
  refine ⟨⟨place S c,Transport.fieldLaw_act _ _ hS,?_⟩,?_⟩
  · simpa only [place_cancel] using place_marginal c he
  · simpa only [place_hi pub,place_cancel] using place_bound c (hd hi pub.endpoints.2.1)

/-- Start with just the limiting laws of finite lists, then realize them
on a Sobolev field. The very same field law works for the ring limit. -/
theorem of_common_limits (pub : Goel p K lo hi) (inputs : Surface.Inputs p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ (c : E) (a : Sequence p R) (r : ℕ → RingLaw),
      a.Diagonal → CommonLimits (a.placed c) r (annulus c R) →
      ∃ Q, FieldLaw Q ∧ WeakLists (a.placed c) Q (annulus c R) ∧
        WeakLists r Q (annulus c R) ∧ Dominated hi Q c R B := by
  obtain ⟨B,hB,h⟩ := match_bulk_high pub inputs
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with R hR
  intro c a r hd hm
  obtain ⟨P,hg,hr⟩ := hm.state
  obtain ⟨⟨Q,hq,he⟩,hp⟩ := hR c P ⟨a,hd,hg⟩
  refine ⟨Q,hq,weak_of_marginal hg he,weak_of_marginal hr he,?_⟩
  rw [Dominated,he]
  exact hp

/-- The same common limit works for every locally normal Gibbs solution.
The field realization need not depend on the choice of Gibbs solution. -/
theorem of_common_limits_all (pub : Goel p K lo hi) (inputs : Surface.Inputs p)
    (cov : Covariant p K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ (c : E) (a : Sequence p R) (r : ℕ → RingLaw),
      a.Diagonal → CommonLimits (a.placed c) r (annulus c R) →
      ∃ Q, FieldLaw Q ∧ WeakLists (a.placed c) Q (annulus c R) ∧
        WeakLists r Q (annulus c R) ∧ ∀ P, DLR p K P → Dominated P Q c R B := by
  obtain ⟨B,hB,h⟩ := match_bulk pub inputs cov
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with R hR
  intro c a r hd hm
  obtain ⟨S,hg,hr⟩ := hm.state
  obtain ⟨⟨Q,hq,he⟩,hs⟩ := hR c S ⟨a,hd,hg⟩
  refine ⟨Q,hq,weak_of_marginal hg he,weak_of_marginal hr he,fun P hp => ?_⟩
  rw [Dominated,he]
  exact hs P hp

/-- Application to the placed chains of Section 24. The only further
ring input is the transfer statement of WeakSlabs. -/
theorem physical_chains (pub : Goel p K lo hi) (inputs : Surface.Inputs p) {d : ℝ}
    (h : ∀ᶠ R : ℝ in atTop, ∀ v : E, ∀ u : Motion.Axes v, ∀ c : E, ‖c‖ ≤ R →
      ∃ (a : Sequence p R) (r : ℕ → RingLaw), a.Diagonal ∧
        CommonLimits (a.placed c) r (annulus c R) ∧ Transfer r c u.rotation R d) :
    ∃ B : ℝ, 0 ≤ B ∧ PhysicalChains hi B d := by
  obtain ⟨B,hB,hb⟩ := of_common_limits pub inputs
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,h,eventually_gt_atTop (0:ℝ)] with R hR hr hpos
  intro v u c hc
  obtain ⟨a,r,hd,hm,ht⟩ := hr v u c hc
  obtain ⟨Q,_,_,hq,hdom⟩ := hR c a r hd hm
  exact ⟨Q,hdom,hq.approximations hpos ht⟩


/-- Concrete data version of Sequence, before forgetting the cell
volumes, resolvents and quartic remainders. -/
structure CubicFamily (p : Parameters) (R : ℝ) where
  index : ℕ → ℕ
  fine : Tendsto index atTop atTop
  sites : ℕ → Finset Site
  window : ∀ᶠ j in atTop, Window (index j) R (sites j)
  I : ℕ → Type
  [finite : ∀ j, Fintype (I j)]
  J : ∀ j, I j → I j → ℝ
  ref : ∀ j, Scale.Graph (I j)
  model : ∀ j, Cubic p (index j) (sites j) (J j) (ref j)

attribute [instance] CubicFamily.finite

namespace CubicFamily
variable {R : ℝ} (a : CubicFamily p R)

def sequence : Sequence p R where
  index := a.index
  fine := a.fine
  sites := a.sites
  window := a.window
  graph j := (a.model j).graph

/-- At fixed R the minimum cell volume is comparable from below to h³,
and the physical couplings have a uniform positive lower bound. -/
def FreeData : Prop :=
  ∃ d v z : ℝ, 1 ≤ v ∧ 0 < z ∧ ∀ᶠ j in atTop,
    Nonempty ((a.ref j).HeatBlocks d) ∧
    Pair.Resolvent (a.J j) (a.ref j).w (a.ref j).C ∧
    (∀ i, mesh (a.index j) ^ 3 ≤ v * (a.ref j).w i) ∧
    ∀ i, 1 ≤ z * (a.ref j).lam i

theorem diagonal (h : a.FreeData) : a.sequence.Diagonal := by
  obtain ⟨d,v,z,hv,hz,hj⟩ := h
  refine a.sequence.diagonal_of_scale (d := d) hv hz ?_
  filter_upwards [hj] with j h
  obtain ⟨⟨heat⟩,free,cells,lower⟩ := h
  exact ⟨(a.model j).data heat free cells lower⟩

/-- Smear in graph volume with a physical test f. Only the chart
coordinates are used, so no extension of f to the second arc occurs. -/
def smear (c : E) (j : ℕ) (x : a.I j → ℝ) (f : Test) :=
  ∑ i : ↥(a.sites j), (a.ref j).w ((a.model j).grid.node i.val) *
    f (point (a.index j) i.val + coord c) * x ((a.model j).grid.node i.val)

/-- Direct identification of the finite-list tests appearing in
CommonLimits with the normalized integrals of the actual action. -/
theorem placed_eval (c : E) (j : ℕ) {ι : Type} (f : ι → ↥(regionTests (annulus c R)))
    (u : (ι → ℝ) → ℝ) :
    (a.sequence.placed c j).eval (fun X => u (fun i => X (f i).val)) =
      (∫ x, actionWeight (a.J j) (a.ref j) x * u (fun i => a.smear c j x (f i).val)) /
        (∫ x, actionWeight (a.J j) (a.ref j) x) := by
  rw [← (a.model j).integral (fun x => u (fun i => a.smear c j x (f i).val))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact congrArg u (funext fun i => (a.model j).volume_eval c x (f i).val)

end CubicFamily

/-- Version for a family of cubic graphs with the bare coefficients
of (match:cubic). All graph estimates are on the free model. -/
theorem of_cubic (pub : Goel p K lo hi) (inputs : Surface.Inputs p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ R : ℝ in atTop, ∀ (c : E) (a : CubicFamily p R) (r : ℕ → RingLaw),
      a.FreeData → CommonLimits (a.sequence.placed c) r (annulus c R) →
      ∃ Q, FieldLaw Q ∧ WeakLists (a.sequence.placed c) Q (annulus c R) ∧
        WeakLists r Q (annulus c R) ∧ Dominated hi Q c R B := by
  obtain ⟨B,hB,h⟩ := of_common_limits pub inputs
  exact ⟨B,hB,h.mono fun _ hR c a r ha => hR c a.sequence r (a.diagonal ha)⟩

end Ordered.Bulk
end
