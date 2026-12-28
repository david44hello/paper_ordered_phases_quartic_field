-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeanReferenceLattice
public import Ordered.Proofs.MeanReferenceLimit
public import Ordered.Proofs.Mean

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Ordered.Mean

open QuarticField
open scoped Classical


variable {p : Parameters} {K : Specification} {lo hi T : State} {s : ℕ} {w : Blocks}

/-- G Lemma 3.1, the upper bound and nonnegativity at zero field,
restricted to the sufficiently large dyadic sides required for G
Proposition 3.2. All probabilities in this hypothesis are finite-volume
Gibbs integrals. -/
def Goel31 (p : Parameters) : Prop :=
  ∀ᶠ s in atTop, (∃ j : ℕ, side s = 2 ^ j) → PairEstimate {p with field := 0} s

/-- Transfer the finite-volume estimate through Proposition 3.2 in the
form `Reference`. The bound is uniform in the test at fixed support. -/
theorem cubeSecondMoment_reference (hs : 2 < side s) (hp : PairEstimate p s)
    (hT : Reference p s T) : CubeSecondMoment T 1 := by
  obtain ⟨C,hC,hp⟩ := hp
  refine ⟨26 * C * (side s : ℝ)^5,by positivity,?_⟩
  intro f hf a _ ha
  exact secondMoment_limit hT.2 f (by positivity)
    (hp.mono fun _ hn => torus_secondMoment hs hC hn f hf ha)

/-- Choose one large reference chart and transfer its moment estimate by
the fixed-chart density comparison in G. This only needs the reference
existence and convergence already included in the Goel common laws. -/
theorem cubeSecondMoment_goel (pub : Goel p K lo hi) (h31 : Goel31 p)
    (P : State) (hp : DLR p K P) : CubeSecondMoment P 1 := by
  obtain ⟨s₀,href,_⟩ := pub.common
  obtain ⟨s₁,hpair⟩ := eventually_atTop.1 h31
  let U := Metric.ball (0 : Space) 2
  have hU : IsOpen U := Metric.isOpen_ball
  have hb : Bornology.IsBounded U := Metric.isBounded_ball
  obtain ⟨s,hs,hpow,hencl⟩ := encloses_large hb (max (max s₀ s₁) 1)
  have hs₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have hs₁ := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have hs' : 2 < side s := by unfold side; omega
  obtain ⟨T,hT⟩ := (href s hs₀ hpow).exists
  have hpair' : PairEstimate p s := by
    have h := hpair s hs₁ hpow
    rwa [show {p with field := 0} = p by rw [← pub.zeroField]] at h
  have hmoment := cubeSecondMoment_reference hs' hpair' hT
  obtain ⟨c,_,hdom⟩ := pub.comparison U hU hb s T hencl hT
  exact cube_of_marginal_le (U := U) (Metric.closedBall_subset_ball (by norm_num))
    (c := (c : ENNReal)) ENNReal.coe_ne_top (hdom P ((pub.box P).mpr hp)).1 hmoment

/-- Section 3 mean limit for the original `Blocks` interface. The only
extra G input beyond `Goel` is its finite-torus two-point bound. -/
theorem meanLimit_of_goel (pub : Goel p K lo hi) (h31 : Goel31 p)
    (hw : Rescaled w) : MeanLimit p K w :=
  meanLimit_of_cube hw one_pos fun P hp _ => cubeSecondMoment_goel pub h31 P hp

theorem meanLimit_dyadic_of_goel (pub : Goel p K lo hi) (h31 : Goel31 p)
    (f : Test) (hf : 0 < ∫ x, f x) :
    MeanLimit p K (dyadicBlocks f hf) :=
  meanLimit_of_goel pub h31 (rescaled_dyadicBlocks f hf)

end Ordered.Mean
end
