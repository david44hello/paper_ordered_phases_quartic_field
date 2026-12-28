-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Inputs.Periodic
public import Ordered.Proofs.Surface
public import Ordered.Proofs.Invariant
public import Ordered.Proofs.Results
public import Ordered.Proofs.TwoCopy

/-! The two results share the same remaining annular construction. The
periodic and ergodic steps are applied to precisely the same smooth profile. -/
@[expose] public section
open QuarticField Filter Set
namespace Ordered
variable {p : Parameters} {K : Specification} {lo hi : State}

theorem upper_of_surface (pub : Goel p K lo hi) (h : Surface.Inputs p) :
    TwoCopy.Surface p K := by
  obtain ⟨a,ha,hs⟩ := h.surface (K := K) (fun P => (pub.box P).mpr)
  obtain ⟨L,hL⟩ := eventually_atTop.mp hs
  exact TwoCopy.Surface.of_side ha L fun s hs T ht P hp =>
    (hL _ hs s rfl T ht P hp).2

theorem shape_compatible (w : TwoCopy.Profile) : Mean.Rescaled w.blocks := by
  intro n x
  change TwoCopy.dilate w.test n x =
    (Mean.R n ^ 3)⁻¹ * TwoCopy.dilate w.test 0 ((Mean.R n)⁻¹ • x)
  simp [TwoCopy.dilate_apply,TwoCopy.width,Mean.R]

theorem block_data (pub : Goel p K lo hi) (surface : Surface.Inputs p)
    (hsub : p.mass < criticalMass p) (z : PeriodicInputs p) :
    ∃ w, PeriodicBound p K w ∧ MeanLimit p K w := by
  obtain ⟨w⟩ := TwoCopy.profile_exists
  exact ⟨w.blocks,
    TwoCopy.periodicBound_of_published pub hsub z.identification z.lower z.counterterm
      z.separated (upper_of_surface pub surface) w,
    Mean.meanLimit_of_goel pub z.pair (shape_compatible w)⟩

/-- Theorem 25.1 conditional on the matched annulus construction. -/
theorem translation_stability {c d : ℝ} (pub : Goel p K lo hi)
    (surface : Surface.Inputs p) (tori : TorusInputs p) (pw : PeroniWeber p)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (chains : PhysicalChains hi c d) : Quantitative p K := by
  obtain ⟨_,hb,hs⟩ := surface.lower pub
  exact theorem_25_1 pub surface.lattice tori pw hb hc hd hs chains

/-- Theorem 1.1 conditional on exactly the same annulus construction.
The subcriticality assumption is used for the two-copy input and uniqueness. -/
theorem phase_classification {c d : ℝ} (pub : Goel p K lo hi)
    (surface : Surface.Inputs p) (tori : TorusInputs p) (pw : PeroniWeber p)
    (hsub : p.mass < criticalMass p) (z : PeriodicInputs p)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (chains : PhysicalChains hi c d) : Classification p K lo hi := by
  obtain ⟨w,hm,hl⟩ := block_data pub surface hsub z
  exact classification_of_limits pub hsub (euclidean_covariance pub tori pw) hm hl
    (translation_stability pub surface tori pw hc hd chains)

end Ordered
