-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSlicesGraph

/-! The local rows of the line and of the cycle differ on the strips by a constant times the area. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Ordered.Profile.Built.SlicesFinal
open Collars Curvature Pressure Annular Thermal RingModes SlicesImages SlicesRing ScaleEvolution
open Charts.Latitude (spatial_pos)

variable {n : ℕ} {R b : ℝ} (P : Model n R (period R)) (g : Longitude.Grid (period R) R)
  [NeZero g.m] [NeZero g.N] (hN : 16 ≤ g.N) (hb1 : 1 ≤ period R)
include hN hb1

/-- The mass of the strips. -/
theorem strip_mass {ρ : ZMod g.N → ℝ} (hρM : ∑ u, g.e*ρ u ≤ strip b) :
    Scale.single (P.graph g).w (fun i => ρ (hour g (at' g i))) ≤ area R*strip b := by
  refine (single_index P g fun y => ρ (hour g y)).trans_le ?_
  have := time_mass P g hN hb1 (f := ρ) zero_le_one (fun u => by rw [one_mul]) hρM
  rwa [one_mul] at this

theorem strip_images (h16 : 16 ≤ period R) (hb : 0 < b) {ρ : ZMod g.N → ℝ} (hρ : ∀ u, 0 ≤ ρ u)
    (hρM : ∑ u, g.e*ρ u ≤ strip b) :
    Scale.single (P.graph g).w (fun i => ρ (hour g (at' g i))*
      (P.graph g).images (collect fun i => P.lineRows g (at' g i).2) i) ≤
      (envelope*strip b+96*inner b^3)*area R := by
  have hH := heatBound_pos
  have hB := spatial_pos
  have hS := squareRow_pos
  have hT := highRow_pos
  have hc := Model.imageCost_nonneg
  have hM : 0 < strip b := by unfold strip; positivity
  have hI : 8*heatBound+4 ≤ inner b := by unfold inner; nlinarith [mul_pos hB hM]
  have hE : 0 ≤ envelope := by unfold envelope; positivity
  have hA := area_nonneg R
  have hA' : area R = 4*Real.pi*R^2 := rfl
  have rad (k : ℕ) := Scale.radius_pos k
  let r (i : Fin (Model.Count n g)) := ρ (hour g (at' g i))
  have hrM : Scale.single (P.graph g).w r ≤ area R*strip b := strip_mass P g hN hb1 hρM
  let W₁ := windows P g hN hb1 hI
  let q (y z : Model.IndexAt n g) := ρ (hour g y)*|omitted P g y z-omitted P g y y|
  have hq (y z) : 0 ≤ q y z := mul_nonneg (hρ _) (abs_nonneg _)
  have hw (k : ℕ) : Scale.pair (P.graph g).w (fun i j => q (at' g i) (at' g j)*W₁.H k i j) ≤
      inner b*area R*Scale.radius k^3 := by
    have e : Scale.pair (P.graph g).w (fun i j => q (at' g i) (at' g j)*W₁.H k i j) =
        Scale.pair (P.volumeCell g) (fun y z => Windows.slice (P.time g) k y z*q y z) :=
      (pair_index P g fun y z => q y z*Windows.slice (P.time g) k y z).trans
        (Scale.pair_congr _ fun y z => mul_comm _ _)
    rw [e]
    refine (omitted_window P g hN hb1 h16 hρ hρM k).trans ?_
    rw [← hA']
    have : 252*Charts.Latitude.spatialConstant*strip b*(area R*Scale.radius k^3) ≤
        inner b*(area R*Scale.radius k^3) :=
      mul_le_mul_of_nonneg_right (by unfold inner; linarith) (by have := rad k; positivity)
    linarith
  have hcube := W₁.cube_cost (fun i j => hq (at' g i) (at' g j)) hw
  have e1 : Scale.pair (P.graph g).w (fun i j => q (at' g i) (at' g j)*|(P.graph g).C i j^3|) =
      Scale.single (P.volumeCell g) (fun y => ρ (hour g y)*Scale.single (P.volumeCell g)
        (fun z => cov P g y z^3*|omitted P g y z-omitted P g y y|)) := by
    have hC (y z) : 0 ≤ cov P g y z := by
      linarith [(omitted_range P g hb1 y z).1,P.wrap_nonneg g y z 0,
        show omitted P g y z = cov P g y z-P.wrap g y z 0 from rfl]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      ((pair_index P g fun y z => q y z*cov P g y z^3).trans ?_)
    · dsimp only
      rw [graph_cov P g hN hb1,abs_of_nonneg (pow_nonneg (hC _ _) 3)]
    · unfold Scale.pair Scale.single
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by unfold q; ring
  rw [e1] at hcube
  have hle : Scale.single (P.graph g).w (fun i => r i*
      (P.graph g).images (collect fun i => P.lineRows g (at' g i).2) i) ≤
      envelope*Scale.single (P.graph g).w r+4*Scale.single (P.volumeCell g) (fun y =>
        ρ (hour g y)*Scale.single (P.volumeCell g)
          (fun z => cov P g y z^3*|omitted P g y z-omitted P g y y|)) := by
    rw [← single_index P g fun y => ρ (hour g y)*Scale.single (P.volumeCell g)
          (fun z => cov P g y z^3*|omitted P g y z-omitted P g y y|)]
    unfold Scale.single
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := images_le P g hN hb1 h16 i
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (hρ (hour g (at' g i))))
      ((P.graph g).weight i)
    refine h1.trans_eq ?_
    unfold Scale.single
    ring
  refine hle.trans ?_
  have k1 := mul_le_mul_of_nonneg_left hrM hE
  linarith

end Ordered.Profile.Built.SlicesFinal
end
