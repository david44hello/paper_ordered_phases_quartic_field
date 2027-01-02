-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlow
public import Ordered.Proofs.ProfileBuiltWeightRing
public import Ordered.Proofs.ProfileBuiltSlicesRing

/-! The dyadic heat windows on the vertices of the ring graph, and its local rows in terms of the images. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Ordered.Profile.Built.SlicesFinal
open Collars Curvature Pressure Annular Thermal RingModes SlicesImages SlicesRing ScaleEvolution
open Charts.Latitude (spatial_pos)

variable {n : ℕ} {R lam mu b : ℝ}

/-- Constants of the estimate, from the couplings and the width of the strips. -/
def swing (lam b : ℝ) := lam*(68+36/b)
def slope (lam b : ℝ) := lam*(1+4/b)
def strip (b : ℝ) := 12*b+3
def inner (b : ℝ) := 8*heatBound+4+252*Charts.Latitude.spatialConstant*strip b
def envelope := Model.imageCost+Model.imageCost^2+3*Model.imageCost*squareRow+
  16*Model.imageCost^2*squareRow+2*Model.imageCost*(3*(squareRow+highRow)*highRow)
def total (lam mu b : ℝ) := 1+5*lam+residualBound lam mu FiniteParts.Flux.Homogeneous.fp+(8*heatBound+4)+
  32*slope lam b*swing lam b+18*swing lam b+18*slope lam b+
  (400*heatBound*lam*strip b+18*squareRow*swing lam b)+Model.imageCost+
  3*Model.imageCost*squareRow+strip b+(envelope*strip b+96*inner b^3)

section Sums
variable (P : Model n R (period R)) (g : Longitude.Grid (period R) R)

/-- Native label of a vertex. -/
abbrev at' (i : Fin (Model.Count n g)) := (Model.index n g).symm i

theorem single_index (f : Model.IndexAt n g → ℝ) :
    Scale.single (P.graph g).w (fun i => f (at' g i)) = Scale.single (P.volumeCell g) f :=
  (Model.index n g).symm.sum_comp fun x => P.volumeCell g x*f x

theorem pair_index (f : Model.IndexAt n g → Model.IndexAt n g → ℝ) :
    Scale.pair (P.graph g).w (fun i j => f (at' g i) (at' g j)) = Scale.pair (P.volumeCell g) f := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((Model.index n g).symm.sum_comp fun x => ∑ y, P.volumeCell g x*P.volumeCell g y*f x y)
  exact (Model.index n g).symm.sum_comp fun y => P.volumeCell g (at' g i)*P.volumeCell g y*f (at' g i) y

end Sums

section Build
variable (P : Model n R (period R)) (g : Longitude.Grid (period R) R) [NeZero g.m] [NeZero g.N]
  (hN : 16 ≤ g.N) (hb1 : 1 ≤ period R)

/-- The windows with any constant above the heat bound. -/
def windows {d : ℝ} (hd : 8*heatBound+4 ≤ d) : (P.graph g).Windows d where
  H k i j := Windows.slice (P.time g) k (at' g i) (at' g j)
  coef := by have := heatBound_pos; linarith
  positive k i j := Windows.nonneg (ring_heat P g hN hb1) k _ _
  sym k i j := Windows.symm (ring_heat P g hN hb1) k _ _
  sum i j := by
    have h := WeightRing.compact_free P g (by omega) hb1 (at' g i) (at' g j)
    change HasSum _ (P.compactCov g (at' g i) (at' g j))
    rw [h]
    exact Windows.series (ring_heat P g hN hb1) _ _
  sup k i j := by
    have := heatBound_pos
    refine (Windows.sup (ring_heat P g hN hb1) k _ _).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (Scale.radius_pos k).le
  row k i := by
    have := heatBound_pos
    refine ((single_index P g fun y => Windows.slice (P.time g) k (at' g i) y).trans_le
      (Windows.row (ring_heat P g hN hb1) k _)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

include hN hb1

theorem graph_cov (i j : Fin (Model.Count n g)) : (P.graph g).C i j = cov P g (at' g i) (at' g j) :=
  WeightRing.compact_free P g (by omega) hb1 _ _
theorem delta_eq (i : Fin (Model.Count n g)) :
    (P.graph g).delta (collect fun i => P.lineRows g (at' g i).2) i = omitted P g (at' g i) (at' g i) := by
  change (P.graph g).C i i-(P.S g).v (at' g i).2 = _
  rw [graph_cov P g hN hb1,P.variance_wrap]
  rfl

omit hN hb1 [NeZero g.m] in
theorem cube_eq (i : Fin (Model.Count n g)) :
    (collect fun i => P.lineRows g (at' g i).2).j i =
      ∑ j, P.volumeCell g j*∑' m, P.wrap g (at' g i) j m^3 := P.line_row g (at' g i)

theorem rows_cube (i : Fin (Model.Count n g)) : (P.graph g).rows.j i =
    ∑ j, P.volumeCell g j*cov P g (at' g i) j^3 := by
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_ :
    (∑ j, (P.graph g).w j*(1*(P.graph g).C i j^3)) = Scale.single (P.graph g).w _)
    (single_index P g fun y => cov P g (at' g i) y^3)
  rw [graph_cov P g hN hb1,one_mul]

theorem rows_fourth (i : Fin (Model.Count n g)) : (P.graph g).rows.h i =
    ∑ j, P.volumeCell g j*cov P g (at' g i) j^4 := by
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_ :
    (∑ j, (P.graph g).w j*(P.graph g).C i j^4) = Scale.single (P.graph g).w _)
    (single_index P g fun y => cov P g (at' g i) y^4)
  rw [graph_cov P g hN hb1]

theorem rows_triangle (i : Fin (Model.Count n g)) : (P.graph g).rows.tri i =
    ∑ j, ∑ l, P.volumeCell g j*P.volumeCell g l*Scale.triangle (cov P g) (at' g i) j l := by
  refine Eq.trans ?_ (pair_index P g fun y z => Scale.triangle (cov P g) (at' g i) y z)
  change (∑ j, ∑ l, (P.graph g).w j*(P.graph g).w l*Scale.triangle (P.graph g).C i j l) = _
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  unfold Scale.triangle
  rw [graph_cov P g hN hb1,graph_cov P g hN hb1,graph_cov P g hN hb1]

/-- All local rows of the line and of the cycle at one vertex. -/
theorem images_le (h16 : 16 ≤ period R) (i : Fin (Model.Count n g)) :
    (P.graph g).images (collect fun i => P.lineRows g (at' g i).2) i ≤ envelope+
      4*Scale.single (P.volumeCell g) (fun y => cov P g (at' g i) y^3*
        |omitted P g (at' g i) y-omitted P g (at' g i) (at' g i)|) := by
  let x := at' g i
  have hNe : 16 ≤ (g.N:ℝ)*g.e := h16.trans_eq g.period.symm
  have ho := omitted_range P g hb1 x x
  have hs (i j) : cov P g j i = cov P g i j := freeResolvent_symm (ring_heat P g hN hb1) 1 j i
  have h1 := cube_defect P g hN hb1 x
  have h2 := fourth_defect P g hN hb1 x
  have h3 := SlicesTriangle.triangle_defect P g hb1 hNe (square_row P g hN hb1) (high_row P g hN hb1) hs x
  have h4 : omitted P g x x^2 ≤ Model.imageCost^2 := pow_le_pow_left₀ ho.1 ho.2 2
  have e4 : (collect fun i => P.lineRows g (at' g i).2).h i =
      ∑ j, P.volumeCell g j*∑' m, P.wrap g x j m^4 := line_fourth P g x
  have e3 : (collect fun i => P.lineRows g (at' g i).2).tri i =
      ∑ j, ∑ l, P.volumeCell g j*P.volumeCell g l*∑' q, SlicesTriangle.cellTerm P g x j l q :=
    SlicesTriangle.line_triangle P g x
  unfold Collars.Grid.images
  rw [delta_eq P g hN hb1,cube_eq P g,rows_cube P g hN hb1,rows_fourth P g hN hb1,e4,e3,
    rows_triangle P g hN hb1,abs_of_nonneg ho.1]
  unfold envelope Scale.single
  linarith [ho.2]

end Build

section Final
variable (P : Model n R (period R)) (g : Longitude.Grid (period R) R) [NeZero g.m] [NeZero g.N]
  (hN : 16 ≤ g.N) (he1 : g.e ≤ 1) (hR : 8 ≤ R)

theorem period_large (hR : 8 ≤ R) : 16 ≤ period R := by
  have h5 : (1:ℝ) ≤ Real.log 5 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold period halfTime
  nlinarith

/-- Indicator of the strips. -/
def near (R b e : ℝ) {N : ℕ} (u : ZMod N) : ℝ := if gap R (u.val*e) ≤ 2*b then 1 else 0

theorem hour_time {N : ℕ} (g : Longitude.Grid (period R) R) [NeZero g.N] (x : Model.IndexAt N g) :
    ((hour g x).val:ℝ)*g.e = Model.timeAt g x := by
  change (((x.1.val:ZMod g.N).val:ℝ))*g.e = _
  rw [ZMod.val_natCast_of_lt x.1.isLt]
  rfl

end Final

end Ordered.Profile.Built.SlicesFinal
end
