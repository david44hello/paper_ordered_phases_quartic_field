-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileDiagonal
public import Ordered.Proofs.RingModesPressureBound
public import Ordered.Proofs.ProfileRing
public import Ordered.Proofs.RingModesVaryingGas

/-! The physical grid of Section 23. Relabel the compact Gaussian field
on the product of time, ring and longitude. The compact covariance is
the full finite mode sum. Line rows are constant along time fibres. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace Ordered.RingModes.Model
open Longitude Curvature

variable {R lam : ℝ} {n : ℕ} (P : Model n R (Collars.period R))
    (g : Grid (Collars.period R) R)

abbrev Count (n : ℕ) (g : Grid (Collars.period R) R) := Fintype.card (IndexAt n g)
def index (n : ℕ) (g : Grid (Collars.period R) R) := Fintype.equivFin (IndexAt n g)

def encode (n : ℕ) (g : Grid (Collars.period R) R) [NeZero g.N] (X : Field g n g.N)
    (i : Fin (Count n g)) := X (location g g.N ((index n g).symm i))

theorem encode_meas (n : ℕ) (g : Grid (Collars.period R) R) [NeZero g.N] :
    Measurable (encode n g) := Measurable.of_eval fun _ => measurable_pi_apply _

def compactCov (i j : IndexAt n g) :=
  letI : NeZero g.N := ⟨g.hN.ne'⟩
  P.cov g g.m (location g g.N i) (location g g.N j)

theorem compactSym (i j : IndexAt n g) : P.compactCov g j i = P.compactCov g i j := by
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  unfold compactCov cov
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

def graph : Collars.Grid (Fin (Count n g)) where
  μ := letI : NeZero g.N := ⟨g.hN.ne'⟩
       (P.law g g.N).map (encode n g)
  w i := P.volumeCell g ((index n g).symm i)
  weight i := by
    let _ : NeZero g.N := ⟨g.hN.ne'⟩
    exact (P.volume_positive g ((index n g).symm i)).le
  C i j := P.compactCov g ((index n g).symm i) ((index n g).symm j)
  sym _ _ := P.compactSym g _ _

theorem graph_prob : IsProbabilityMeasure (P.graph g).μ := by
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  exact (Measure.isProbabilityMeasure_map_iff (μ := P.law g g.N)
    (encode_meas n g).aemeasurable).mpr inferInstance

def row4 (x : Site n g.m) :=
  ∑' p : ℤ, ∑ y, g.e * (P.S g).weight y * P.lineKernel g p x y ^ 4

def row3 (x : Site n g.m) :=
  ∑' p : ℤ × ℤ, ∑ y, ∑ z, (g.e*(P.S g).weight y) * (g.e*(P.S g).weight z) *
    (P.lineKernel g p.1 x y ^ 2 * P.lineKernel g (p.2-p.1) y z ^ 2 *
      P.lineKernel g (-p.2) z x ^ 2)

def lineRows (x : Site n g.m) : LocalRows :=
  ⟨(P.S g).v x,P.Jg g unitWeight x.1 0,P.row4 g x,P.row3 g x⟩

theorem timeRange (i : IndexAt n g) : timeAt g i ∈ Icc 0 (Collars.period R) :=
  ⟨mul_nonneg (Nat.cast_nonneg _) g.he.le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.1.isLt.le) g.he.le).trans_eq g.period⟩

variable (hl : 0 < lam) (d : ℝ → ℝ)

def physical : Profile.Ring R lam where
  n := Count n g
  G := P.graph g
  probability := P.graph_prob g
  F i := P.lineRows g ((index n g).symm i).2
  time i := timeAt g ((index n g).symm i)
  d _ := d
  ht _ := timeRange g _
  hR := P.pos
  coupling := hl

theorem sum_sites (f : ℝ → Site n g.m → ℝ) :
    (∑ i, (P.graph g).w i * f (timeAt g ((index n g).symm i)) ((index n g).symm i).2) =
    ∑ j : Fin g.N, g.e * ∑ y, (P.S g).weight y * f (j.val*g.e) y := by
  rw [← (index n g).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  simp only [graph,Equiv.symm_apply_apply,volumeCell,timeAt,mul_assoc]

end Ordered.RingModes.Model
end
