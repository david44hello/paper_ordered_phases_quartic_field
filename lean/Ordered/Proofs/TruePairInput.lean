-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairReference
public import Ordered.Proofs.TruePairFlow

/-! The remaining thermal comparisons and the high-mass input. These
concern a positive-field mean and a high-mass reference only.
The bare mass and field below are in counting units. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk

open Ordered.TruePair.Block
namespace Reference

/-- Weighted graph data without any assumption on shape or on cell
volumes relative to a mesh. This version also applies to the ring. -/
structure Data (I : Type) [Fintype I] (d : ℝ) where
  J : Kernel I
  sym : ∀ i j, J i j = J j i
  ferro : ∀ i j, 0 ≤ J i j
  ref : Scale.Graph I
  heat : ref.HeatBlocks d
  volume : ∀ i, 0 < ref.w i
  coupling : ∀ i, 0 < ref.lam i
  free : Pair.Resolvent J ref.w ref.C
  r : I → ℝ
  l : I → ℝ
  quadratic : ∀ i, r i = bare ref J i
  quartic : ∀ i, l i = ref.w i * ref.lam i

section General
variable {I : Type} [Fintype I] {d τ h M : ℝ} (a : Data I d)

def Data.model : Model I where
  J := a.J
  w := a.ref.w
  r := a.r
  l := a.l
  C := a.ref.C
  bonds := a.ferro
  sym := a.sym
  volume := a.volume
  quartic i := by rw [a.quartic]; exact mul_pos (a.volume i) (a.coupling i)
  free := a.free
  symmetric i j := a.ref.symC j i

variable (b : Block.Path a.model)

def highMass (τ : ℝ) := quad a.J a.ref (b.C τ) τ

def squareCost (d : ℝ) := 2*sqBound d + 2*d

def error (d τ M h : ℝ) :=
  let A := span d τ
  A * (squareCost d * Real.exp (2*(M/h + d*M^2)*A)) + (1 + freeConst d * Real.sqrt τ)

/-- The bounds from the reference bootstrap and positive-field
interpolation needed at the endpoint. The off-diagonal proof uses
mass differentiation and requires no Gaussian-observation inequality. -/
structure Criterion (τ h M : ℝ) : Prop where
  shift : 1 ≤ τ
  large : lowCost d ≤ Real.sqrt τ
  field : 0 < h
  mean_nonneg : 0 ≤ M
  reference : ∀ i j, |a.model.refPair (highMass a b τ) i j - b.C τ i j| ≤ 1
  magnet : ∀ i, |a.model.mean (highMass a b τ) (span d τ) h i| ≤ M

variable {a b}

lemma Criterion.square (x : Criterion a b τ h M) (i : I) :
    TruePair.square a.ref.w (a.model.refPair (highMass a b τ) i) ≤ squareCost d := by
  let Γ := a.model.refPair (highMass a b τ)
  have ht : ∀ j, (Γ i j)^2 ≤ 2 * a.ref.C i j ^ 2 + 2 := by
    intro j
    have hu : Γ i j ≤ a.ref.C i j + 1 := by
      have he : b.C τ i j ≤ a.ref.C i j := b.c_le x.shift i j
      exact (sub_le_iff_le_add'.mp (abs_le.mp (x.reference i j)).2).trans (by linarith)
    have hp : 0 ≤ Γ i j := nonneg_pair a.ferro a.model.quartic _ _ _
    exact (pow_le_pow_left₀ hp hu 2).trans (by nlinarith [sq_nonneg (a.ref.C i j - 1)])
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ht j)
    (a.heat.sizes.weight j)).trans ?_
  have he := square_rows a.heat i
  change TruePair.square _ _ ≤ sqBound d at he
  simp only [mul_add,mul_left_comm (a.ref.w _) 2,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum]
  unfold TruePair.square at he
  unfold squareCost
  linarith only [he,a.heat.sizes.volume]

lemma Criterion.span (x : Criterion a b τ h M) (i : I) :
    a.r i ≤ highMass a b τ i ∧ highMass a b τ i ≤ a.r i + Reference.span d τ * a.ref.w i := by
  have hr : b.Regular (freeConst d) := regular b a.heat rfl rfl
  have hk (i j) : 0 ≤ b.C τ i j ∧ b.C τ i j ≤ a.ref.C i j :=
    ⟨b.cpos x.shift i j,b.c_le x.shift i j⟩
  rw [a.quadratic]
  exact span_bound a.heat x.shift x.large a.coupling hk (hr.change _ x.shift) a.J i

theorem Criterion.close (x : Criterion a b τ h M) :
    a.model.Close (error d τ M h) := by
  have hr : b.Regular (freeConst d) := regular b a.heat rfl rfl
  have hd := a.heat.sizes.nonneg
  have ht : 0 ≤ τ := zero_le_one.trans x.shift
  have ha : 0 ≤ Reference.span d τ := by
    unfold Reference.span betaBound freeConst Scale.Graph.sliceBound
    positivity
  have hB : 0 ≤ squareCost d := by unfold squareCost sqBound Scale.Graph.sliceBound; positivity
  intro i j
  obtain ⟨hp,hu⟩ := Model.via_field (g := a.model) ha x.field x.mean_nonneg a.heat.sizes.volume
    x.magnet x.span hB x.square i j
  rw [← sub_add_sub_cancel _ (a.model.refPair (highMass a b τ) i j) _]
  refine (abs_add_le _ _).trans (add_le_add ((abs_of_nonneg hp).le.trans hu) ?_)
  rw [← sub_add_sub_cancel _ (b.C τ i j) _]
  refine (abs_add_le _ _).trans (add_le_add (x.reference i j) ?_)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (b.c_le x.shift _ _))]
  exact hr.change _ x.shift i j

lemma Criterion.error_nonneg (x : Criterion a b τ h M) : 0 ≤ error d τ M h := by
  have hd := a.heat.sizes.nonneg
  have ht : 0 ≤ τ := zero_le_one.trans x.shift
  have hm := x.mean_nonneg
  have hh := x.field
  unfold error Reference.span betaBound squareCost sqBound freeConst Scale.Graph.sliceBound
  dsimp only
  positivity

end General

variable {p : Parameters} {n : ℕ} {D : Finset Site} {g : Bulk.Graph p n D}
  {v z d : ℝ} (a : Bulk.ScaleData g d v z) (hv : 1 ≤ v)

/-- Explicit specialization back to the isolated bulk graph. -/
def ofBulk : Data g.I d where
  J := g.J
  sym := g.sym
  ferro := a.ferro.2
  ref := a.ref
  heat := a.heat
  volume := a.weight hv
  coupling i := pos_of_mul_pos_right ((g.pos i).trans_eq (a.quartic i)) (a.weight hv i).le
  free := a.resolvent
  r := g.r
  l := g.l
  quadratic := a.quadratic
  quartic := a.quartic

abbrev Input (b : Block.Path (ofScale a hv)) := Criterion (ofBulk a hv) b

end Reference
end Ordered.TruePair
end
