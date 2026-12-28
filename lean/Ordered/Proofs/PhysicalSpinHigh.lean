-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinThird
public import Ordered.Proofs.TruePairUniform

/-! Application to the Section 13 high-mass input. The argument
on arbitrary graphs does not require a time-product decomposition.
In particular this use of the comparison theorem does not need DSS. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology

open Ordered.TruePair
namespace ScaleGraph
open Ordered.TruePair.Reference

variable {I : Type} [Fintype I] {d τ h lmin : ℝ}
  (a : Data I d) (b : Block.Path a.model)

theorem third (hh : 0 ≤ h) : Reference.Third a b τ h := by
  let g : Mass.System I := ⟨a.J,a.l,a.ferro,a.sym,a.model.quartic⟩
  let H := Field.field a.ref.w h
  let R := highMass a b τ
  intro i hi
  have he (j) : highMean a b τ h j = g.mean H R j := rfl
  have hg (j) : gamma a b τ i j = g.green i R j := g.green_sym j R i
  have hh' : ∀ j, 0 ≤ H j := fun j => mul_nonneg (a.volume j).le hh
  have hp := Mass.System.mean_pos (g := g) hh' R i
  have hmax := Mass.System.maximum (g := g) hh' R i hi
  have hb : (∑ j, g.l j * (g.green i R j)^2) ≤
      d * TruePair.square a.ref.w (gamma a b τ i) := by
    rw [TruePair.square,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    change a.l j * (g.green i R j)^2 ≤ _
    rw [hg,a.quartic]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_le.mp (a.heat.sizes.lam j)).2 (a.volume j).le)
      (sq_nonneg (g.green i R j))).trans_eq (by ring)
  dsimp only at hmax ⊢
  have hc : Reference.cubeRow a.ref (gamma a b τ) i =
      ∑ j, g.l j * g.green i R j ^ 3 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change a.ref.w j * (a.ref.lam j * gamma a b τ i j ^ 3) = a.l j * g.green i R j ^ 3
    rw [a.quartic,hg,mul_assoc]
  rw [he,hg i,hc]
  change _ ≤ TruePair.Motion.third g.J R g.l H i
  linarith only [hmax,mul_le_mul_of_nonneg_right hb (pow_nonneg hp 3)]

/-- Both estimates on the right are outputs of the separate high-mass
reference bootstrap. No assumption on a positive-field moment remains. -/
theorem highInput (hl : 0 < lmin) (hlo : ∀ i, lmin ≤ a.ref.lam i)
    (hΓ : ∀ i j, |gamma a b τ i j - b.C τ i j| ≤ 1)
    (hr : ∀ i, TruePair.row a.ref.w (gamma a b τ i) ≤ 2/(1+τ)) :
    HighInput a b τ lmin :=
  ⟨hl,hlo,hΓ,hr,third a b (fieldSize_pos _ _).le⟩

theorem criterion (h : High a b τ lmin) :
    Criterion a b τ (fieldLevel d τ lmin) (meanBound d τ lmin) :=
  h.criterion (third a b (fieldSize_pos _ _).le)

end ScaleGraph
end Ordered.PhysicalSpin
end
