-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalAction
public import Ordered.Proofs.TruePairLaplacian
public import Ordered.Proofs.TruePairMotion
public import Ordered.Proofs.TruePairMass
public import Ordered.Proofs.TruePairSlope

/-! Convert site-volume coefficients to the counting-measure convention
of LatticeGibbs.Quartic. This identifies the whole pair in TimeAction.G
and the diagonal for any QuarticGibbsModel with this kinetic energy. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.TruePair Ordered.FiniteParts

variable {I : Type} [Fintype I] (w k r : I → ℝ) (L : I → I → ℝ)

/-- The diagonal of the graph Laplacian belongs to the single-site
coefficient. No self-interaction is counted as a bond. -/
def bond (i j : I) := if i = j then 0 else -(w i * L i j)

def quad (i : I) := (∑ j, bond w L i j) + w i * r i
def quart (i : I) := w i * k i

/-- The reference pair is computed from the full zero-field Gibbs gas.
Here and below r and k are densities, not total site coefficients. -/
def pair := Field.e (bond w L) (quad w r L) (quart w k) 0

/-- The physical positive-field law at decrement a. The input h is the
uniform field per unit graph volume. -/
def gas (h a : ℝ) := gibbsMeasure (bond w L) (Field.field w h)
  (Interpolate.coeff (quad w r L) w a) (quart w k)

def mean (h a : ℝ) := Field.m (bond w L) (Interpolate.coeff (quad w r L) w a)
  (quart w k) (Field.field w h)

def second (h a : ℝ) (i : I) := Field.e (bond w L) (Interpolate.coeff (quad w r L) w a)
  (quart w k) (Field.field w h) i i

def connected (h a : ℝ) := Field.c (bond w L) (Interpolate.coeff (quad w r L) w a)
  (quart w k) (Field.field w h)

def third (h : ℝ) := TruePair.Motion.third (bond w L) (quad w r L) (quart w k) (Field.field w h)

variable {w k r L}

omit [Fintype I] in
theorem quart_pos (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) (i : I) :
    0 < quart w k i := mul_pos (hw i) (hk i)

theorem bond_nonneg (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (i j : I) :
    0 ≤ bond w L i j := by
  unfold bond
  split
  · exact le_rfl
  · rename_i hij
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw i).le (hL.off_diag_nonpos i j hij))

theorem bond_symm (hL : GraphLaplacian w L) (i j : I) :
    bond w L i j = bond w L j i := by
  by_cases h : i = j
  · rw [h]
  simp [bond,h,Ne.symm h,hL.symm i j]

theorem laplacian (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) :
    Laplacian.Bonds (bond w L) L w :=
  ⟨hw,hL.row_sum_zero,fun i j hij => by simp [bond,hij]⟩

theorem laplacian_row (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (x : I → ℝ) (i : I) :
    w i * matAct L x i = (∑ j, bond w L i j) * x i - ∑ j, bond w L i j * x j := by
  rw [matAct,Laplacian.action (laplacian hw hL)]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]

theorem quad_decrement (w r : I → ℝ) (L : I → I → ℝ) (a : ℝ) :
    Interpolate.coeff (quad w r L) w a = quad w (fun i => r i - a) L := by
  funext i; unfold Interpolate.coeff quad; ring

theorem gas_prob (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) (h a : ℝ) :
    IsProbabilityMeasure (gas w k r L h a) :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ (quart_pos hw hk)

theorem log_eq (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (k r x : I → ℝ) :
    logWeight (bond w L) 0 (quad w r L) (quart w k) x =
      -Kinetic.energy w L x - ∑ i, w i * (k i * x i^4 + r i * x i^2 / 2) := by
  rw [Kinetic.quadratic hL]
  have row_eq (i) : w i * x i * matAct L x i =
      x i * ((∑ j, bond w L i j) * x i - ∑ j, bond w L i j * x j) := by
    rw [← laplacian_row hw hL]; ring
  simp only [logWeight,Pi.zero_apply,zero_mul,zero_sub,row_eq,Finset.sum_div,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (∑ j, 1/2 * (bond w L i j * x i * x j)) =
      x i / 2 * ∑ j, bond w L i j * x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  unfold quad quart
  ring

variable {M : QuarticGibbsModel I}

theorem weight_eq (hL : GraphLaplacian M.ω L)
    (hkin : M.E_kin = Kinetic.energy M.ω L) (r : I → ℝ) :
    weight (bond M.ω L) 0 (quad M.ω r L) (quart M.ω M.k) = M.weight r := by
  funext x
  rw [weight,log_eq M.hω_pos hL,QuarticGibbsModel.weight,hkin]

theorem pair_eq (hL : GraphLaplacian M.ω L)
    (hkin : M.E_kin = Kinetic.energy M.ω L) (r : I → ℝ) (i j : I) :
    pair M.ω M.k r L i j =
      (∫ x, x i * x j * M.weight r x) / M.partitionZ r := by
  rw [pair,Field.e,integral_gibbsMeasure _ _ _ _ (quart_pos M.hω_pos M.hk_pos),
    gibbsMean,partitionFn,weight_eq hL hkin,QuarticGibbsModel.partitionZ]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

theorem secondMoment_eq (hL : GraphLaplacian M.ω L)
    (hkin : M.E_kin = Kinetic.energy M.ω L) (r : I → ℝ) (i : I) :
    pair M.ω M.k r L i i = M.secondMoment r i := by
  rw [pair_eq hL hkin,QuarticGibbsModel.secondMoment]
  simp only [sq]

theorem time_G [DecidableEq I] {N : ℕ} [NeZero N] {ε : ℝ}
    (t : TimeAction N ε w k L) (d r : I → ℝ) (s : ℝ) :
    t.G d r s = pair (prodWeight N ε w) (fun x => k x.2) (TimeAction.segment N d r s)
      (prodLapMat N ε L) := by
  funext i j
  exact (pair_eq (M := t.model) (prodLapMat_is_GraphLaplacian t.length t.spatial)
    rfl (TimeAction.segment N d r s) i j).symm

end Ordered.PhysicalSpin
end
