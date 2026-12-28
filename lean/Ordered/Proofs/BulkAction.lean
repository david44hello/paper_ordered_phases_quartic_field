-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkCubic
public import Ordered.Proofs.ScaleWick

/-! Identification of the actual Gibbs integrals in the chart, at fixed
mesh. Expanding the Wick subtractions changes the log weight by a constant,
which cancels in the normalized expectations. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk
open LatticeGibbs.Quartic

variable {I : Type} [Fintype I] (J : I → I → ℝ) (ref : Scale.Graph I)

/-- Mass one and the kinetic energy, with directed conductance sum. -/
def freeAction (x : I → ℝ) :=
  (1/2:ℝ) * (∑ i, ref.w i * x i ^ 2) +
    (1/4:ℝ) * ∑ i, ∑ j, J i j * (x i - x j)^2

def interactionAction (x : I → ℝ) :=
  ref.U (fun i y => y i) x + ref.W (fun i y => y i) x

def actionWeight (x : I → ℝ) :=
  Real.exp (-freeAction J ref x - interactionAction ref x)

theorem free_eq (sym : ∀ i j, J i j = J j i) (x : I → ℝ) :
    freeAction J ref x =
    (∑ i, ((∑ j, J i j) + ref.w i) / 2 * x i ^ 2) -
    (1/2:ℝ) * ∑ i, ∑ j, J i j * x i * x j := by
  have he : (∑ i, ∑ j, J i j * (x i - x j)^2) =
      (∑ i, ∑ j, J i j * x i ^ 2) + (∑ i, ∑ j, J i j * x j ^ 2) -
        2 * ∑ i, ∑ j, J i j * x i * x j := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hs : (∑ i, ∑ j, J i j * x j ^ 2) = ∑ i, ∑ j, J i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sym]
  have hr : (∑ i, ((∑ j, J i j) + ref.w i) / 2 * x i ^ 2) =
      ((∑ i, ∑ j, J i j * x i ^ 2) + ∑ i, ref.w i * x i ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    ring
  rw [freeAction,he,hs,hr]
  ring

def rowInteraction (i : I) (t : ℝ) :=
  ref.w i * (ref.site i t + 48 * ref.lam i *
    Scale.single ref.w (fun j => ref.lam j * ref.C i j ^ 3) * (t^2 - ref.C i i))

theorem rows (x : I → ℝ) : interactionAction ref x = ∑ i, rowInteraction ref i (x i) := by
  rw [interactionAction,Scale.Graph.U,Scale.Graph.W,Scale.single,Scale.pair,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowInteraction,mul_add]
  congr 1
  simp only [Scale.single,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Scale.wick,Scale.Graph.wCoeff]
  ring

theorem single_identity (i : I) (t : ℝ) :
    -(bare ref J i / 2 * t ^ 2) - ref.w i * ref.lam i * t ^ 4 =
    rowInteraction ref i 0 - ((∑ j, J i j) + ref.w i) / 2 * t ^ 2 -
      rowInteraction ref i t := by
  simp only [bare,rowInteraction,Scale.Graph.site,Scale.wick,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem log_eq (sym : ∀ i j, J i j = J j i) (x : I → ℝ) :
    logWeight J 0 (bare ref J) (fun i => ref.w i * ref.lam i) x =
      interactionAction ref 0 + (-freeAction J ref x - interactionAction ref x) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => single_identity J ref i (x i))
  simp only [Finset.sum_sub_distrib] at h
  simp only [logWeight,Pi.zero_apply,zero_mul,zero_sub,free_eq J ref sym,rows,
    Finset.sum_sub_distrib]
  linarith only [h]

theorem weight_eq (sym : ∀ i j, J i j = J j i) (x : I → ℝ) :
    weight J 0 (bare ref J) (fun i => ref.w i * ref.lam i) x =
      Real.exp (interactionAction ref 0) * actionWeight J ref x := by
  rw [weight,log_eq J ref sym,Real.exp_add]
  rfl

namespace Cubic
variable {J ref} {p : Parameters} {n : ℕ} {D : Finset Site} (a : Cubic p n D J ref)

include a in
theorem partition_pos : 0 < ∫ x, actionWeight J ref x := by
  have hp := partitionFn_pos J 0 (bare ref J) (fun i => ref.w i * ref.lam i) a.positive
  unfold partitionFn at hp
  simp_rw [weight_eq J ref a.sym] at hp
  rw [integral_const_mul] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

/-- Equality of expectations under the actual finite graph action.
The reference density in this formula uses mass one and graph energy. -/
theorem integral (F : (I → ℝ) → ℝ) :
    (∫ x, F x ∂a.graph.law.toMeasure) =
      (∫ x, actionWeight J ref x * F x) / (∫ x, actionWeight J ref x) := by
  change (∫ x, F x ∂gibbsMeasure J 0 (bare ref J) (fun i => ref.w i * ref.lam i)) = _
  rw [integral_gibbsMeasure J 0 _ _ a.positive,gibbsMean,partitionFn]
  simp_rw [weight_eq J ref a.sym,mul_assoc]
  rw [integral_const_mul,integral_const_mul,mul_div_mul_left _ _ (Real.exp_pos _).ne']

end Cubic

end Ordered.Bulk
end
