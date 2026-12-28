-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalDiscrete
public import Ordered.Proofs.ThermalAction

/-! Sections 4 and 8. The exact one-step transfer on a time-independent
finite product graph, with Lebesgue volume at each site. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace
open Thermal FiniteParts

variable {I : Type} [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N] {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}

abbrev Slice (I : Type) := I → ℝ

/-- The same spatial and potential data are used for every length. -/
structure Action (I : Type) [Fintype I] where
  ε : ℝ
  w : I → ℝ
  lam : I → ℝ
  r : I → ℝ
  L : I → I → ℝ
  step : 0 < ε
  vol : ∀ i, 0 < w i
  coupling : ∀ i, 0 < lam i
  spatial : GraphLaplacian w L

def ofTime (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ) : Action I :=
  ⟨ε,w,lam,fun i => (1-s)*d i + s*r i,L,a.step,a.vol,a.coupling,a.spatial⟩

def read (X : ZMod N × I → ℝ) (t : ZMod N) (i : I) := X (t,i)

section Kernel
omit [DecidableEq I]
namespace Action
variable (D : Action I)

def localEnergy (x : Slice I) :=
  D.ε * Kinetic.energy D.w D.L x +
    ∑ i, D.ε * D.w i * (D.lam i * x i ^ 4 + D.r i * x i ^ 2 / 2)

def bond (x y : Slice I) := ∑ i, D.w i * (x i - y i)^2 / (2*D.ε)

def stepEnergy (x y : Slice I) := D.localEnergy x / 2 + D.bond x y + D.localEnergy y / 2

def kernel (x y : Slice I) := Real.exp (-D.stepEnergy x y)

theorem bond_symm (x y : Slice I) : D.bond x y = D.bond y x := by
  unfold bond
  exact Finset.sum_congr rfl fun _ _ => by rw [sub_sq_comm]

theorem bond_nonneg (x y : Slice I) : 0 ≤ D.bond x y :=
  Finset.sum_nonneg fun i _ => div_nonneg (mul_nonneg (D.vol i).le (sq_nonneg _))
    (mul_nonneg zero_le_two D.step.le)

theorem kernel_symm (x y : Slice I) : D.kernel x y = D.kernel y x := by
  unfold kernel stepEnergy
  rw [D.bond_symm x y]
  ring_nf

theorem kernel_pos (x y : Slice I) : 0 < D.kernel x y := Real.exp_pos _

theorem kernel_cont : Continuous (fun q : Slice I × Slice I => D.kernel q.1 q.2) := by
  unfold kernel stepEnergy localEnergy Kinetic.energy bond
  fun_prop

end Action
end Kernel

private theorem time_row (e a : ℝ) (he : 0 < e) (t : ZMod N) (f : ZMod N → ℝ) :
    (∑ u, -(e * a * timeLapMat N e t u) * (f t - f u)^2 / 4) =
      a * (f t - f (t+1))^2 / (2*e) / 2 + a * (f t - f (t-1))^2 / (2*e) / 2 := by
  simp only [timeLapMat,← mul_div_assoc,div_mul_eq_mul_div,← div_neg,← Finset.sum_div,
    mul_sub,sub_mul,Finset.sum_sub_distrib]
  simp [mul_ite,ite_mul,eq_comm]
  field_simp
  ring

namespace Action
variable (D : Action I)

theorem row (X : ZMod N × I → ℝ) (t : ZMod N) (i : I) :
    (∑ y, -(prodWeight N D.ε D.w (t,i) * prodLapMat N D.ε D.L (t,i) y) *
      (X (t,i) - X y)^2 / 4) =
    D.ε * (∑ k, -(D.w i * D.L i k) * (X (t,i)-X (t,k))^2 / 4) +
      (D.w i * (X (t,i)-X (t+1,i))^2 / (2*D.ε) / 2 +
        D.w i * (X (t,i)-X (t-1,i))^2 / (2*D.ε) / 2) := by
  rw [Fintype.sum_prod_type]
  simp only [prodLapMat,prodWeight,mul_add,neg_add,add_mul,add_div,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_div]
    simp [mul_ite,ite_mul, Finset.sum_neg_distrib]
    ring
  · refine Eq.trans ?_ (time_row D.ε (D.w i) D.step t (fun u => X (u,i)))
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_div]
    simp [mul_ite,ite_mul, Finset.sum_neg_distrib]

theorem kinetic (X : ZMod N × I → ℝ) :
    Kinetic.energy (prodWeight N D.ε D.w) (prodLapMat N D.ε D.L) X =
      ∑ t, (D.ε * Kinetic.energy D.w D.L (read X t) +
        D.bond (read X t) (read X (t+1))) := by
  let f := fun t : ZMod N => D.bond (read X t) (read X (t+1))
  have h : ∑ t : ZMod N, D.bond (read X t) (read X (t-1)) = ∑ t, f t := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      (fun t => D.bond (read X t) (read X (t-1)))]
    exact Finset.sum_congr rfl fun t _ => by simp [f,D.bond_symm (read X t)]
  unfold Kinetic.energy
  rw [Fintype.sum_prod_type]
  simp_rw [D.row]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  unfold f bond read at h
  unfold bond read
  simp only [← Finset.sum_div] at h ⊢
  rw [h]
  ring

theorem sum_steps (X : ZMod N × I → ℝ) :
    (∑ t, D.stepEnergy (read X t) (read X (t+1))) =
      Kinetic.energy (prodWeight N D.ε D.w) (prodLapMat N D.ε D.L) X +
      ∑ y, prodWeight N D.ε D.w y * (D.lam y.2 * X y^4 + D.r y.2 * X y^2 / 2) := by
  have h : (∑ t, D.localEnergy (read X (t+1))) = ∑ t, D.localEnergy (read X t) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun t => D.localEnergy (read X t))
  rw [D.kinetic,Fintype.sum_prod_type]
  simp only [stepEnergy, Finset.sum_add_distrib, ← Finset.sum_div,h]
  simp only [localEnergy,Finset.sum_add_distrib,prodWeight,read]
  ring

end Action

theorem factor (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)
    (X : ZMod N × I → ℝ) :
    a.model.weight (TimeAction.segment N d r s) X =
      ∏ t : ZMod N, (ofTime a d r s).kernel (read X t) (read X (t+1)) := by
  simp only [Action.kernel,← Real.exp_sum, Finset.sum_neg_distrib,
    Action.sum_steps, neg_add]
  rfl

end Ordered.ThermalTrace
end
