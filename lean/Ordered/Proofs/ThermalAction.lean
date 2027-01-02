-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.ProductGraph
public import Ordered.Proofs.FinitePartsPressure

/-! Finite time-independent Gibbs integrals for the thermal estimate.
The two kinetic energies use the same spatial Laplacian. Lebesgue volume
is used at each site, with no choice of a normalization depending on mass. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Ordered.Thermal

open Ordered.FiniteParts

namespace Kinetic

variable {Ω : Type*} [Fintype Ω] {ω : Ω → ℝ} {L : Ω → Ω → ℝ}

def energy (ω : Ω → ℝ) (L : Ω → Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ x, ∑ y, -(ω x * L x y) * (X x - X y)^2 / 4

theorem nonneg (hω : ∀ x, 0 < ω x) (h : GraphLaplacian ω L) (X : Ω → ℝ) :
    0 ≤ energy ω L X := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  by_cases e : x = y
  · simp [e]
  · exact div_nonneg (mul_nonneg (neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (hω x).le (h.off_diag_nonpos x y e)))
        (sq_nonneg _)) (by norm_num)

theorem quadratic (h : GraphLaplacian ω L) (X : Ω → ℝ) :
    energy ω L X = (∑ x, ω x * X x * matAct L X x) / 2 := by
  have h0 : (∑ x, ∑ y, ω x * L x y * X x ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [← Finset.sum_mul,← Finset.mul_sum,h.row_sum_zero,mul_zero,zero_mul]
  have h1 : (∑ x, ∑ y, ω x * L x y * X y ^ 2) = 0 := by
    rw [Finset.sum_comm]
    refine Eq.trans ?_ h0
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [h.symm x y]
  rw [show (∑ x, ω x * X x * matAct L X x) / 2 =
      (∑ x, ω x * X x * matAct L X x) / 2 -
      (∑ x, ∑ y, ω x * L x y * X x ^ 2) / 4 -
      (∑ x, ∑ y, ω x * L x y * X y ^ 2) / 4 by rw [h0,h1]; ring]
  unfold energy matAct
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

def gas (hω : ∀ x, 0 < ω x) (h : GraphLaplacian ω L) {k : Ω → ℝ}
    (hk : ∀ x, 0 < k x) : QuarticGibbsModel Ω where
  ω := ω
  k := k
  γ := 0
  E_kin := energy ω L
  hω_pos := hω
  hk_pos := hk
  hE_cont := by unfold energy; fun_prop
  hE_nn := nonneg hω h

theorem second_congr (hω : ∀ x, 0 < ω x) (h : GraphLaplacian ω L)
    {k : Ω → ℝ} (hk : ∀ x, 0 < k x) (r : Ω → ℝ)
    (e : Ω ≃ Ω) (hw : ∀ x, ω (e x) = ω x) (hl : ∀ x y, L (e x) (e y) = L x y)
    (hc : ∀ x, k (e x) = k x) (hr : ∀ x, r (e x) = r x) (x : Ω) :
    (gas hω h hk).secondMoment r (e x) = (gas hω h hk).secondMoment r x := by
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hT : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have ht (X : Ω → ℝ) (i) : T X (e i) = X i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e X i
  have he (X : Ω → ℝ) : energy ω L (T X) = energy ω L X := by
    unfold energy
    rw [← e.sum_comp (fun i => ∑ j, -(ω i * L i j) * (T X i - T X j)^2 / 4)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp (fun j => -(ω (e i) * L (e i) j) * (T X (e i) - T X j)^2 / 4)]
    simp only [hw,hl,ht]
  have hp (X : Ω → ℝ) : (gas hω h hk).weight r (T X) = (gas hω h hk).weight r X := by
    simp only [QuarticGibbsModel.weight,gas,he]
    rw [← e.sum_comp (fun i => ω i * (k i * T X i ^ 4 + r i * T X i ^ 2 / 2))]
    simp only [hw,hc,ht,hr]
  rw [QuarticGibbsModel.secondMoment,QuarticGibbsModel.secondMoment,
    ← hT.integral_comp' (fun X => X (e x) ^ 2 * (gas hω h hk).weight r X)]
  simp only [hp,ht]

end Kinetic

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
    {N : ℕ} [NeZero N] {ε : ℝ} {lam : I → ℝ}

structure TimeAction (N : ℕ) [NeZero N] (ε : ℝ) (w lam : I → ℝ) (L : I → I → ℝ) : Prop where
  length : 2 ≤ N
  step : 0 < ε
  vol : ∀ i, 0 < w i
  coupling : ∀ i, 0 < lam i
  spatial : GraphLaplacian w L

namespace TimeAction

variable (A : TimeAction N ε w lam L)

def model : QuarticGibbsModel (ZMod N × I) :=
  Kinetic.gas (ω := prodWeight N ε w) (fun x => mul_pos A.step (A.vol x.2))
    (prodLapMat_is_GraphLaplacian A.length A.spatial)
    (k := fun z => lam z.2) (fun x => A.coupling x.2)

def segment (N : ℕ) (d r : I → ℝ) (s : ℝ) (x : ZMod N × I) :=
  (1-s)*d x.2+s*r x.2

def Z (d r : I → ℝ) (s : ℝ) := A.model.partitionZ (segment N d r s)

def G (d r : I → ℝ) (s : ℝ) (x y : ZMod N × I) :=
  (∫ X : ZMod N × I → ℝ, X x * X y * A.model.weight (segment N d r s) X) / A.Z d r s

variable (d r : I → ℝ)

theorem pos (s : ℝ) : 0 < A.Z d r s := A.model.partitionZ_pos _

theorem diag (s : ℝ) (x : ZMod N × I) :
    A.G d r s x x = A.model.secondMoment (segment N d r s) x := by
  simp only [G,QuarticGibbsModel.secondMoment,pow_two,Z]

theorem deriv (s : ℝ) :
    HasDerivAt (fun u => Real.log (A.Z d r u))
      (-(1/2)*∑ x : ZMod N × I, prodWeight N ε w x * (r x.2 - d x.2) * A.G d r s x x) s := by
  simp only [diag]
  have h := A.model.hasDerivAt_centeredPressure_segment (fun x => d x.2) (fun x => r x.2) s
  simpa only [QuarticGibbsModel.centeredPressure,Z,segment,model,Kinetic.gas,Pi.zero_apply,
    mul_zero,Finset.sum_const_zero,add_zero,sub_zero] using! h

theorem cont : ContinuousOn (fun s => Real.log (A.Z d r s)) (Icc 0 1) :=
  fun s _ => (A.deriv d r s).continuousAt.continuousWithinAt

theorem station (s : ℝ) (t : ZMod N) (i : I) :
    A.G d r s (t,i) (t,i) = A.G d r s (0,i) (0,i) := by
  let e := Equiv.prodCongr (Equiv.addLeft t) (Equiv.refl I)
  have he (x : ZMod N × I) : e x = (t+x.1,x.2) := rfl
  have hl (x y : ZMod N × I) :
      prodLapMat N ε L (e x) (e y) = prodLapMat N ε L x y := by
    simp only [prodLapMat,timeLapMat,he,add_right_inj,add_assoc,add_sub_assoc]
  rw [diag,diag,show (t,i) = e (0,i) by rw [he]; simp]
  exact Kinetic.second_congr _ _ _ _ e (fun _ => rfl) hl (fun _ => rfl) (fun _ => rfl) _

end TimeAction
end Ordered.Thermal
end
