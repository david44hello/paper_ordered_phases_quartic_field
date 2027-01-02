-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalBoxMass

/-! Section 21. A permutation of the three axes preserves the full
Lebesgue integral, including the kinetic energy and site volumes. -/
@[expose] public section
noncomputable section
open Real MeasureTheory
namespace Ordered.Thermal.Box
open Rectangular Ordered.FiniteParts

variable {N M L : ℕ} [NeZero N] [NeZero M] [NeZero L]

def matrix (N M L : ℕ) [NeZero N] [NeZero M] [NeZero L] (ε : ℝ) :=
  prodLapMat N ε (prodLapMat M ε (timeLapMat L ε))

def rotate (N M L : ℕ) : Cell N M L ≃ Cell M L N where
  toFun x := (x.2.1,x.2.2,x.1)
  invFun x := (x.2.2,x.1,x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem matrix_rotate (ε : ℝ) (x y : Cell N M L) :
    matrix M L N ε (rotate N M L x) (rotate N M L y) = matrix N M L ε x y := by
  rcases x with ⟨i,j,k⟩
  rcases y with ⟨p,q,r⟩
  by_cases h : i=p <;> by_cases h' : j=q <;> by_cases h'' : k=r <;>
    simp [matrix,prodLapMat,rotate,h,h',h'',add_comm,add_left_comm,add_assoc]

def partition (N M L : ℕ) [NeZero N] [NeZero M] [NeZero L] (ε k d : ℝ) :=
  ∫ X : Cell N M L → ℝ, exp
    (-Kinetic.energy (fun _ => ε^3) (matrix N M L ε) X -
      ∑ i, ε^3 * (k * X i ^ 4 + infiniteMass ε k d * X i ^ 2 / 2))

theorem partition_rotate (N M L : ℕ) [NeZero N] [NeZero M] [NeZero L] (ε k d : ℝ) :
    partition N M L ε k d = partition M L N ε k d := by
  let e := rotate N M L
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hT : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have ht (X : Cell N M L → ℝ) (i) : T X (e i) = X i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e X i
  have he (X : Cell N M L → ℝ) :
      Kinetic.energy (fun _ => ε^3) (matrix M L N ε) (T X) =
      Kinetic.energy (fun _ => ε^3) (matrix N M L ε) X := by
    unfold Kinetic.energy
    rw [← e.sum_comp (fun i => ∑ j, -(ε^3 * matrix M L N ε i j) * (T X i - T X j)^2 / 4)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp (fun j => -(ε^3 * matrix M L N ε (e i) j) * (T X (e i) - T X j)^2 / 4)]
    simp only [ht]
    exact Finset.sum_congr rfl fun j _ => by rw [show matrix M L N ε (e i) (e j) =
      matrix N M L ε i j from matrix_rotate ε i j]
  unfold partition
  rw [← hT.integral_comp']
  apply integral_congr_ae
  filter_upwards with X
  rw [he,← e.sum_comp (fun i => ε^3 * (k*T X i ^ 4 + infiniteMass ε k d * T X i ^ 2 / 2))]
  simp only [ht]

variable (P : Box) {lo hi D k d : ℝ}

theorem profile_partition (hl : 0 < lo) (hk : k ∈ Set.Icc lo hi) (hd : |d| ≤ D)
    {m : ℕ} (he : N = 2*(m+1)) :
    (P.profile hl hk hd).Z m = partition N P.X P.Y P.ε k d := by
  let q := P.profile hl hk hd
  let g := q.geometry
  let a : TimeAction N P.ε P.w g.lam g.space.lap :=
    ⟨by omega,P.step,P.space.heat.hw,g.pos,P.space.heat.hLx⟩
  have hv : prodWeight N P.ε P.w = fun _ => P.ε^3 := by
    funext i; unfold w prodWeight; ring
  change g.axial.trace m = _
  rw [← g.length a he]
  have hm : TimeAction.segment N g.start g.r 1 = fun _ => infiniteMass P.ε k d := by
    funext i; simp [TimeAction.segment,g,q,Coeff.geometry,profile]
  simp only [TimeAction.Z,hm,QuarticGibbsModel.partitionZ,QuarticGibbsModel.weight,
    TimeAction.model,Kinetic.gas,hv]
  rfl

end Ordered.Thermal.Box
end
