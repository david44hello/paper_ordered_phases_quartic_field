-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalBox
public import Ordered.Proofs.ThermalCubicSum

/-! Section 21. Uniformity of the mass window for the infinite-lattice
subtractions used at every size of the rectangular comparison. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Ordered.Thermal.Box
open Rectangular Varying

def infiniteMass (ε k d : ℝ) :=
  1 + d - 12*k * green ε 0 + 96*k * (ε^3*k * ∑' v, green ε v^3)

def tolerance (K D : ℝ) := D + coefficient K (7*(4*16*512))*Rectangular.bound

variable (P : Box)

abbrev Points := Cell (2*P.M) P.X P.Y
abbrev C := periodic (N := 2*P.M) (M := P.X) (L := P.Y) P.ε
def shape : Shape (2*P.M) P.X P.Y P.ε :=
  ⟨by have := P.nm; omega,P.nx,P.ny,P.step,P.range.1,P.x,P.y⟩

theorem translation (x y : P.Points) :
    freeResolvent (kernel P.ε) 1 x y = P.C (y-x) := by
  unfold C Rectangular.periodic freeResolvent
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [kernel,prodHeat,Prod.fst_zero,Prod.snd_zero,Prod.fst_sub,Prod.snd_sub]
  rw [LineWalk.shift P.step t x.1 y.1,
    LineWalk.shift P.step t x.2.1 y.2.1,LineWalk.shift P.step t x.2.2 y.2.2]

theorem reference_formula (k : ℝ) (i : P.I) :
    P.reference k i =
      1 - 12*k*P.C 0 + 96*k * ∑ v, P.ε^3*k*P.C v^3 := by
  let i₀ : P.Points := (0,i)
  change 1 - 12*k * freeResolvent (kernel P.ε) 1 i₀ i₀ +
    96*k * (∑ y : P.Points, P.ε*(P.ε*P.ε)*k*(freeResolvent (kernel P.ε) 1 i₀ y)^3) + 0 = _
  simp only [P.translation,sub_self,add_zero]
  rw [← (Equiv.subRight i₀).sum_comp (fun v => P.ε^3*k*P.C v^3)]
  simp only [Equiv.subRight_apply,pow_succ,pow_zero,one_mul,mul_assoc]

theorem centered : |P.C 0 - green P.ε 0| ≤ Rectangular.bound := by
  have h := P.shape.central 0
  have he : lift (0 : P.Points) 0 = 0 := by simp [lift,axis]
  rw [he] at h
  exact h

theorem cube_error {K k : ℝ} (hk : 0 ≤ k) (hK : k ≤ K) :
    |(∑ v, P.ε^3*k*P.C v^3) - P.ε^3*k * (∑' v, green P.ε v^3)| ≤
      K * (3*Rectangular.bound) * (7*(4*16*512)) := by
  have hp := prodHeat_is_MarkovHeatSemigroup
    (long_heat (N := 2*P.M) P.shape.n P.step P.range.1) P.space.heat
  have hr : wL2Sq (fun _ : P.Points => P.ε^3) P.C ≤ 7*(4*16*512) := by
    have h := row_bound hp 0
    have he : prodWeight (2*P.M) P.ε P.w = fun _ => P.ε^3 := by
      funext i; unfold w prodWeight; ring
    rw [he] at h
    exact h
  have hd := (abs_nonneg _).trans P.centered
  rw [P.shape.row_sum.tsum_eq,Finset.mul_sum]
  exact weighted_difference (w := fun _ : P.Points => P.ε^3) (k := fun _ => k)
    (fun _ => pow_nonneg P.step.le _) (fun _ => hk) (fun _ => hK) (hk.trans hK) hd
    P.C (fun x => P.C x^3) (row P.ε) P.shape.row_error hr

theorem mass_bound {K D k d : ℝ} (hk : 0 ≤ k) (hK : k ≤ K) (hd : |d| ≤ D) (i : P.I) :
    |infiniteMass P.ε k d - P.reference k i| ≤ tolerance K D := by
  have h := correction_le (k := fun _ : Unit => k) (x := ()) hk hK
    P.centered (P.cube_error hk hK)
  rw [P.reference_formula,infiniteMass,tolerance]
  unfold correction at h
  rw [abs_le] at hd h ⊢
  constructor <;> linarith

def profile {lo hi D k d : ℝ} (hl : 0 < lo) (hk : k ∈ Icc lo hi)
    (hd : |d| ≤ D) : P.Coeff lo hi (tolerance hi D) where
  k := k
  r := infiniteMass P.ε k d
  pos := hl
  range := hk
  mass := P.mass_bound (hl.le.trans hk.1) hk.2 hd

end Ordered.Thermal.Box
end
