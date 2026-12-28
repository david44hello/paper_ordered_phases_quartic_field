-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSpinsFree
public import Ordered.Proofs.PressureResidual

/-! The residual mass of the local line prescription on the ring graph. Twice the
residual is the difference between the local mass and the periodic reference mass
at the same time-dependent couplings. The image and the displacement estimates of
Section 11 bound it by the Lipschitz constant alone. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace Ordered.RingModes.Model
open Thermal Thermal.Varying Longitude Charts.Latitude FiniteParts

/-- K bounds the coupling, J its Lipschitz constant and D the quadratic parameter. -/
def spinsBare (K J D : ℝ) :=
  (96*K*(4608*Real.exp 1*(3*spatialConstant)^2)*J +
    (D + Varying.coefficient K (7*(4*16*spatialConstant)) * Fold.allowance 6 spatialConstant))/2

variable {n : ℕ} {R J : ℝ} (P : Model n R (Collars.period R)) (g : Grid (Collars.period R) R)
    (V : Temporal)

/-- The residual of the prescription in the compact convention. -/
def spinsResidual (i : Fin (Count n g)) :=
  (P.graph g).residual (Profile.collect fun i => P.lineRows g ((index n g).symm i).2)
    (fun i => V.a.k (timeAt g ((index n g).symm i)))
    (fun i => V.d (timeAt g ((index n g).symm i))/2) i

theorem spins_cube [NeZero g.N] (hn : 2 ≤ g.N) (hb : 1 ≤ Collars.period R)
    (i : Fin (Count n g)) :
    (P.graph g).cube (fun i => V.a.k (timeAt g ((index n g).symm i))) i =
      ∑ z, P.volumeCell g z * V.a.k (timeAt g z) *
        freeResolvent (P.time g) 1 ((index n g).symm i) z ^ 3 := by
  rw [← (index n g).symm.sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [← P.spins_cov g hn hb]
  change P.volumeCell g _ * (_ * P.compactCov g _ _ ^ 3) = _
  ring

theorem spins_residual_eq [NeZero g.N] (hn : 2 ≤ g.N) (hb : 1 ≤ Collars.period R)
    (i : Fin (Count n g)) :
    2 * P.spinsResidual g V i = P.fixedMass V false g ((index n g).symm i) -
      Varying.bare (P.volumeCell g) (coefficient V g) (P.time g) 1 ((index n g).symm i) := by
  have hc := P.spins_cube g V hn hb i
  have hd : (P.graph g).C i i = freeResolvent (P.time g) 1 ((index n g).symm i) ((index n g).symm i) :=
    P.spins_cov g hn hb _ _
  unfold spinsResidual Collars.Grid.residual Collars.Grid.adjusted Collars.Grid.correction
    Collars.Grid.delta
  rw [hc,hd]
  simp only [fixedMass,profileGrid,Bool.false_eq_true,ite_false,Longitude.mass,Varying.bare,
    refBareMass,coefficient,Profile.collect,lineRows]
  ring

variable {V}

theorem spins_residual_bound (hn : 2 ≤ g.N) (hb : 1 ≤ Collars.period R) (hJ : 0 ≤ J)
    (hp : Function.Periodic V.a.k (Collars.period R))
    (hl : ∀ s t, |V.a.k s - V.a.k t| ≤ J*|s-t|) (i : Fin (Count n g)) :
    |P.spinsResidual g V i| ≤ spinsBare V.a.cap J V.D := by
  let _ : NeZero g.N := ⟨g.hN.ne'⟩
  let G := P.gas g V hn hb
  have h₀ : 1 ≤ (g.N:ℝ)*g.e := hb.trans_eq g.period.symm
  have h₁ : Function.Periodic V.a.k (g.N*g.e) := by rw [g.period]; exact hp
  have hγ (i : IndexAt n g) : G.γ i = varianceLine (P.H g) i.2 := by
    change (P.S g).v i.2 = _
    rw [P.variance,varianceLine,P.line_eq]
  have hq := Varying.periodic hn g.he h₀ (P.space g (le_refl spatialConstant)).heat G
    (fun _ => rfl) hγ (fun _ => rfl) V.a.nonneg V.a.upper h₁
  have hy := (hq.bounds (d := RingModes.Model.residual V g) (fun _ _ => V.residual _) hJ hl
    ((index n g).symm i)).1
  have he := P.frozen_mass V g ((index n g).symm i)
  have h₂ := P.spins_residual_eq g V hn hb i
  have h₃ : |2 * P.spinsResidual g V i| ≤ 2 * spinsBare V.a.cap J V.D := by
    rw [h₂,he]
    refine hy.trans (le_of_eq ?_)
    unfold spinsBare
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    rfl
  rw [abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)] at h₃
  exact le_of_mul_le_mul_left h₃ two_pos

end Ordered.RingModes.Model
end
