-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeWeightedLimit
public import Ordered.Proofs.ThermalRing
public import Ordered.Proofs.ThermalPrescription

/-! The varying time-weighted angular integral is the cubic row
of the same mass-one line walk as in the finite pressure proof. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Ordered.RingModes
open Charts Charts.Latitude Longitude Thermal Thermal.Varying FiniteParts

theorem weighted_summable {f : ℤ → ℝ} (h : Summable f) (a : Weight) (e u : ℝ) :
    Summable (fun p : ℤ => e*(a.k (u+p*e)*f p)) := by
  apply Summable.mul_left
  refine Summable.of_norm_bounded (h.norm.mul_left a.cap) ?_
  intro p
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (a.nonneg _)]
  exact mul_le_mul_of_nonneg_right (a.upper _) (abs_nonneg _)

variable {R b : ℝ} {n m : ℕ} [NeZero m] (hR : 0 < R) (hn : 2 ≤ n)

theorem row_weighted (e : ℝ) (he : 0 < e) (a : Weight) (u : ℝ) (i : Fin n) (s : ZMod m) :
    (∑ y, (sphere R n m).w y * ∑' p : ℤ, e * (a.k (u+p*e) * green hR hn e p (i,s) y ^ 3)) =
      2 * π * ∑ j, weight R j *
        ∑' p : ℤ, e * (a.k (u+p*e) * Cube.gridAverage m
          (fun k => entry hR hn (fun ω => line e ω (p*e)) i j (wave m k))) := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  let U (t : ZMod m) (p : ℤ) := e * (a.k (u+p*e) * green hR hn e p (i,s) (j,t)^3)
  have hs (t : ZMod m) : Summable (U t) :=
    weighted_summable (summable_cube hR hn he _ _) a e u
  have hav (p : ℤ) : e * (a.k (u+p*e) * Cube.gridAverage m
      (fun k => entry hR hn (fun ω => line e ω (p*e)) i j (wave m k))) =
      (∑ t, U t p) / (m:ℝ) := by
    rw [synth_cube_average hR hn (fun ω => line e ω (p*e)) i j s]
    unfold U green
    rw [← mul_div_assoc,← mul_div_assoc,mul_sum]
    simp_rw [mul_sum]
  simp only [hav]
  rw [tsum_div_const,Summable.tsum_finsetSum (fun t _ => hs t)]
  change (∑ t, longitude m * weight R j * ∑' p, U t p) = _
  rw [← Finset.mul_sum]
  unfold longitude
  ring

namespace Model
variable (P : Model n R b) (g : Grid b R) (a : Weight)

def Jg (i : Fin n) (u : ℝ) := P.M.gridWeighted a g P.data.x P.data.w i u
def Jc (i : Fin n) (u : ℝ) := P.M.lineWeighted a P.data.x P.data.w i u

theorem Jg_line (x : Site n g.m) (u : ℝ) :
    P.Jg g a x.1 u =
      g.e * ∑' p : ℤ, (P.H g).cubicRow 1 x p * a.k (u+p*g.e) := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  rw [Jg,Meridian.weighted_grid_eq]
  refine (row_weighted P.pos P.rings g.e g.he a u x.1 (ZMod.finEquiv g.m x.2)).symm.trans ?_
  rw [← (enumeration n g).sum_comp]
  let V (y : Site n g.m) (p : ℤ) := (P.S g).weight y *
    (g.e * (a.k (u+p*g.e)*P.lineKernel g p x y ^ 3))
  have h (y) : Summable (V y) :=
    (weighted_summable (P.line_summable g x y) a g.e u).mul_left _
  calc
    _ = ∑ y, ∑' p, V y p := by
      refine sum_congr rfl fun y _ => ?_
      unfold V
      rw [P.volume_site]
      conv_rhs => rw [tsum_mul_left]
      rfl
    _ = _ := by
      rw [← Summable.tsum_finsetSum (fun y _ => h y),← tsum_mul_left]
      refine tsum_congr fun p => ?_
      rw [ProductHeatData.cubicRow,Finset.sum_mul,Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [P.line_eq]
      change V y p = g.e*((P.S g).weight y * _ * _)
      unfold V
      ring

theorem weighted_match (d : ℤ → Site n g.m → ℝ) (x : Fin g.N × Site n g.m) :
    weightedMass (P.H g) a.k d x = Longitude.mass (a.k (x.1.val*g.e)) ((P.S g).v x.2)
      (P.Jg g a x.2.1 (x.1.val*g.e)) (d x.1.val x.2) := by
  rw [P.Jg_line, P.variance, ← P.line_eq]
  unfold weightedMass massR1 varianceLine Longitude.mass
  change 1 - 12*a.k ((↑(x.1.val:ℤ):ℝ)*g.e)*_ + 96*a.k ((↑(x.1.val:ℤ):ℝ)*g.e)*g.e *
    (∑' p : ℤ, (P.H g).cubicRow 1 x.2 p * a.k (((x.1.val:ℤ)+p:ℤ)*g.e)) + _ = _
  push_cast
  simp_rw [add_mul]
  ring

end Model
end Ordered.RingModes
end
