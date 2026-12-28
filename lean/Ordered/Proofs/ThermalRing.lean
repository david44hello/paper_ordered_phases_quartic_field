-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModes
public import Ordered.Proofs.ThermalVariableGas
public import Ordered.Proofs.LineSource
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
public import Ordered.Proofs.RingModesData
public import Ordered.Proofs.RingModesUnique

/-! Compare the line subtraction on an actual latitude mesh to the
periodic comparison mass, allowing the quartic to vary by latitude. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Ordered.RingModes.Model

open Charts Charts.Latitude Longitude Thermal Thermal.Varying

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Grid b R)

def H := LineWalk.productHeatData g.he (P.space g (le_refl spatialConstant)).heat

def OnSphere : Prop :=
  letI : NeZero g.m := ⟨g.hm.ne'⟩
  let G := sphere R n g.m
  let D := LineWalk.productHeatData g.he (spatial P.radius P.rings g.m)
  let K := fun p x y => D.lineGreen 1 x y p
  (∀ x y, ∃ B, ∀ p, |K p x y| ≤ B) ∧
    ∀ p x y, K p x y + matAct G.matrix (K p x) y +
      (2*K p x y - K (p+1) x y - K (p-1) x y)/g.e^2 =
      if x = y ∧ p = 0 then (g.e*G.w x)⁻¹ else 0

theorem onSphere : P.OnSphere g := by
  letI : NeZero g.m := ⟨g.hm.ne'⟩
  exact ⟨LineWalk.bounded g.he (spatial P.radius P.rings g.m),
    LineWalk.source g.he (spatial P.radius P.rings g.m)⟩

theorem line_eq (x y : Site n g.m) (p : ℤ) :
    (P.H g).lineGreen 1 x y p = P.lineKernel g p x y := by
  letI : NeZero g.m := ⟨g.hm.ne'⟩
  let G := sphere R n g.m
  let D := LineWalk.productHeatData g.he (spatial P.radius P.rings g.m)
  let K := fun p x y => D.lineGreen 1 x y p
  have h := P.onSphere g
  have hi : IsLineInverse G g.e K := by
    refine ⟨h.1,?_⟩
    intro t i j
    have he : G.op (K t i) j = K t i j + matAct G.matrix (K t i) j := by
      rw [G.matrix_action]; rfl
    rw [he]
    refine (h.2 t i j).trans ?_
    unfold Mesh.delta
    by_cases hij : i = j
    · subst j
      by_cases ht : t = 0 <;> simp [G,ht,mul_inv_rev,div_eq_mul_inv,mul_comm]
    · simp [hij,Ne.symm hij]
  have he := line_unique P.pos P.rings g.he hi
  change K p (enumeration n g x) (enumeration n g y) = _
  rw [he]
  rfl

section
variable [NeZero g.N]

def winding (x : Site n g.m) (z : Fin g.N × Site n g.m) (j : ℤ) :=
  Winding.image (P.H g) (0,x) z j

theorem wind_sum (x : Site n g.m) (z : Fin g.N × Site n g.m) :
    HasSum (P.winding g x z) (freeResolvent
      (LineWalk.periodHeat g.N g.e (P.space g (le_refl spatialConstant)).kernel)
        1 (0,x) z) :=
  LineWalk.image_sum g.he (P.space g (le_refl spatialConstant)).heat _ _

theorem wind_cube (x : Site n g.m) :
    (P.S g).J x = ∑ z : Fin g.N × Site n g.m, (g.e*(P.S g).weight z.2) * P.L z.2.1 *
      ∑' j, P.winding g x z j ^ 3 := by
  rw [P.cube g x]
  conv_rhs => rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  let f := fun m : ℤ => P.lineKernel g m x y ^ 3
  rw [tsum_mul_left,Winding.sum f (P.line_summable g x y) (0:Fin g.N), Finset.mul_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : ℤ) : P.winding g x (i,y) j ^ 3 =
      f (Winding.delta (0:Fin g.N) i + j*g.N) := by
    unfold winding Winding.image f
    rw [P.line_eq g]
  simp_rw [he]
  ring

end
end Ordered.RingModes.Model
end
