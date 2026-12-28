-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalRing
public import Ordered.Proofs.ThermalLong

/-! The fixed bare masses for the continuous ring limit are centered
against the line covariance. Their distance from the unit periodic
reference is bounded uniformly in the time and longitude refinements. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Ordered.RingModes.Model
open Charts.Latitude Longitude Thermal Thermal.Varying

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (g : Grid b R) [NeZero g.N]

def time := LineWalk.periodHeat g.N g.e (P.space g (le_refl spatialConstant)).kernel

def periodicMass (x : Site n g.m) :=
  let K := freeResolvent (P.time g) 1
  1 - 12 * P.L x.1 * K (0,x) (0,x) + 96 * P.L x.1 *
    ∑ z, (g.e * (P.S g).weight z.2) * P.L z.2.1 * K (0,x) z ^ 3

theorem mass_eq {C : ℝ} (hC : spatialConstant ≤ C) (x : Site n g.m) :
    prodRefBareMass g.N g.e (P.S g).weight (P.S g).L (TimeWalk.heat (N := g.N) g.e)
      (P.space g hC).kernel 1 (0,x) = P.periodicMass g x := by
  let e : Fin g.N × Site n g.m ≃ ZMod g.N × Site n g.m :=
    Equiv.prodCongr (cyclicIndex g.N) (Equiv.refl _)
  have he : e (0,x) = (0,x) := by
    change ((↑(0:Fin g.N).val : ZMod g.N),x) = _
    simp
  let T := freeResolvent (prodHeat (TimeWalk.heat (N := g.N) g.e)
      (P.space g hC).kernel) 1
  have ht (z) : T (0,x) (e z) = freeResolvent (P.time g) 1 (0,x) z := by
    rw [← he]
    rfl
  have h₀ := ht (0,x)
  rw [he] at h₀
  change 1 - 12 * P.L x.1 * T (0,x) (0,x) + 96 * P.L x.1 *
    (∑ z, prodWeight g.N g.e (P.S g).weight z * (P.S g).L z.2 * T (0,x) z ^ 3) + 0 =
    1 - 12 * P.L x.1 * freeResolvent (P.time g) 1 (0,x) (0,x) + 96 * P.L x.1 *
    (∑ z, (g.e*(P.S g).weight z.2) * P.L z.2.1 * freeResolvent (P.time g) 1 (0,x) z ^ 3)
  rw [add_zero,h₀]
  congr 1
  congr 1
  rw [← e.sum_comp (fun z => prodWeight g.N g.e (P.S g).weight z *
    (P.S g).L z.2 * (T (0,x) z)^3)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ht]
  rfl

def allowance (K : ℝ) :=
  coefficient K (7*(4*16*spatialConstant)) * Fold.allowance 6 spatialConstant

theorem distance (hN : 2 ≤ g.N) (hb : 1 ≤ b) (x : Site n g.m) :
    |P.bareMass g x - P.periodicMass g x| ≤ |P.d x.1| + allowance P.upper := by
  have hl (y : Site n g.m) := P.positive.le.trans (P.bounds y.1).1
  have hK := (hl x).trans (P.bounds _).2
  have hp : 1 ≤ (g.N:ℝ)*g.e := hb.trans_eq g.period.symm
  have hh := (P.space g (le_refl spatialConstant)).heat
  have ht := long_product hN g.he hp hh
  have hw := LineWalk.fold g.he hh hp
  let K := freeResolvent (P.time g) 1 (0,x)
  have he (z : Fin g.N × Site n g.m) : HasSum (Winding.image (P.H g) (0,x) z) (K z) :=
    P.wind_sum g x z
  have hd : |K (0,x) - (P.S g).v x| ≤ Fold.allowance 6 spatialConstant := by
    rw [P.variance,← P.line_eq]
    exact Winding.diagonal hw hp _ (he (0,x))
  have hcube (z : Fin g.N × Site n g.m) :
      |K z ^ 3 - ∑' j, P.winding g x z j ^ 3| ≤
        3 * Fold.allowance 6 spatialConstant * K z ^ 2 := by
    rw [← (he z).tsum_eq]
    exact Winding.cube hw hp _ _ (he z).summable
  have hs := weighted_difference (fun j => (ht.hω j).le)
    (k := fun z : Fin g.N × Site n g.m => P.L z.2.1)
    (fun z => hl z.2) (fun z => (P.bounds z.2.1).2) hK ((abs_nonneg _).trans hd) K
    (fun z => K z ^ 3) (fun z => ∑' j, P.winding g x z j ^ 3)
    hcube (row_bound ht (0,x))
  have h := correction_le (k := P.L) (x := x.1) (hl x) (P.bounds _).2 hd hs
  rw [← P.wind_cube] at h
  rw [P.mass_match]
  change |1 - 12 * P.L x.1 * (P.S g).v x + 96 * P.L x.1 * (P.S g).J x + P.d x.1 -
    (1 - 12 * P.L x.1 * K (0,x) + 96 * P.L x.1 *
      ∑ z, (g.e * (P.S g).weight z.2) * P.L z.2.1 * K z ^ 3)| ≤ _
  unfold allowance
  unfold correction at h
  rw [abs_le] at h ⊢
  have hd' := abs_le.mp (le_refl |P.d x.1|)
  constructor <;> linarith

end Ordered.RingModes.Model
end
