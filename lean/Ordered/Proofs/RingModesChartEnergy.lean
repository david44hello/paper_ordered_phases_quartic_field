-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesNativeEnergy
public import Ordered.Proofs.ScaleConformalMesh

/-! Pass to a time-dependent physical metric. The quartic coefficient is divided by the metric factor before taking its Dirichlet energy. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

open Profile.Annular Pressure ScaleEvolution
variable {L : ℝ}

structure Clock (g : Grid b R) [NeZero g.N] (L : ℝ) where
  value : Fin g.N → ℝ
  range : ∀ i, 1 ≤ value i ∧ value i ≤ 25
  step : ∀ i, |value i-value (tick g.N i)| ≤ L*g.e

namespace Clock
variable {g : Grid b R} [NeZero g.N] (F : Clock g L)

def factor (i : IndexAt n g) := F.value i.1

lemma pos (i : IndexAt n g) : 0 < F.factor i :=
  zero_lt_one.trans_le (F.range i.1).1

end Clock

def slope (lam L : ℝ) := lam*5 + lam*5*L

lemma ratio_step {x y s t lam ε : ℝ} (hx : |x-y| ≤ lam*5*ε) (hy : |y| ≤ lam*5)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hd : |s-t| ≤ L*ε) :
    |x/s - y/t| ≤ slope lam L * ε := by
  have hs' := zero_lt_one.trans_le hs
  have ht' := zero_lt_one.trans_le ht
  rw [show x/s - y/t = (x-y)/s - y*(s-t)/(s*t) by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos hs',abs_div,abs_of_pos (mul_pos hs' ht'),abs_mul]
  exact (add_le_add ((div_le_self (abs_nonneg _) hs).trans hx)
    ((div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hs ht)).trans
      (mul_le_mul hy hd (abs_nonneg _) ((abs_nonneg _).trans hy)))).trans_eq
        (by unfold slope; ring)

variable {B : Profile.Budget} (K : Profile.Kernel R B) {lam : ℝ} (hl : 0 < lam) (mu : ℝ)
    (H : Model n R (Collars.period R)) (r : Grid (Collars.period R) R) [NeZero r.N]
    (F : Clock r L)

theorem chart_energy (hr₀ : 2 ≤ r.N) :
    ((H.native r).change F.factor).energy
      (ScaleEvolution.Conformal.coupling F.factor (coefficient (variableMass K hl mu) r)) ≤
      25 * (slope lam L ^ 2 * H.data.vol) := by
  let V := variableMass K hl mu
  let Z := H.space r (le_refl spatialConstant)
  let M := Physical.meshOf (H.S r).weight (H.spatialLap r)
  have hv : M.Valid := Physical.mesh_valid Z.heat.hw Z.heat.hLx
  let k := fun i : Fin r.N => V.a.k (i.val*r.e) / F.value i
  have he (i) : |k i - k (tick r.N i)| ≤ slope lam L * r.e := by
    have ha := V.a.nonneg ((tick r.N i).val*r.e)
    exact ratio_step (cycle_step K hl mu r i)
      ((abs_of_nonneg ha).le.trans (V.a.upper _)) (F.range i).1 (F.range _).1 (F.step i)
  have hr := H.native_valid r hr₀ (period_one K.K.hR)
  refine (hr.energy_change zero_le_one (by norm_num : (0:ℝ) ≤ 25)
    (f := F.factor) (fun i => F.range i.1) _).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← H.native_total r]
  change (timeMesh (H.S r).weight (H.spatialLap r) r.N r.e).energy (fun x => k x.1) ≤ _
  rw [time_energy_eq _ _ _ _ r.he k]
  exact Charts.Mesh.time_energy (tick r.N) hv r.he k he

end Ordered.RingModes.Model
end
