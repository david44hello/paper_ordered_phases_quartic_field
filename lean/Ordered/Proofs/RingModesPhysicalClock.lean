-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesIndexMesh

/-! The smooth conformal factor sampled around the cycle has a common Lipschitz bound. Transport the actual time, latitude and longitude cells. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying FiniteParts Charts.Latitude

variable {n : ℕ} {b R : ℝ} (P : Model n R b) (V : Temporal) (w : Bool)
    {u : ℕ → Grid b R} (hu : Tendsto (fun i => (u i).m) atTop atTop)
    (hn : ∀ i, 2 ≤ (u i).N)

variable (Q : Charts.Physical) (H : Model n Q.R Q.period)
    (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < Q.period)

def slopeBound := 10 * (Q.smoothFactor ℓ hℓ hT).uniform_lipschitz.choose

def physicalClock : Clock g (slopeBound Q hℓ hT) where
  value i := (Q.smoothFactor ℓ hℓ hT).f (Q.instant (cyclicIndex g.N i))
  range _ := Q.smooth_bounds hℓ hT _
  step i := by
    let F := Q.smoothFactor ℓ hℓ hT
    let L := F.uniform_lipschitz.choose
    have hl := F.uniform_lipschitz.choose_spec
    let x := F.u (Q.instant (cyclicIndex g.N i))
    let y := F.u (Q.instant (cyclicIndex g.N (tick g.N i)))
    have h (s : ℝ) : |F.u s| ≤ 5 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs]
      exact (Q.smooth_bounds hℓ hT s).2.trans_eq (by norm_num)
    have hh : |x+y| ≤ 10 := (abs_add_le _ _).trans
      ((add_le_add (h _) (h _)).trans_eq (by norm_num))
    have hg : Q.dt g.N = g.e := lattice_width Q g
    have hu := hl.2 g.N (cyclicIndex g.N i) (cyclicIndex g.N (tick g.N i))
    rw [hg] at hu
    have hv : |y-x| ≤ L*g.e :=
      hu.trans (mul_le_mul_of_nonneg_left (tick_distance g.he i) hl.1)
    change |x^2-y^2| ≤ 10*L*g.e
    rw [sq_sub_sq,abs_mul,abs_sub_comm]
    exact (mul_le_mul hh hv (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem changed_relabel :
    Charts.Relabel ((H.native g).change (physicalClock Q g hℓ hT).factor)
      (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).mesh (position Q g n) :=
  (native_relabel Q H g).change (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).f

variable [NeZero n]

def placement : Charts.Cells (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT))
    ((H.native g).change (physicalClock Q g hℓ hT).factor) :=
  (changed_relabel Q H g hℓ hT).cells (Q.partition hℓ hT n g.m g.N)

theorem embedded_eq (hn : 2 ≤ g.N) (t : ℝ) :
    ((placement Q H g hℓ hT).embedded t).val = ((Q.partition hℓ hT n g.m g.N).embedded t).val :=
  (changed_relabel Q H g hℓ hT).embedded
    ((H.native_valid g hn Q.period_lower).change (physicalClock Q g hℓ hT).pos) _ t

end Ordered.RingModes.Model
end
