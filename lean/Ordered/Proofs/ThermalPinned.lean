-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Definitions
public import Ordered.Proofs.ThermalFaces
public import Ordered.Proofs.ThermalDiscrete

/-! At fixed latitude and longitude counts the high-mass comparison
requires no choice of auxiliary pair functions. We use the Gibbs
integrals on the same graph with periodic and pinned ends. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Ordered.Thermal

open Ordered.Skeleton

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
    {ε b : ℝ} {w : I → ℝ} {c : Uniform}


namespace Geometry
variable (g : Geometry N ε b w c)

theorem pos (i : I) : 0 < g.lam i := g.hlam_min_pos.trans_le (g.hlam_lo i)
include g in
theorem hN : 2 ≤ N := by have := g.hM; have := g.even; omega
include g in
theorem hc : 0 ≤ c.c_skel := (Skeleton.cost_nonneg g.cap).trans g.budget

include g in
def folding : PeriodDoublingFolding (N := N) ε b (TimeWalk.heat ε) (TimeWalk.circle ε)
    (TimeWalk.heat ε) (TimeWalk.circle ε) c.C_t :=
  TimeWalk.periodDoublingFolding_of_le g.hN g.step g.base g.period g.constant




def reference (n : ℕ) [NeZero n] (v : ℝ) := Product.reference n ε w g.lam g.space.lap
    (TimeWalk.heat (N := n) ε) g.space.kernel v

theorem periodic_eq : g.periodic.entry = g.reference N c.v 1 := by
  have h : prodRefBareMass N ε w g.lam (TimeWalk.heat (N := N) ε) g.space.kernel c.v =
      (fun z : ZMod N × I => g.start z.2) :=
    funext fun z => Strip.stationary w g.lam g.space.kernel c.v ε
      g.folding.trans_inv1 z.1 z.2
  rw [reference,Product.one,h]
  rfl

include g in
theorem v_bound : c.v_info ≤ c.v := (le_max_right _ _).trans (le_max_left _ _)
theorem v_pos (g : Geometry N ε b w c) : 0 < c.v := by
  exact (zero_lt_one.trans_le g.hv₀).trans_le ((le_max_left _ _).trans (le_max_left _ _))
theorem v'_pos (g : Geometry N ε b w c) : 0 < c.v' :=
  g.v_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))

theorem data {n : ℕ} [NeZero n] {v : ℝ} (hv : 0 < v)
    {d : ZMod n → ZMod n → ℝ} (ht : PeriodicTimeHeat ε (TimeWalk.heat (N := n) ε) d c.C_t) :
    let q := TimeWalk.heat (N := n) ε
    let p := prodHeat q g.space.kernel
    let Γ := g.reference n v
    (∀ x y, Γ 0 x y = freeResolvent p v x y) ∧
    (∀ x y, ContinuousOn (fun t => Γ t x y) (Icc 0 1)) ∧
    ∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation (prodWeight n ε w) (prodLapMat n ε g.space.lap)
      (refBareMass (prodWeight n ε w) (freeResolvent p v) v
        (fun z => t*g.lam z.2) (fun _ => 0)) (fun z => t*g.lam z.2) c.c_skel (Γ t) :=
  Product.data ht g.space.heat hv g.pos g.hlam_hi g.cap g.budget

theorem comparison (x y : Strip.Site g.M I) :
    g.pinned.entry x y ≤ g.reference N c.v 1
      (TimeWalk.embedT N x.1,x.2) (TimeWalk.embedT N y.1,y.2) :=
  Strip.le_reference g.hM g.even g.step g.space.heat.hw g.space.heat.hLx
    g.pos g.folding.trans_inv1 g.space.kernel c.v x y

end Geometry
end Ordered.Thermal
end
