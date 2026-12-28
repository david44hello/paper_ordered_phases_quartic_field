-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalAction
public import Ordered.Proofs.TimeWalk
public import Ordered.Proofs.TimeWalkStrip
public import Ordered.Proofs.ThermalField
public import Ordered.Proofs.ThermalSpatial

/-! Thermal constants independent of the chosen ring, longitude and
time refinements. Keep the high-mass reference families, both periods,
the strip and the interpolation on the same graph. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Ordered.Thermal

structure Uniform where
  C_t : ℝ
  C₀ : ℝ
  lam_min : ℝ
  lam_max : ℝ
  c_skel : ℝ
  v₀ : ℝ
  D : ℝ

namespace Uniform
variable (c : Uniform)

def A₀ : ℝ := 4 * c.C_t * c.C₀
def C_free : ℝ := 26 * c.C_t * c.C₀
def C_tjump : ℝ := 3024 * c.C_t ^ 3 * c.C₀ ^ 2
def C_per_V : ℝ := 12 * c.lam_max + 288 * c.lam_max ^ 2 * (5 * max 0 (7 * c.A₀) + 4)
def C_V1 : ℝ := c.C_per_V + 12 * c.lam_max * max 0 (2 * (c.C_free + 1))
def C_K2 : ℝ := 96 * c.lam_max ^ 2 * (8 * max 0 c.C_tjump + 8)
def v_info : ℝ := max (hmThreshold c.A₀ c.lam_max 0 c.c_skel) (stripMassThreshold c.C_V1 c.C_K2)
def C_diag_per : ℝ := 52 * c.C_t * c.C₀
def C_per : ℝ := 12 * c.lam_max * c.C_diag_per + 96 * c.lam_max ^ 2 * (3 * (2 * c.C_diag_per) * (42 * c.C_t * c.C₀))
def C_com : ℝ := c.C_per + 12 * c.lam_max * (5 * c.A₀) + 96 * c.lam_max ^ 2 * (3 * (5 * c.A₀) * (14 * c.A₀))
def v : ℝ := thermalRefMassV c.v₀ c.D c.v_info c.C_com
def v_low : ℝ := max (hmThreshold c.A₀ c.lam_max 0 c.c_skel) (lowMassRefThreshold c.A₀ c.lam_max)
def v' : ℝ := thermalRefMassVPrime c.v₀ c.D c.v_info c.v_low c.C_com
def a₀ : ℝ := thermalMassSpan0 c.v₀ c.D c.v_info c.v_low c.C_com
def B_Γ : ℝ := (28 * c.A₀ + 4) * (Real.sqrt c.v')⁻¹

def cost := thermalBoundConst c.v₀ c.D c.C_t c.C₀ c.lam_min c.lam_max c.c_skel

end Uniform

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
  {ε b : ℝ} {w : I → ℝ} {c : Uniform}

/-- Finite physical inputs for a single time mesh. The two partition
functions use the same step normalization. The coupling interpolation,
strip and external-field comparisons are explicit obligations. -/
structure GraphData (N : ℕ) [NeZero N] [NeZero (2*N)] (ε b : ℝ)
    (w : I → ℝ) (c : Uniform) where
  M : ℕ
  hM : 2 ≤ M
  even : N = 2 * M
  lam : I → ℝ
  r : I → ℝ
  space : Spatial w c.C₀
  step : 0 < ε
  base : b ∈ Set.Icc (1:ℝ) 2
  period : b = (N:ℝ) * ε
  constant : 16 ≤ c.C_t
  hlam_min_pos : 0 < c.lam_min
  hlam_lo : ∀ i, c.lam_min ≤ lam i
  hlam_hi : ∀ i, lam i ≤ c.lam_max
  hc_skel : 0 ≤ c.c_skel
  hv₀ : 1 ≤ c.v₀
  hr_diff : ∀ i : I, |r i - prodRefBareMass N ε w lam (TimeWalk.heat (N := N) ε) space.kernel c.v₀ (0, i)| ≤ c.D
  Γ_v_fam : ℝ → (ZMod N × I) → (ZMod N × I) → ℝ
  Γ_b_vp_fam : ℝ → (ZMod N × I) → (ZMod N × I) → ℝ
  Γ_2b_vp_fam : ℝ → (ZMod (2 * N) × I) → (ZMod (2 * N) × I) → ℝ
  hΓv_0 : ∀ x y, Γ_v_fam 0 x y = freeResolvent (prodHeat (TimeWalk.heat (N := N) ε) space.kernel) c.v x y
  hΓv_cont : ∀ x y, ContinuousOn (fun t => Γ_v_fam t x y) (Set.Icc 0 1)
  hΓv_skel : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    SkeletonPairEquation (prodWeight N ε w) (prodLapMat N ε space.lap)
    (refBareMass (prodWeight N ε w) (freeResolvent (prodHeat (TimeWalk.heat (N := N) ε) space.kernel) c.v) c.v
    (fun z => t * lam z.2) (fun _ => 0))
    (fun z => t * lam z.2) c.c_skel (Γ_v_fam t)
  hΓb_vp_0 : ∀ x y, Γ_b_vp_fam 0 x y = freeResolvent (prodHeat (TimeWalk.heat (N := N) ε) space.kernel) c.v' x y
  hΓb_vp_cont : ∀ x y, ContinuousOn (fun t => Γ_b_vp_fam t x y) (Set.Icc 0 1)
  hΓb_vp_skel : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    SkeletonPairEquation (prodWeight N ε w) (prodLapMat N ε space.lap)
    (refBareMass (prodWeight N ε w) (freeResolvent (prodHeat (TimeWalk.heat (N := N) ε) space.kernel) c.v') c.v'
    (fun z => t * lam z.2) (fun _ => 0))
    (fun z => t * lam z.2) c.c_skel (Γ_b_vp_fam t)
  hΓ2b_vp_0 : ∀ x y, Γ_2b_vp_fam 0 x y = freeResolvent (prodHeat (TimeWalk.heat (N := 2*N) ε) space.kernel) c.v' x y
  hΓ2b_vp_cont : ∀ x y, ContinuousOn (fun t => Γ_2b_vp_fam t x y) (Set.Icc 0 1)
  hΓ2b_vp_skel : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    SkeletonPairEquation (prodWeight (2 * N) ε w) (prodLapMat (2 * N) ε space.lap)
    (refBareMass (prodWeight (2 * N) ε w) (freeResolvent (prodHeat (TimeWalk.heat (N := 2*N) ε) space.kernel) c.v') c.v'
    (fun z => t * lam z.2) (fun _ => 0))
    (fun z => t * lam z.2) c.c_skel (Γ_2b_vp_fam t)
  G_strip : (Fin (M - 1) × I) → (Fin (M - 1) × I) → ℝ
  hGstrip_nonneg : ∀ x z, 0 ≤ G_strip x z
  hGstrip_symm : ∀ x z, G_strip x z = G_strip z x
  hGstrip_le_Γ : ∀ x z, G_strip x z ≤ Γ_v_fam 1 (TimeWalk.embedT N x.1, x.2) (TimeWalk.embedT N z.1, z.2)
  hGstrip_loss : ∀ x : Fin (M - 1) × I,
    Γ_v_fam 1 (TimeWalk.embedT N x.1, x.2) (TimeWalk.embedT N x.1, x.2) - G_strip x x ≤
    (2 * (26 * c.C_t * c.C₀ + 1)) / min (stripTime M ε x.1) ((b / 2) - stripTime M ε x.1)
  hGstrip_skel1 : let r_bv := fun i => prodRefBareMass N ε w lam (TimeWalk.heat (N := N) ε) space.kernel c.v (0, i)
    ∀ y x : Fin (M - 1) × I,
    stripOp hM space.lap r_bv lam G_strip ε w (stripExtZero hM (fun u => G_strip u y)) x ≤
    if x = y then (ε * w y.2)⁻¹ else 0
namespace GraphData
variable (u : GraphData N ε b w c)

/-- The bound in the slice comparison, evaluated at the two facing
interior layers. It has no adjustable scalar normalization. -/
def I_YZ_v : ℝ :=
  2 * ε⁻¹ ^ 2 * ∑ i : I, ∑ j : I,
    w i * w j * u.G_strip (⟨0, by have := u.hM; omega⟩, i)
      (⟨u.M - 2, by have := u.hM; omega⟩, j) * u.Γ_v_fam 1 (0, i) ((u.M : ZMod N), j)

def hf : PeriodDoublingFolding (N := N) ε b (TimeWalk.heat ε) (TimeWalk.circle ε)
    (TimeWalk.heat ε) (TimeWalk.circle ε) c.C_t :=
  TimeWalk.periodDoublingFolding_of_le (by have := u.hM; have := u.even; omega)
    u.step u.base u.period u.constant

def start (i : I) := prodRefBareMass N ε w u.lam (TimeWalk.heat (N := N) ε) u.space.kernel c.v (0,i)

theorem first : TimeAction N ε w u.lam u.space.lap :=
  ⟨u.hf.hpt1.hN,u.hf.hpt1.hε,u.space.heat.hw,
    fun i => u.hlam_min_pos.trans_le (u.hlam_lo i),u.space.heat.hLx⟩

theorem second : TimeAction (2*N) ε w u.lam u.space.lap :=
  ⟨u.hf.hpt2.hN,u.hf.hpt2.hε,u.space.heat.hw,
    fun i => u.hlam_min_pos.trans_le (u.hlam_lo i),u.space.heat.hLx⟩

def Z_b := u.first.Z u.start u.r
def Z_2b := u.second.Z u.start u.r
def G_b := u.first.G u.start u.r
def G_2b := u.second.G u.start u.r

theorem hZb_pos (s : ℝ) (_ : s ∈ Set.Icc (0:ℝ) 1) : 0 < u.Z_b s :=
  u.first.pos u.start u.r s

theorem hZ2b_pos (s : ℝ) (_ : s ∈ Set.Icc (0:ℝ) 1) : 0 < u.Z_2b s :=
  u.second.pos u.start u.r s

def rangeAt {J : ℕ} [NeZero J] (q : ℝ → ZMod J → ZMod J → ℝ) (s : ℝ) : Prop :=
  ∀ i : I, 0 ≤ prodRefBareMass J ε w u.lam q u.space.kernel c.v' (0, i) -
    ((1 - s) * u.start i + s * u.r i) ∧
    prodRefBareMass J ε w u.lam q u.space.kernel c.v' (0, i) -
      ((1 - s) * u.start i + s * u.r i) ≤ c.a₀

def compareAt {J : ℕ} [NeZero J] (q : ℝ → ZMod J → ZMod J → ℝ)
    (Γ G : (ZMod J × I) → (ZMod J × I) → ℝ) :=
  PositiveField (prodWeight J ε w) (fun z => u.lam z.2)
    (prodRefBareMass J ε w u.lam q u.space.kernel c.v')
    (prodLapMat J ε u.space.lap) Γ G c.lam_min c.lam_max c.a₀

theorem low {J : ℕ} [NeZero J] {q : ℝ → ZMod J → ZMod J → ℝ}
    {d : ZMod J → ZMod J → ℝ} {s : ℝ}
    {Γ : ℝ → (ZMod J × I) → (ZMod J × I) → ℝ}
    {G : (ZMod J × I) → (ZMod J × I) → ℝ}
    (ht : PeriodicTimeHeat ε q d c.C_t)
    (hu : ∀ x y, Γ 0 x y = freeResolvent (prodHeat q u.space.kernel) c.v' x y)
    (hc : ∀ x y, ContinuousOn (fun t => Γ t x y) (Set.Icc 0 1))
    (hs : ∀ t ∈ Set.Icc (0:ℝ) 1,
      SkeletonPairEquation (prodWeight J ε w) (prodLapMat J ε u.space.lap)
        (refBareMass (prodWeight J ε w) (freeResolvent (prodHeat q u.space.kernel) c.v') c.v'
          (fun z => t * u.lam z.2) (fun _ => 0))
        (fun z => t * u.lam z.2) c.c_skel (Γ t))
    (hr : u.rangeAt q s) (f : u.compareAt q (Γ 1) G) (i : I) :
    |G (0,i) (0,i) - Γ 1 (0,i) (0,i)| ≤ lowMassDiagConst c.lam_min c.B_Γ c.a₀ := by
  have hv : c.v_low ≤ c.v' := (le_max_right _ _).trans (le_max_left _ _)
  exact PositiveField.reference (I := ZMod J × I) (G := G) (k := fun z : ZMod J × I => u.lam z.2)
    (prodHeat_is_MarkovHeatSemigroup ht u.space.heat)
    u.hlam_min_pos (fun z => u.hlam_lo z.2)
    (fun z => u.hlam_hi z.2) u.hc_skel hv hu hc hs ((hr i).1.trans (hr i).2) f (0,i)

end GraphData

/-- The spin comparisons in a uniform positive field and the two trace
inequalities are the remaining inputs after the finite action is fixed. -/
structure Discrete (N : ℕ) [NeZero N] [NeZero (2*N)] (ε b : ℝ)
    (w : I → ℝ) (c : Uniform) extends GraphData N ε b w c where
  htrace_ref : 2 * Real.log (toGraphData.Z_b 0) - Real.log (toGraphData.Z_2b 0) ≤
    2 * toGraphData.I_YZ_v
  htrace_phys : 0 ≤ 2 * Real.log (toGraphData.Z_b 1) - Real.log (toGraphData.Z_2b 1)
  field : ∀ s ∈ Set.Ioo (0:ℝ) 1, toGraphData.rangeAt (TimeWalk.heat (N := N) ε) s →
    toGraphData.compareAt (TimeWalk.heat (N := N) ε) (Γ_b_vp_fam 1) (toGraphData.G_b s)
  field' : ∀ s ∈ Set.Ioo (0:ℝ) 1, toGraphData.rangeAt (TimeWalk.heat (N := 2*N) ε) s →
    toGraphData.compareAt (TimeWalk.heat (N := 2*N) ε) (Γ_2b_vp_fam 1) (toGraphData.G_2b s)

set_option maxHeartbeats 900000 in
theorem Discrete.estimate (u : Discrete N ε b w c) :
    2 * Real.log (u.Z_b 1) - Real.log (u.Z_2b 1) ∈
      Set.Icc 0 (c.cost * ∑ i : I, w i) :=
  fr_thermal (ε := ε) (b := b) (w := w) (C_t := c.C_t) (C₀ := c.C₀)
    (lam_min := c.lam_min) (lam_max := c.lam_max) (c_skel := c.c_skel) (v₀ := c.v₀)
    (D := c.D)
    (lam := u.lam) (r := u.r) (L_x := u.space.lap)
    (p_t1 := (TimeWalk.heat (N := N) ε)) (d1 := (TimeWalk.circle (N := N) ε)) (p_t2 := (TimeWalk.heat (N := 2*N) ε))
    (d2 := (TimeWalk.circle (N := 2*N) ε)) (p_x := u.space.kernel) (embedT := TimeWalk.embedT N)
    (Γ_v_fam := u.Γ_v_fam) (Γ_b_vp_fam := u.Γ_b_vp_fam) (Γ_2b_vp_fam := u.Γ_2b_vp_fam)
    (G_strip := u.G_strip) (I_YZ_v := u.I_YZ_v) (Z_b := u.Z_b)
    (Z_2b := u.Z_2b) (G_b := u.G_b) (G_2b := u.G_2b)
    u.hM u.even
    u.hf u.space.heat u.hlam_min_pos u.hlam_lo
    u.hlam_hi u.hc_skel u.hv₀ u.hr_diff
    (TimeWalk.embedT_inj u.even) (TimeWalk.embedT_dist u.even u.step)
    (TimeWalk.antipode_d1 u.even u.period) u.hΓv_0
    u.hΓv_cont u.hΓv_skel u.hΓb_vp_0 u.hΓb_vp_cont
    u.hΓb_vp_skel u.hΓ2b_vp_0 u.hΓ2b_vp_cont u.hΓ2b_vp_skel
    u.hGstrip_nonneg u.hGstrip_symm u.hGstrip_le_Γ u.hGstrip_loss
    u.hGstrip_skel1 le_rfl u.hZb_pos u.hZ2b_pos
    u.htrace_ref u.htrace_phys (u.first.cont u.start u.r) (u.second.cont u.start u.r)
    (fun s _ => u.first.deriv u.start u.r s) (fun s _ => u.second.deriv u.start u.r s)
    (fun s _ => u.first.station u.start u.r s) (fun s _ => u.second.station u.start u.r s)
    (fun s hs hr => u.low u.hf.hpt1 u.hΓb_vp_0 u.hΓb_vp_cont u.hΓb_vp_skel hr
      (u.field s hs hr))
    (fun s hs hr => u.low u.hf.hpt2 u.hΓ2b_vp_0 u.hΓ2b_vp_cont u.hΓ2b_vp_skel hr
      (u.field' s hs hr))

end Ordered.Thermal
end
