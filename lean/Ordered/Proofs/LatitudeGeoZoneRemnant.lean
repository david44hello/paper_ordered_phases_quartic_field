-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoZoneWalk
public import Ordered.Proofs.LatitudeGeoRingCubeProfileLimit

/-! The ring remainder of `RingModel` is the residual of the native ring grid, for any profile. So the uniform bound for Lipschitz profiles holds for it. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying Charts Charts.Latitude

variable (Q : Charts.Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < Q.period)

/-- A native model for given counts. Its couplings are not used. -/
def bareModel (Q : Charts.Physical) {n : ℕ} (hn : 2 ≤ n) : Model n Q.R Q.period where
  rings := hn
  radius := Q.hR
  period := Q.period_pos
  L _ := 1
  d _ := 0
  lower := 1
  upper := 1
  positive := one_pos
  bounds _ := ⟨le_rfl,le_rfl⟩

def bareGrid (Q : Charts.Physical) (m N : ℕ) [NeZero m] [NeZero N]
    (h : Q.dt N ≤ Q.R * (2*π/m)) : Grid Q.period Q.R where
  m := m
  N := N
  e := Q.dt N
  hm := NeZero.pos m
  hN := NeZero.pos N
  he := Q.dt_pos N
  period := Q.full_period N
  aspect := h

variable {n : ℕ} (H : Model n Q.R Q.period) (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m]

theorem line_nearest (hN : 3 ≤ g.N) (y : IndexAt n g) :
    (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).line.F (position Q g n y) (position Q g n y) 0 =
      (H.S g).v y.2 := by
  have ho : Winding.offset y.1 y.1 = 0 := by
    unfold Winding.offset
    split_ifs <;> omega
  rw [H.variance_wrap,wrap_ring Q H g,ho,add_zero]
  change (Q.ring_valid n g.m g.N).image TimeLift.edges _ _
    (0 + TimeLift.edges (position Q g n y) (position Q g n y)) = _
  rw [show TimeLift.edges (position Q g n y) (position Q g n y) = 0 from TimeLift.self _,add_zero]
  exact Q.walk_image H.rings g.m hN _ _ 0

theorem line_cubes (hN : 3 ≤ g.N) (y : IndexAt n g) :
    (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).line.cube (Q.ring n g.m g.N)
      (position Q g n y) = H.Jg g unitWeight y.2.1 0 := by
  rw [H.line_row]
  refine ((Q.ring_valid n g.m g.N).line_cube TimeLift.edges TimeLift.edges _).trans ?_
  rw [← (position Q g n).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [wrap_cubes Q H g y z,volume_match Q H g z]
  simp_rw [Q.walk_image H.rings g.m hN]

/-- The two forms of the ring remainder agree. -/
theorem ring_remainder (hN : 2 ≤ g.N) (hN' : 3 ≤ g.N) (q : ℝ → ℝ) (y : IndexAt n g) :
    (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).e Q (fun x => q (Q.instant x.1))
      (position Q g n y) = profileResidual Q hℓ hT H g hN q y := by
  let R := Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N
  let u := fun x : ZMod g.N × Sites n g.m => q (Q.instant x.1)
  let G := (H.native g).change (profileFactor Q hℓ hT g)
  have r := changed_relabel Q H g hℓ hT
  have hk (z : IndexAt n g) : R.k Q u (position Q g n z) = profileK Q hℓ hT g q z :=
    (congrFun (profileK_ring Q hℓ hT g q) z).symm
  have hrow : R.mesh.row R.C (R.k Q u) (position Q g n y) =
      G.row (profileC Q hℓ hT H g hN) (profileK Q hℓ hT g q) y := by
    rw [Charts.Mesh.row,Charts.Mesh.row,← (position Q g n).sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hk,profileC_ring Q hℓ hT H g hN]
    exact congrArg (fun s => s * profileK Q hℓ hT g q z *
      R.C (position Q g n y) (position Q g n z) ^ 3) (r.mass z).symm
  have hp : R.base.pot R.f (position Q g n y) =
      (H.native g).pot (profileFactor Q hℓ hT g) y :=
    ((native_relabel Q H g).pot R.f y).symm
  have hs := G.split_bracket (profileC Q hℓ hT H g hN) (profileK Q hℓ hT g q) y
    (H.Jg g unitWeight y.2.1 0)
  unfold profileResidual
  dsimp only
  rw [← hs,← hrow,profile_time Q g y,← hp,← line_nearest Q hℓ hT H g hN',
    ← line_cubes Q hℓ hT H g hN',profileC_ring Q hℓ hT H g hN,← hk y]
  rfl

end Ordered.RingModes.Model

namespace Ordered.Charts.Physical
open RingModes RingModes.Model

/-- The ring remainder with q(t_i) in place of the profile, uniformly in q. -/
theorem ring_bound_profile (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) (Λ : ℝ) :
    ∃ (d₀ : ℝ) (N₀ : ℕ), ∀ (n m N : ℕ) [NeZero m] [NeZero N],
      2 ≤ n → N₀ ≤ N → P.dt N ≤ P.R * (2*π/m) → ∀ q : ℝ → ℝ, P.LipProfile Λ q →
      ∀ i, |(P.ringModel (P.smoothFactor ℓ hℓ hT) n m N).e P (fun x => q (P.instant x.1)) i| ≤ d₀ := by
  obtain ⟨d₀,N₀,h⟩ := RingModes.Model.profile_bound P hℓ hT Λ
  refine ⟨d₀,max 3 N₀,fun n m N _ _ hn hN ha q hq i => ?_⟩
  have h3 : 3 ≤ N := (le_max_left _ _).trans hN
  have h2 : 2 ≤ N := by omega
  let g := bareGrid P m N ha
  let _ : NeZero g.N := ‹NeZero N›
  let _ : NeZero g.m := ‹NeZero m›
  let H := bareModel P hn
  obtain ⟨y,rfl⟩ := (position P g n).surjective i
  have he := ring_remainder P hℓ hT H g h2 h3 q y
  exact (congrArg abs he).trans_le (h H g h2 ((le_max_right _ _).trans hN) q hq y)

end Ordered.Charts.Physical
end
