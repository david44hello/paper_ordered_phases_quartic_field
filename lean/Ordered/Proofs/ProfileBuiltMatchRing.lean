-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchAttach
public import Ordered.Proofs.LatitudeGeoRingCubeProfile
public import Ordered.Proofs.LatitudeGeoZoneRing

/-! The physical graph of a ring grid with a Lipschitz test, and the energy of its coupling. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying Charts Charts.Latitude

variable (Q : Charts.Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < Q.period)
    {n : ℕ} (H : Model n Q.R Q.period) (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m]

def matchSlope (Λ : ℝ) : ℝ := slope (Q.lam * max 1 (Λ/5)) (slopeBound Q hℓ hT)

theorem match_ring_energy {Λ : ℝ} (hΛ : 0 ≤ Λ) {q : ℝ → ℝ} (hq : Q.LipProfile Λ q) (hN : 2 ≤ g.N) :
    ((H.native g).change (profileFactor Q hℓ hT g)).energy (profileK Q hℓ hT g q) ≤
      25 * (matchSlope Q hℓ hT Λ ^ 2 * (Q.period * (4*π*Q.R^2))) := by
  let F := physicalClock Q g hℓ hT
  let Z := H.space g (le_refl spatialConstant)
  let M := ScaleEvolution.Physical.meshOf (H.S g).weight (H.spatialLap g)
  have hv : M.Valid := ScaleEvolution.Physical.mesh_valid Z.heat.hw Z.heat.hLx
  have hl := Q.hlam
  have hm : 1 ≤ max 1 (Λ/5) := le_max_left _ _
  have hm' : Λ ≤ 5 * max 1 (Λ/5) := by
    have := le_max_right 1 (Λ/5)
    linarith
  let t := fun i : Fin g.N => Q.instant (cyclicIndex g.N i)
  let k := fun i : Fin g.N => Q.lam * q (t i) / F.value i
  have he (i) : |k i - k (tick g.N i)| ≤ matchSlope Q hℓ hT Λ * g.e := by
    have hr (j) := hq.range (t j) (Q.instant_mem _)
    have hd := hq.circle hΛ (cyclicIndex g.N i) (cyclicIndex g.N (tick g.N i))
    have hw : Q.dt g.N = g.e := lattice_width Q g
    have hs := tick_distance g.he i
    rw [hw] at hd
    refine ratio_step ?_ ?_ (F.range i).1 (F.range _).1 (F.step i)
    · rw [← mul_sub,abs_mul,abs_of_pos hl]
      have h₁ := hd.trans (mul_le_mul_of_nonneg_left hs hΛ)
      calc _ ≤ Q.lam * (5 * max 1 (Λ/5) * g.e) := mul_le_mul_of_nonneg_left
            (h₁.trans (mul_le_mul_of_nonneg_right hm' g.he.le)) hl.le
        _ = _ := by ring
    · rw [abs_of_nonneg (mul_nonneg hl.le (zero_le_one.trans (hr _).1))]
      calc _ ≤ Q.lam * 5 := mul_le_mul_of_nonneg_left (hr _).2 hl.le
        _ ≤ _ := by nlinarith
  have hr := H.native_valid g hN Q.period_lower
  refine (hr.energy_change zero_le_one (by norm_num : (0:ℝ) ≤ 25)
    (f := F.factor) (fun i => F.range i.1) _).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hvol : Q.period * (4*π*Q.R^2) = ∑ i, (H.native g).w i := (H.native_total g).symm
  rw [hvol]
  have hk : profileK Q hℓ hT g q = fun x : IndexAt n g => k x.1 := by
    funext y
    rw [profileK,profile_time Q g y]
    rfl
  rw [hk]
  change (timeMesh (H.S g).weight (H.spatialLap g) g.N g.e).energy (fun x => k x.1) ≤ _
  rw [time_energy_eq _ _ _ _ g.he k]
  exact Charts.Mesh.time_energy (tick g.N) hv g.he k he

/-- Numerical bounds for all ring graphs with tests of Lipschitz constant Λ. -/
structure MatchCaps (Λ d a b : ℝ) : Prop where
  lip : 0 ≤ Λ
  heat : 8 * √(ScaleEvolution.Conformal.costNash (4*16*spatialConstant)) ≤ a
  volume : 25^3 * (Q.period * (4*π*Q.R^2)) ≤ d
  lower : 0 < b
  base : b*25 ≤ Q.lam
  upper : Q.lam*5 ≤ d
  energy : 25 * (matchSlope Q hℓ hT Λ ^ 2 * (Q.period * (4*π*Q.R^2))) ≤ d

variable [NeZero n] {Λ d a b : ℝ} (C : MatchCaps Q hℓ hT Λ d a b)

/-- The ring grid with the coupling and the exact residual of the test q. -/
def matchRing (hN : 2 ≤ g.N) {q : ℝ → ℝ} (hq : Q.LipProfile Λ q)
    (hr : ∀ y, |profileResidual Q hℓ hT H g hN q y| ≤ d) :
    ScaleEvolution.Grid (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT)) d a b where
  I := IndexAt n g
  mesh := {
    G := (H.native g).change (profileFactor Q hℓ hT g)
    valid := profile_valid Q hℓ hT H g hN
    heat := by
      let _ : DecidableEq (IndexAt n g) := Classical.typeDecidableEq _
      exact ScaleEvolution.Conformal.changed_heat (H.native_valid g hN Q.period_lower)
        (H.native_markov Q.period_lower g hN) (profileFactor_range Q hℓ hT g) C.heat
    k := profileK Q hℓ hT g q
    residual := profileResidual Q hℓ hT H g hN q
    lower := C.lower
    lam i := by
      have hf := profileFactor_range Q hℓ hT g i
      have hr := hq.range _ (Q.instant_mem (position Q g n i).1)
      rw [← profile_time Q g i] at hr
      refine (le_div_iff₀ (zero_lt_one.trans_le hf.1)).mpr ?_
      exact (mul_le_mul_of_nonneg_left hf.2 C.lower.le).trans (C.base.trans
        (le_mul_of_one_le_right Q.hlam.le hr.1))
    upper i := (profileK_range Q hℓ hT g hq i).2.trans C.upper
    mass := hr
    vol := by
      have hv := ((H.native_valid g hN Q.period_lower).mass_change zero_le_one
        (profileFactor_range Q hℓ hT g) (v := fun _ => 1) (fun _ => zero_le_one)).2
      have hvol : ∑ i, (H.native g).w i = Q.period * (4*π*Q.R^2) := H.native_total g
      simp only [Mesh.mass,mul_one,hvol] at hv
      exact hv.trans C.volume
    energy := (match_ring_energy Q hℓ hT H g C.lip hq hN).trans C.energy }
  cells := placement Q H g hℓ hT

end Ordered.RingModes.Model
end
