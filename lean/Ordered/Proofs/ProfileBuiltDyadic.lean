-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltDyadicCuts
public import Ordered.Proofs.ProfileBuiltDyadicRows

/-! The dyadic tori satisfy all requirements of the reflection argument. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature

variable {lam mu : ℝ}

theorem mesh_limit : Tendsto QuarticField.mesh atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)
  exact h

/-- A sequence of dyadic tori in the form used for the common limits. -/
def dyadicRun {H : ℝ} {D : ℕ → Dilation H 1} (T : ∀ i, Torus (D i)) {l : ℕ → ℕ} (hT : ∀ i, Dyadic (T i) (l i))
    (hl : Tendsto l atTop atTop) {κ β : ℝ} {k r : ℕ → ℝ} (hk : ∀ i, 0 < k i)
    (h₁ : Tendsto k atTop (𝓝 κ)) (h₂ : Tendsto r atTop (𝓝 β)) : CubicRun H κ β where
  n i := (D i).n
  m i := (T i).m
  ε i := (T i).ε
  G i := (D i).big
  E i := (D i).E
  label i := (T i).label
  T i := (hT i).torus
  side i := (T i).size
  limit := (mesh_limit.comp hl).congr fun i => (hT i).step.symm
  k := k
  r := r
  pos := hk
  coupling := h₁
  mass := h₂

theorem dyadic_all (hl : 0 < lam) (L : Lattices lam mu) (N : ℕ)
    (hT : ∀ n, ∃ T : Torus (cubeGrid L (show (0:ℝ) < 2^N by positivity) n), Dyadic T (n+1))
    (n₀ : ℕ) : ∃ P : Cubes L (show (0:ℝ) < 2^N by positivity),
      ∀ i, P.index i = i+n₀ ∧ Dyadic (P.T i) (i+n₀+1) := by
  have hH0 : (0:ℝ) < 2^N := by positivity
  have hH : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  choose S hS using hT
  let T (i : ℕ) := S (i+n₀)
  have hD (i) : Dyadic (T i) (i+n₀+1) := hS (i+n₀)
  have hi : Tendsto (fun i => i+n₀+1) atTop atTop := (tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat n₀)
  have hε : Tendsto (fun i => (T i).ε) atTop (𝓝 0) := (mesh_limit.comp hi).congr fun i => (hD i).step.symm
  have ratio_pos {a : ℝ} (ha : a ∈ ratios) : 0 < a := (by norm_num : (0:ℝ) < 1/5).trans_le ha.1
  have hz (i) : NeZero (2*(T i).m) := (T i).nz
  let cell (i) := Dyadic.cells (N := 2*(T i).m) (T i).positive (T i).size (Dvd.intro _ rfl)
  refine ⟨{
    index := fun i => i+n₀
    refine := tendsto_add_atTop_nat n₀
    T := T
    step := hε
    cuts := fun i => cubic_cuts hl mu (T i) (hD i).torus
    hl := hl
    row := fun j => ?_
    scale := fun φ hφ q hq a ha ht => ?_
    cells := cell
    centers := ?_ },fun i => ⟨rfl,hD i⟩⟩
  · obtain ⟨s,hs⟩ := CubicRun.rows hH
    exact ⟨s j,hs (dyadicRun T hD hi (κ := 1) (β := 0) (k := fun _ => 1) (r := fun _ => 0)
      (fun _ => one_pos) tendsto_const_nhds tendsto_const_nhds) j⟩
  · have hφ' : Tendsto (fun i => φ i+n₀+1) atTop atTop := hi.comp hφ.tendsto_atTop
    have ha0 := ratio_pos ha
    have hc : ContinuousAt (fun q => dFlat lam mu q/2) a := by
      unfold dFlat
      fun_prop (disch := exact ha0.ne')
    let X := dyadicRun (fun i => T (φ i)) (fun i => hD (φ i)) hφ' (k := fun i => lam*q i)
      (r := fun i => dFlat lam mu (q i)/2) (fun i => mul_pos hl (ratio_pos (hq i)))
      (ht.const_mul lam) (hc.tendsto.comp ht)
    let Y := dyadicRun (fun i => T (φ i)) (fun i => hD (φ i)) hφ' (κ := lam*a) (β := dFlat lam mu a/2)
      (k := fun _ => lam*a) (r := fun _ => dFlat lam mu a/2) (fun _ => mul_pos hl ha0)
      tendsto_const_nhds tendsto_const_nhds
    exact CubicRun.matched hH (mul_pos hl ha0) X Y
  · have hc := Dyadic.centers (H := (2:ℝ)^N) (N := fun i => 2*(T i).m) (fun i => (T i).positive)
      (fun i => (T i).size) hε
    filter_upwards [hc] with z hz'
    have h : Tendsto (fun i => WithLp.ofLp ((T i).pos ((cell i).pick z))) atTop (𝓝 (WithLp.ofLp z)) := by
      refine tendsto_pi_nhds.mpr fun d => (hz' d).congr fun i => ?_
      refine Eq.trans ?_ ((hD i).pos _ d).symm
      exact congrArg (_ * ·) (hD i).step
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _).comp h

end Ordered.Profile.Built
end
