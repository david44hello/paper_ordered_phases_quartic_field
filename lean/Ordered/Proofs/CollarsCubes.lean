-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsBoxChain
public import Ordered.Proofs.Curvature
public import Ordered.Proofs.ThermalAll

/-! Section 21. The input to the finite-size argument consists of
the two limiting pressures on cubes with the common infinite-lattice
prescription. Neither a trace estimate nor intermediate pressures are
required. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Ordered.Collars
open Thermal Curvature

variable {H lam mu a : ℝ} {n : ℕ}

namespace Side

def mesh (hH : 2 ≤ H) (i : ℕ) : Side H := by
  let m := i+2
  let b := H / (⌊H⌋₊:ℝ)
  have h : (1:ℝ) ≤ H := one_le_two.trans hH
  have hn : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using h)
  have hp : 0 < (⌊H⌋₊:ℝ) := Nat.cast_pos.mpr hn
  have hm : 2 ≤ m := by unfold m; omega
  have h0 : 0 < m := by omega
  have h1 : m ≤ ⌊H⌋₊*m := Nat.le_mul_of_pos_left m hn
  let ε := b / ((2*m:ℕ):ℝ)
  have he : ((2*m:ℕ):ℝ)*ε = b := by unfold ε; field_simp
  have hb : b ∈ Icc (1:ℝ) 2 := by
    unfold b
    refine ⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
    · rw [one_mul]
      exact Nat.floor_le (zero_le_one.trans h)
    · have h' : (1:ℝ) ≤ ⌊H⌋₊ := by exact_mod_cast hn
      linarith [Nat.lt_floor_add_one H]
  refine ⟨⌊H⌋₊*m-1,m,ε,hm,div_pos (zero_lt_one.trans_le hb.1) (by positivity),
    he.symm ▸ hb,by omega,?_,hH⟩
  rw [Nat.sub_add_cancel (show 1 ≤ ⌊H⌋₊*m by omega),
    show 2*(⌊H⌋₊*m) = ⌊H⌋₊*(2*m) by ring,Nat.cast_mul,mul_assoc,he]
  unfold b; field_simp

end Side

def gas (hl : 0 < lam) (mu : ℝ) (ha : a ∈ ratios) :
    PairGas (lam*(1/5)) (lam*5) (flatResidualMassBound lam mu (1/5) 5) where
  k := lam*a
  d := flatResidualMass lam mu a
  base := lam
  origin := flatResidualMass lam mu 1
  pos := by positivity
  test := ⟨mul_le_mul_of_nonneg_left ha.1 hl.le,mul_le_mul_of_nonneg_left ha.2 hl.le⟩
  unit := ⟨by linarith, by linarith⟩
  test_d := abs_flatResidualMass_le (by norm_num) ha.1 ha.2
  unit_d := abs_flatResidualMass_le (by norm_num) (by norm_num) (by norm_num)

def boxCost (lam mu : ℝ) :=
  PairGas.charge (lam*(1/5)) (lam*5) (flatResidualMassBound lam mu (1/5) 5)

def CubesAt (P : ℝ → ℝ → ℝ) (hl : 0 < lam) (mu : ℝ) (ha : a ∈ ratios)
    (hH : 2 ≤ H) (n : ℕ) [NeZero n] : Prop :=
  ∃ s : ℕ → ℝ,
    Tendsto (fun i => (Side.mesh hH i).start (gas hl mu ha) (s i)) atTop (𝓝 (P H a)) ∧
    Tendsto (fun i => (Side.mesh hH i).finish (gas hl mu ha) (s i) n) atTop (𝓝 (P (n*H) a))

theorem CubesAt.rectangles {P : ℝ → ℝ → ℝ} {hl : 0 < lam} {ha : a ∈ ratios}
    {hH : 2 ≤ H} [NeZero n] (h : CubesAt P hl mu ha hH n)
    (z : Geometry.Prediction) (t : ThermalInfo.Signed) :
    let C := boxCost lam mu
    ∃ u v w r : ℕ → ℝ, Tendsto u atTop (𝓝 (P H a)) ∧
      Tendsto r atTop (𝓝 (P (n*H) a)) ∧
      ∀ᶠ i in atTop, Nonempty (Rectangle n H C (u i) (v i)) ∧
        Nonempty (Rectangle n H C (v i) (w i)) ∧ Nonempty (Rectangle n H C (w i) (r i)) := by
  obtain ⟨s,hu,hr⟩ := h
  exact ⟨_,(fun i => (Side.mesh hH i).first (gas hl mu ha) (s i) n),
    (fun i => (Side.mesh hH i).second (gas hl mu ha) (s i) n),_,hu,hr,
    Eventually.of_forall fun i => (Side.mesh hH i).chain (gas hl mu ha) (s i) n z t⟩

end Ordered.Collars
end
