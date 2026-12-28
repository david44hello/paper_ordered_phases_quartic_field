-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoConventions
public import Ordered.Proofs.ThermalInfoCore
public import Ordered.Proofs.ThermalInfoDSS

/-! Sections 7–8. Mutual information of the actual antipodal law.

`time_bound` starts with a TimeAction, so it does not take a GraphData
information field as input. `hmi_dom` uses only two physical pair
identifications and the external finite-spin Ding–Song–Sun comparison.
The information is taken under the actual endpoint law. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

variable {I : Type} [Fintype I] [DecidableEq I] {N M : ℕ} [NeZero N]
    {ε b : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}

omit [DecidableEq I] in
/-- Boundary rows of the zero-field strip in the original indexing.
All M−1 interior slices remain random. -/
def trueStrip (D : Action I) (hM : 2 ≤ M) (i j : I) :=
  ∫ u, u ⟨0,by omega⟩ i * u ⟨M-2,by omega⟩ j ∂D.bridge (M-1) (0,0)

omit [DecidableEq I] in
theorem trueStrip_eq (D : Action I) (hM : 2 ≤ M) (i j : I) :
    trueStrip D hM i j = Strip.zeroPair D (M-2) i j := by
  obtain _ | (_ | m) := M
  · omega
  · omega
  rfl

/-- Direct version for an arbitrary time-independent action, with the
upper bound in terms of the true strip and circle two-point functions. -/
theorem time_bound (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)
    (hM : 2 ≤ M) (hn : N = 2*M) (dss : DingSongSun (Fin (M-1) × I)) :
    (information (observed a d r s M).toMeasure).toReal ≤
      2 * ε⁻¹ ^ 2 * ∑ i, ∑ j, w i * w j * trueStrip (ofTime a d r s) hM i j *
        a.G d r s (0,i) ((M : ZMod N),j) := by
  have he : M-2+1 = M-1 := by omega
  have hn' : N = M-2+2+(M-2+2) := by omega
  have hd : DingSongSun (Strip.Site I (M-2)) := by unfold Strip.Site; rw [he]; exact dss
  have h := finite a d r s hn' (Strip.domination hn' a d r s hd)
  rw [Nat.sub_add_cancel hM,he] at h
  rw [observed_even a d r s (by omega : 0 < M) hn, Action.information_eq _ _ |>.2]
  simp_rw [trueStrip_eq]
  exact h

variable [NeZero (2*N)] {c : Uniform} (u : GraphData N ε b w c)

theorem stripPair_eq (i j : I) :
    stripPair u i j = trueStrip (referenceAction u) u.hM i j :=
  (trueStrip_eq _ _ _ _).symm

theorem antipodalPair_eq (i j : I) :
    antipodalPair u i j =
      ∫ x, x (0,i) * x ((u.M : ZMod N),j) ∂(probability u.first u.start u.r 0).toMeasure :=
  (Gibbs.second u.first u.start u.r 0 _ _).symm

/-- This uses no comparison or identification involving the scalar
`u.I_YZ_v`. -/
theorem actual_bound (dss : DingSongSun (Fin (u.M-1) × I)) :
    sliceInfo u ≤ 2 * ε⁻¹ ^ 2 * ∑ i, ∑ j,
      w i * w j * stripPair u i j * antipodalPair u i j := by
  simp_rw [stripPair_eq]
  exact time_bound u.first u.start u.r 0 u.hM u.even dss

/-- The exact analogue of the thermal information field for the
actual finite interacting measure. Only entries appearing in this sum
are required from the two supplied tables. -/
theorem hmi_dom (dss : DingSongSun (Fin (u.M-1) × I))
    (hs : StripEntries u) (hc : CircleEntries u) :
    sliceInfo u ≤ 2 * ε⁻¹ ^ 2 * ∑ i, ∑ j,
      w i * w j * u.G_strip (⟨0,by have := u.hM; omega⟩,i) (⟨u.M-2,by have := u.hM; omega⟩,j) *
        u.Γ_v_fam 1 (0,i) ((u.M : ZMod N),j) := by
  have h := actual_bound u dss
  unfold StripEntries at hs
  unfold CircleEntries at hc
  simp_rw [hs,hc] at h
  exact h

end Ordered.ThermalInfo
end
