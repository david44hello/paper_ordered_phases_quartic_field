-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoRectangle

/-! Apply the finite information argument to the physical mass
and indexing conventions of the thermal graph. Only the facing rows
and the actual antipodal entries have to be identified. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
  {ε b : ℝ} {w : I → ℝ} {c : Uniform} (u : GraphData N ε b w c)

def referenceAction := ofTime u.first u.start u.r 0

def stripPair (i j : I) := Strip.zeroPair (referenceAction u) (u.M-2) i j

def antipodalPair (i j : I) := u.G_b 0 (0,i) ((u.M : ZMod N),j)

def StripEntries : Prop :=
  ∀ i j, stripPair u i j =
    u.G_strip (⟨0,by have := u.hM; omega⟩,i) (⟨u.M-2,by have := u.hM; omega⟩,j)

def CircleEntries : Prop :=
  ∀ i j, antipodalPair u i j = u.Γ_v_fam 1 (0,i) ((u.M : ZMod N),j)

theorem actual (hd : Strip.DSS (referenceAction u) (u.M-2)) :
    sliceInfo u ≤ 2 * ε⁻¹ ^ 2 * ∑ i, ∑ j,
      w i * w j * stripPair u i j * antipodalPair u i j := by
  have hn : N = u.M-2+2+(u.M-2+2) := by have := u.even; have := u.hM; omega
  have h := finite u.first u.start u.r 0 (m := u.M-2) hn hd
  have hm : u.M-2+2 = u.M := Nat.sub_add_cancel u.hM
  have hk : u.M-2+1 = u.M-1 := by have := u.hM; omega
  rw [hm,hk] at h
  rw [sliceInfo_eq]
  exact h

theorem hmi_of_strip (hd : Strip.DSS (referenceAction u) (u.M-2))
    (hs : StripEntries u) (hc : CircleEntries u) :
    sliceInfo u ≤ 2 * ε⁻¹ ^ 2 * ∑ i, ∑ j,
      w i * w j * u.G_strip (⟨0,by have := u.hM; omega⟩,i) (⟨u.M-2,by have := u.hM; omega⟩,j) *
        u.Γ_v_fam 1 (0,i) ((u.M : ZMod N),j) := by
  have h := actual u hd
  unfold StripEntries at hs
  unfold CircleEntries at hc
  simp_rw [hs,hc] at h
  exact h

end Ordered.ThermalInfo
end
