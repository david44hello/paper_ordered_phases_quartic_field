-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinDSS

/-! A single signed-source comparison, in the finite ferromagnet
convention of DSS, suffices for every graph. In the time model the
endpoint identifications can both be expressed with TimeAction.G. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.TruePair

/-- The finite quartic comparison in [DSS, Corollary 1.3 and Remark 1.5].
Each comparison uses the same J, r, l and varies the linear source.
This is a proposition supplied to the theorems below. -/
def SignedFields : Prop :=
  ∀ (I : Type) [Fintype I] (J : I → I → ℝ) (r l : I → ℝ),
    (∀ i j, J i j = J j i) → (∀ i, J i i = 0) →
    (∀ i j, i ≠ j → 0 ≤ J i j) → (∀ i, 0 < l i) →
    ∀ h : I → ℝ, ∀ i j, Field.c J r l h i j ≤ Field.e J r l 0 i j

variable {I : Type} [Fintype I] {w k r u : I → ℝ} {L Γ G : I → I → ℝ}
    {k₀ k₁ a₀ : ℝ}

theorem SignedFields.graph (d : SignedFields) (hw : ∀ i, 0 < w i)
    (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i) (r : I → ℝ) :
    DSS w k r L :=
  d I _ _ _ (bond_symm hL) (fun i => by simp [bond])
    (fun i j _ => bond_nonneg hw hL i j) (quart_pos hw hk)

/-- On arbitrary finite graphs the two pair identifications concern
only the reference law and the diagonal of the target law. -/
def SignedFields.make (d : SignedFields) (hw : ∀ i, 0 < w i)
    (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i) (hu : ∀ i, k i ≤ k₁)
    (hr : ∀ i, r i - u i ∈ Icc 0 a₀)
    (hΓ : Γ = pair w k r L) (hG : ∀ i, G i i = pair w k u L i i) :
    PositiveField w k r L Γ G k₀ k₁ a₀ :=
  PhysicalSpin.make hw hL hk hr hΓ hG
    (((d.graph hw hL hk r).bounds hw hL hk hu k₀ a₀).inputs hw hL hk)

section Time
theorem SignedFields.product [DecidableEq I] {N : ℕ} [NeZero N] {ε : ℝ}
    (d : SignedFields) (t : TimeAction N ε w k L) (r : ZMod N × I → ℝ) :
    DSS (prodWeight N ε w) (fun z => k z.2) r (prodLapMat N ε L) :=
  d.graph (w := prodWeight N ε w) (L := prodLapMat N ε L) (k := fun z => k z.2)
    (fun z => mul_pos t.step (t.vol z.2)) (prodLapMat_is_GraphLaplacian t.length t.spatial)
    (fun z => t.coupling z.2) r

variable [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)] {ε b : ℝ} {c : Uniform}
  (a : GraphData N ε b w c)

def referenceProfile (J : ℕ) [NeZero J] (i : I) := periodMass a J (0,i)

theorem period_stationary (i : I) (t : ZMod N) (s : ZMod (2*N)) :
    periodMass a N (t,i) = referenceProfile a N i ∧
      periodMass a (2*N) (s,i) = referenceProfile a (2*N) i := by
  have hpos := (a.hlam_min_pos.le.trans (a.hlam_lo i)).trans (a.hlam_hi i)
  have h := fr_period_and_mass_comparison a.hf a.space.heat
    (fun j => a.hlam_min_pos.le.trans (a.hlam_lo j)) a.hlam_hi hpos
  have hv : c.v_low ≤ c.v' := (le_max_right _ _).trans (le_max_left _ _)
  have hl : 1 ≤ c.v_low := (le_max_left _ _).trans (le_max_right _ _)
  have he := h.1 c.v' (hl.trans hv) t s i
  exact ⟨he.1,he.2.1⟩

theorem first_eq :
    a.first.G (referenceProfile a N) (referenceProfile a N) 0 =
      pair (prodWeight N ε w) (fun z => a.lam z.2) (periodMass a N)
        (prodLapMat N ε a.space.lap) := by
  have he : TimeAction.segment N (referenceProfile a N) (referenceProfile a N) 0 =
      periodMass a N := by
    funext x
    simpa only [TimeAction.segment,sub_zero,one_mul,zero_mul,add_zero] using
      (period_stationary a x.2 x.1 0).1.symm
  rw [time_G,he]

theorem second_eq :
    a.second.G (referenceProfile a (2*N)) (referenceProfile a (2*N)) 0 =
      pair (prodWeight (2*N) ε w) (fun z => a.lam z.2) (periodMass a (2*N))
        (prodLapMat (2*N) ε a.space.lap) := by
  have he : TimeAction.segment (2*N) (referenceProfile a (2*N)) (referenceProfile a (2*N)) 0 =
      periodMass a (2*N) := by
    funext x
    simpa only [TimeAction.segment,sub_zero,one_mul,zero_mul,add_zero] using
      (period_stationary a x.2 0 x.1).2.symm
  rw [time_G,he]

/-- The only identifications required of the two reference families. -/
structure Endpoints : Prop where
  first : a.Γ_b_vp_fam 1 = a.first.G (referenceProfile a N) (referenceProfile a N) 0
  second : a.Γ_2b_vp_fam 1 =
    a.second.G (referenceProfile a (2*N)) (referenceProfile a (2*N)) 0

variable {a}

theorem Endpoints.inputs (h : Endpoints a) (d : SignedFields) : PeriodInput a where
  small := h.first.trans (first_eq a)
  large := h.second.trans (second_eq a)
  first := d.product a.first _
  second := d.product a.second _

def Endpoints.discrete (h : Endpoints a) (d : SignedFields)
    (href : 2 * Real.log (a.Z_b 0) - Real.log (a.Z_2b 0) ≤ 2 * a.I_YZ_v)
    (hphys : 0 ≤ 2 * Real.log (a.Z_b 1) - Real.log (a.Z_2b 1)) :
    Discrete N ε b w c := (h.inputs d).discrete href hphys

end Time

end Ordered.PhysicalSpin
end
