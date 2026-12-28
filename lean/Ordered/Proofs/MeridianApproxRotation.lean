-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApprox
public import Ordered.Proofs.MeridianDensityHolomorphic

/-! The finite interacting product commutes with every real rotation.
The sector statement extends to the entire slice by totality of
finite-charge vectors. This also applies to unbounded insertions
between two positive free gaps. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings

variable {Ω E ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι} {d b : ℝ} {n : ℕ}

theorem sector_commute (J : Space E ≃ₗᵢ[ℂ] H μ)
    (e : OrthonormalBasis (Index E) ℂ E) {U : Op μ} {R : ℝ}
    (h : BlockModel (subspace J) d R U) (t : ℝ) : Commute U (rotateOp J t) := by
  let A := J.toLinearIsometry.toContinuousLinearMap
  have he : (U * rotateOp J t).comp A = (rotateOp J t * U).comp A := by
    apply ContinuousLinearMap.ext_on (sector_total e)
    rintro v ⟨i,hi⟩
    have hv : J v ∈ subspace J i := by rw [in_mode,J.symm_apply_apply]; exact hi
    obtain ⟨_,hs,_⟩ := h.shifts i 0 (by simp)
    have hu := hs.1 _ hv
    change U (rotateOp J t (J v)) = rotateOp J t (U (J v))
    rw [hv t,hu t,map_smul]
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := J.surjective x
  exact DFunLike.congr_fun he v

variable [IsProbabilityMeasure μ]

namespace Mesh

/-- The midpoint product is formed from the full half-energies and
the physical free operator. The exterior test gap may be fixed at one. -/
def sampled (V : ℝ → Energy S) (a : ℝ) (hd : 0 < d) (m : ℕ) : Mesh S :=
  midpoint hd (Nat.succ_pos m)
    (fun i => V (a + ((i.val:ℝ) + 1/2) * (d / ((m+1:ℕ):ℝ))))

theorem sampled_duration (V : ℝ → Energy S) (a : ℝ) (hd : 0 < d) (m : ℕ) :
    (sampled V a hd m).duration = d :=
  midpoint_duration _ _ _

def product (V : ℝ → Energy S) (a : ℝ) (hd : 0 < d) (m : ℕ) :=
  (sampled V a hd m).transfer zero_shift

def Paths (V : ℝ → Energy S) (a : ℝ) (hd : 0 < d) (m : ℕ) : Prop :=
  ∀ W : Window, (sampled V a hd m).FreeProcess W (one_pos : (0:ℝ) < 1)

theorem Paths.model {V : ℝ → Energy S} {a : ℝ} {hd : 0 < d} {m : ℕ}
    (h : Paths V a hd m) {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e) :
    BlockModel (subspace S.J) d P.radius (product V a hd m) := by
  have he := (sampled V a hd m).blockModel_of_free_process one_pos hr h
  rw [sampled_duration] at he
  exact he

end Mesh
end Ordered.MeridianApprox
end
