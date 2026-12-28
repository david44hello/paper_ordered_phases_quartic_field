-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinThird
public import Ordered.Proofs.PhysicalSpinPublished

/-! Instantiation using only the signed-source DSS comparison.
The equation of motion, the third moment and the observation are
all consequences of the finite spin constructions. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology

open Ordered.FiniteParts
variable {I : Type} [Fintype I] {w k r u : I → ℝ} {L : I → I → ℝ}
    {k₀ k₁ a₀ : ℝ}

theorem DSS.bounds (d : DSS w k r L) (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (hu : ∀ i, k i ≤ k₁) (k₀ a₀ : ℝ) :
    SpinBounds w k r L k₀ k₁ a₀ :=
  ⟨third_lower hw hL hk hu (field_positive k₀ a₀).le r,d⟩

/-- Section 8 for an arbitrary finite graph with positive site volumes
and quartic couplings. The target mass u varies pointwise in [r-a₀,r]. -/
def positiveField (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hu : ∀ i, k i ≤ k₁) (hr : ∀ i, r i - u i ∈ Icc 0 a₀) (k₀ : ℝ) (d : DSS w k r L) :
    PositiveField w k r L (pair w k r L) (pair w k u L) k₀ k₁ a₀ :=
  (d.bounds hw hL hk hu k₀ a₀).positiveField hw hL hk hr

theorem DSS.reference [DecidableEq I] {p : ℝ → I → I → ℝ} {A v c : ℝ}
    {U : ℝ → I → I → ℝ} (hp : MarkovHeatSemigroup w L p A)
    (hk₀ : 0 < k₀) (hk : ∀ x, k₀ ≤ k x) (hk₁ : ∀ x, k x ≤ k₁) (hc : 0 ≤ c)
    (hv : max (hmThreshold A k₁ 0 c) (lowMassRefThreshold A k₁) ≤ v)
    (hu : ∀ x y, U 0 x y = freeResolvent p v x y)
    (ht : ∀ x y, ContinuousOn (fun t => U t x y) (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation w L
      (refBareMass w (freeResolvent p v) v (fun z => t*k z) (fun _ => 0))
      (fun z => t*k z) c (U t))
    (hr : ∀ i, refBareMass w (freeResolvent p v) v k (fun _ => 0) i - u i ∈ Icc 0 a₀)
    (hΓ : U 1 = pair w k (refBareMass w (freeResolvent p v) v k (fun _ => 0)) L)
    (d : DSS w k (refBareMass w (freeResolvent p v) v k (fun _ => 0)) L)
    (i : I) : |pair w k u L i i - U 1 i i| ≤
      lowMassDiagConst k₀ ((28 * A + 4) * (Real.sqrt v)⁻¹) a₀ :=
  SpinBounds.reference hp hk₀ hk hk₁ hc hv hu ht hs hr hΓ
    (d.bounds hp.hω hp.hL (fun j => hk₀.trans_le (hk j)) hk₁ k₀ a₀) i

section Time
variable [DecidableEq I] {N : ℕ} [NeZero N] {ε : ℝ}

/-- Version of the comparison with the precise pair appearing in
TimeAction and an arbitrary mass on the full time graph. -/
def time (t : TimeAction N ε w k L) (d r : I → ℝ) (s : ℝ)
    (k₀ : ℝ) (hu : ∀ i, k i ≤ k₁)
    {ref : ZMod N × I → ℝ} {Γ : (ZMod N × I) → (ZMod N × I) → ℝ}
    (hr : ∀ i, ref i - TimeAction.segment N d r s i ∈ Icc 0 a₀)
    (hΓ : Γ = pair (prodWeight N ε w) (fun z => k z.2) ref (prodLapMat N ε L))
    (h : DSS (prodWeight N ε w) (fun z => k z.2) ref (prodLapMat N ε L)) :
    PositiveField (prodWeight N ε w) (fun z => k z.2) ref (prodLapMat N ε L)
      Γ (t.G d r s) k₀ k₁ a₀ :=
  timeField t d r s hr ⟨hΓ,
    (h.bounds (fun z => mul_pos t.step (t.vol z.2))
      (prodLapMat_is_GraphLaplacian t.length t.spatial)
      (fun z => t.coupling z.2) (fun z => hu z.2) k₀ a₀).inputs
        (fun z => mul_pos t.step (t.vol z.2))
        (prodLapMat_is_GraphLaplacian t.length t.spatial) (fun z => t.coupling z.2)⟩

variable [NeZero (2*N)] {b : ℝ} {c : Uniform} (u : GraphData N ε b w c)

/-- Two endpoint equalities for the supplied families and DSS at those
references. These inputs are independent of the interpolation parameter. -/
structure PeriodInput : Prop where
  small : u.Γ_b_vp_fam 1 = pair (prodWeight N ε w) (fun z => u.lam z.2)
    (periodMass u N) (prodLapMat N ε u.space.lap)
  large : u.Γ_2b_vp_fam 1 = pair (prodWeight (2*N) ε w) (fun z => u.lam z.2)
    (periodMass u (2*N)) (prodLapMat (2*N) ε u.space.lap)
  first : DSS (prodWeight N ε w) (fun z => u.lam z.2)
    (periodMass u N) (prodLapMat N ε u.space.lap)
  second : DSS (prodWeight (2*N) ε w) (fun z => u.lam z.2)
    (periodMass u (2*N)) (prodLapMat (2*N) ε u.space.lap)

variable {u}
theorem PeriodInput.bounds (h : PeriodInput u) : PeriodBounds u :=
  ⟨h.first.bounds (fun z => mul_pos u.step (u.first.vol z.2))
    (prodLapMat_is_GraphLaplacian u.first.length u.first.spatial)
    (fun z => u.first.coupling z.2) (fun z => u.hlam_hi z.2) _ _, h.small,
    h.second.bounds (fun z => mul_pos u.step (u.second.vol z.2))
      (prodLapMat_is_GraphLaplacian u.second.length u.second.spatial)
      (fun z => u.second.coupling z.2) (fun z => u.hlam_hi z.2) _ _, h.large⟩

def PeriodInput.field (h : PeriodInput u) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1)
    (_ : u.rangeAt (TimeWalk.heat (N := N) ε) s) :
    u.compareAt (TimeWalk.heat (N := N) ε) (u.Γ_b_vp_fam 1) (u.G_b s) :=
  h.bounds.periods.field s (Ioo_subset_Icc_self hs)

def PeriodInput.field' (h : PeriodInput u) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1)
    (_ : u.rangeAt (TimeWalk.heat (N := 2*N) ε) s) :
    u.compareAt (TimeWalk.heat (N := 2*N) ε) (u.Γ_2b_vp_fam 1) (u.G_2b s) :=
  h.bounds.periods.field' s (Ioo_subset_Icc_self hs)

def PeriodInput.discrete (h : PeriodInput u)
    (href : 2 * Real.log (u.Z_b 0) - Real.log (u.Z_2b 0) ≤ 2 * u.I_YZ_v)
    (hphys : 0 ≤ 2 * Real.log (u.Z_b 1) - Real.log (u.Z_2b 1)) :
    Discrete N ε b w c := h.bounds.discrete href hphys

end Time

section Varying
open Ordered.Thermal.Varying
variable [DecidableEq I] {M : QuarticGibbsModel I} {p : ℝ → I → I → ℝ} {A K c D F : ℝ}

def DSS.varying (hp : MarkovHeatSemigroup M.ω L p A)
    (he : M.E_kin = Kinetic.energy M.ω L)
    (h₀ : 0 < k₀) (h₁ : ∀ i, k₀ ≤ M.k i) (h₂ : ∀ i, M.k i ≤ K) (hc : 0 ≤ c)
    (hγ : ∀ i, |freeResolvent p 1 i i - M.γ i| ≤ F)
    (Γ : ℝ → I → I → ℝ)
    (hi : ∀ i j, Γ 0 i j = freeResolvent p (mass A K c D) i j)
    (ht : ∀ i j, ContinuousOn (fun t => Γ t i j) (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation M.ω L
      (refBareMass M.ω (freeResolvent p (mass A K c D)) (mass A K c D)
        (fun z => t * M.k z) (fun _ => 0)) (fun z => t * M.k z) c (Γ t))
    (hend : Γ 1 = pair M.ω M.k (bare M.ω M.k p (mass A K c D)) L)
    (d : DSS M.ω M.k (bare M.ω M.k p (mass A K c D)) L) : Spin M L p A K k₀ c D F :=
  SpinBounds.varying hp he h₀ h₁ h₂ hc hγ Γ hi ht hs hend
    (d.bounds hp.hω hp.hL M.hk_pos h₂ _ _)

end Varying

end Ordered.PhysicalSpin
end
