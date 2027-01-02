-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinApplications
public import Ordered.Proofs.PhysicalSpinRegression

/-! The high reference is fixed throughout this module. The two
spin inequalities here suffice for the Gaussian construction. The
third-moment bound is proved separately in PhysicalSpinThird. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology

open Ordered.TruePair Ordered.FiniteParts
variable {I : Type} [Fintype I] (w k r : I → ℝ) (L : I → I → ℝ)

/-- The signed linear source is in counting units. Positive site
volumes make this equivalent to allowing arbitrary field densities. -/
def DSS : Prop := ∀ h : I → ℝ, ∀ i j,
  Field.c (bond w L) (quad w r L) (quart w k) h i j ≤ pair w k r L i j

/-- The two published inequalities on this reference. No estimates
on the law of the target mass and no conditional law identities occur. -/
structure SpinBounds (k₀ k₁ a₀ : ℝ) : Prop where
  third : Third w k r L k₁ (lowMassField k₀ a₀)
  dss : DSS w k r L

variable {w k r L} {k₀ k₁ a₀ : ℝ} {Γ G : I → I → ℝ} {u : I → ℝ}

def channel (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (r : I → ℝ) (h : ℝ) {a : ℝ} (ha : 0 ≤ a) : Channel I where
  w := w
  J := bond w L
  r := quad w r L
  l := quart w k
  h := Field.field w h
  a := a
  volume_pos := hw
  bond_pos := bond_nonneg hw hL
  quartic := quart_pos hw hk
  amount := ha

def SpinBounds.inputs (s : SpinBounds w k r L k₀ k₁ a₀)
    (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i) :
    Inputs w k r L k₀ k₁ a₀ where
  third := s.third
  observation _ ha := (channel hw hL hk r (lowMassField k₀ a₀) ha.1).observation s.dss

def SpinBounds.data (s : SpinBounds w k r L k₀ k₁ a₀)
    (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hΓ : Γ = pair w k r L) : ReferenceData w k r L Γ k₀ k₁ a₀ :=
  ⟨hΓ,s.inputs hw hL hk⟩

/-- Concrete instantiation of Thermal.PositiveField for arbitrary
positive graph volume and quartic weights. -/
def SpinBounds.positiveField (s : SpinBounds w k r L k₀ k₁ a₀)
    (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (hr : ∀ i, r i - u i ∈ Icc 0 a₀) :
    PositiveField w k r L (pair w k r L) (pair w k u L) k₀ k₁ a₀ :=
  physical hw hL hk hr (s.inputs hw hL hk)

theorem SpinBounds.reference [DecidableEq I] {p : ℝ → I → I → ℝ} {A v c : ℝ}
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
    (s : SpinBounds w k (refBareMass w (freeResolvent p v) v k (fun _ => 0)) L k₀ k₁ a₀)
    (i : I) : |pair w k u L i i - U 1 i i| ≤
      lowMassDiagConst k₀ ((28 * A + 4) * (Real.sqrt v)⁻¹) a₀ :=
  PhysicalSpin.reference hp hk₀ hk hk₁ hc hv hu ht hs hr hΓ
    (s.inputs hp.hω hp.hL (fun i => hk₀.trans_le (hk i))) i

section Time
variable [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)] {ε b : ℝ} {c : Uniform}
  (u : GraphData N ε b w c)

/-- The graph records contain two coupling families. Exactly the
coupling-one endpoints at v' must be identified with the physical pairs. -/
structure PeriodBounds : Prop where
  first : SpinBounds (prodWeight N ε w) (fun z => u.lam z.2)
    (periodMass u N) (prodLapMat N ε u.space.lap) c.lam_min c.lam_max c.a₀
  small : u.Γ_b_vp_fam 1 = pair (prodWeight N ε w) (fun z => u.lam z.2)
    (periodMass u N) (prodLapMat N ε u.space.lap)
  second : SpinBounds (prodWeight (2*N) ε w) (fun z => u.lam z.2)
    (periodMass u (2*N)) (prodLapMat (2*N) ε u.space.lap) c.lam_min c.lam_max c.a₀
  large : u.Γ_2b_vp_fam 1 = pair (prodWeight (2*N) ε w) (fun z => u.lam z.2)
    (periodMass u (2*N)) (prodLapMat (2*N) ε u.space.lap)

variable {u}

def PeriodBounds.periods (h : PeriodBounds u) : Periods u where
  first := h.first.data (fun z => mul_pos u.step (u.first.vol z.2))
    (prodLapMat_is_GraphLaplacian u.first.length u.first.spatial)
    (fun z => u.first.coupling z.2) h.small
  second := h.second.data (fun z => mul_pos u.step (u.second.vol z.2))
    (prodLapMat_is_GraphLaplacian u.second.length u.second.spatial)
    (fun z => u.second.coupling z.2) h.large

/-- The two independent trace hypotheses are kept separate. -/
def PeriodBounds.discrete (h : PeriodBounds u)
    (href : 2 * Real.log (u.Z_b 0) - Real.log (u.Z_2b 0) ≤ 2 * u.I_YZ_v)
    (hphys : 0 ≤ 2 * Real.log (u.Z_b 1) - Real.log (u.Z_2b 1)) :
    Discrete N ε b w c :=
  h.periods.discrete href hphys

end Time

section Varying
open Ordered.Thermal.Varying
variable [DecidableEq I] {M : QuarticGibbsModel I} {p : ℝ → I → I → ℝ} {A K c D F : ℝ}

def SpinBounds.varying (hp : MarkovHeatSemigroup M.ω L p A)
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
    (data : SpinBounds M.ω M.k (bare M.ω M.k p (mass A K c D))
      L k₀ K (span A K c D)) : Spin M L p A K k₀ c D F :=
  varyingSpin hp he h₀ h₁ h₂ hc hγ Γ hi ht hs (data.data hp.hω hp.hL M.hk_pos hend)

end Varying

end Ordered.PhysicalSpin
end
