-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileRingChoice
public import Ordered.Proofs.ProfileFiniteCompare

/-! Section 23. All three continuum traces are identified with the same
ring count. The grid is fixed before the test. The choice of a fine
index uses the two scalar coefficients without taking their limits. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace Ordered.Profile.Annular
open Pressure Collars

variable {R b lam mu M : ℝ} {B : Budget} {L : Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam}

structure Data (B : Budget) (L : Lattices lam mu) (hl : 0 < lam) (R b : ℝ)
    (D : ℕ → Traces) (cylinder : Cylinder R) where
  calibrated : withConstants B = B
  width : 0 < b
  count : ℕ → ℕ
  two : ∀ i, 2 ≤ count i
  traces : ∀ i, Identified (cylinder.forBudget B calibrated) (two i) hl mu (D i)
  lower : ℕ → ℕ
  matching : ∀ N : ℕ, 16*R ≤ (2:ℝ)^N → (2:ℝ)^N ≤ 32*R →
    ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ a : ℕ → ℝ, ∀ ha : ∀ i, a i ∈ Icc (1:ℝ) 5, ∀ x ∈ Icc (1:ℝ) 5,
    Tendsto a atTop (𝓝 x) → ∀ m : ℕ → ℕ, (∀ i, lower (φ i) ≤ m i) → Tendsto m atTop atTop →
    ∃ (Z : Grids B R lam width a) (P : Cubes L (show 0 < (2:ℝ)^N by positivity)),
      (∀ i, Z.P i = graph (cylinder.forBudget B calibrated) (two (φ i)) hl mu (m i)) ∧
        Nonempty (Matching (cylinder.forBudget B calibrated) L Z ha x P)

namespace Data

variable {cylinder : Cylinder R} (A : Data B L hl R b D cylinder)

def kernel := cylinder.forBudget B A.calibrated

def mesh (i j : ℕ) := graph A.kernel (A.two i) hl mu j

def diff (i j : ℕ) (x : ℝ) :=
  (A.mesh i j).total (fun _ => x) - (A.mesh i j).total (profile R) -
    contrast R (bulk L.flat R) x

include A

theorem constant (h : Thermal.Laws) (i : ℕ) :
    (D i).ThermalBound (Thermal.areaBound lam mu B.fp * R^2) :=
  (A.traces i).constantTraces.thermal h

theorem tests (T₀ : ScaleEvolution.Calculus) (hm : ∀ t ∈ Icc (1:ℝ) 5, |L.flat.bulk t| ≤ M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (a : ℕ → ℝ) (ha : ∀ i, a i ∈ Icc (1:ℝ) 5)
    (x : ℝ) (hx : x ∈ Icc (1:ℝ) 5) (ht : Tendsto a atTop (𝓝 x))
    (m : ℕ → ℕ) (hlow : ∀ i, A.lower (φ i) ≤ m i) (hfin : Tendsto m atTop atTop) :
    UpperLimit (fun i => A.diff (φ i) (m i) (a i)) (areaCost B L b M * R^2) := by
  obtain ⟨N,hlo,hhi⟩ := dyadic_side A.kernel.K.hR
  obtain ⟨Z,P,he,⟨Y⟩⟩ := A.matching N hlo hhi φ hφ a ha x hx ht m hlow hfin
  intro δ hd
  filter_upwards [finite_compare T₀ A.kernel hm ha hx ht Z hlo hhi P Y δ hd] with i hi
  rw [he i] at hi
  exact hi

theorem pr_change (T₀ : ScaleEvolution.Calculus) (hc : Longitude.GaussianSites.DegreeFour)
    (hm : ∀ t ∈ Icc (1:ℝ) 5, |L.flat.bulk t| ≤ M) :
    UpperLimit (fun i => (D i).change R) (areaCost B L b M * R^2) := by
  intro δ hd
  have hd' : 0 < δ/2 := by positivity
  have hs (i : ℕ) : ∃ x ∈ Icc (1:ℝ) 5, ∃ j, A.lower i ≤ j ∧ i ≤ j ∧
      (D i).change R < A.diff i j x + δ/2 := by
    obtain ⟨x,hx,he⟩ := (A.traces i).choose hc (continuous_bulk L.flat R) hd'
    obtain ⟨j,hv,hj,hk⟩ := (he.and_eventually
      ((eventually_ge_atTop (A.lower i)).and (eventually_ge_atTop i))).exists
    exact ⟨x,hx,j,hj,hk,hv⟩
  choose a ha m hlow hlarge hgood using hs
  have hfin : Tendsto m atTop atTop := tendsto_atTop_mono hlarge tendsto_id
  by_contra hbad
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨x,hx,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq (fun i => ha (φ i))
  let ρ := φ ∘ ψ
  have hρ : StrictMono ρ := hφ.comp hψ
  obtain ⟨i,hi⟩ := (A.tests T₀ hm ρ hρ (a ∘ ρ) (fun i => ha _) x hx ht (m ∘ ρ)
    (fun i => hlow _) (hfin.comp hρ.tendsto_atTop) _ hd').exists
  apply hf (ψ i)
  change (D (ρ i)).change R ≤ _
  exact (hgood (ρ i)).le.trans ((add_le_add_left hi _).trans_eq (by ring))

end Data
end Ordered.Profile.Annular
end
