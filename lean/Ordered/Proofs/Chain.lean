-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PairEntropy
public import Ordered.Proofs.Angular
public import Ordered.Proofs.Slabs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Section 24. The chain may have different slab spaces at successive
indices. An edge connects a single Fourier estimate to the likelihood
ratios on the common tilted probability space. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace Ordered.Chain
open PairEntropy Angular
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : ℕ} {α t z : ℝ}

/-- One adjacent pair. The amplitude is the full kernel weighted by
the square roots of the marginal densities. Its mass is bounded on
the entire product, not just the support of the pair density. -/
def Edge (P : Measure Ω) (α t : ℝ) (r θ : Ω → ℝ) (s M : ℝ) : Prop :=
  ∃ (X Y : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (ρ : ProbabilityMeasure (X × Y)) (x : Ω → X × Y)
    (R : SlabRotation μ.toMeasure) (S : SlabRotation ν.toMeasure)
    (g : X → ℝ) (h : Y → ℝ) (hg : Measurable g) (hh : Measurable h)
    (L : Lp ℂ 2 ν.toMeasure →L[ℂ] Lp ℂ 2 μ.toMeasure)
    (p k : X × Y → ℝ),
    let σ := μ.toMeasure.prod ν.toMeasure
    let φ := fun u : X × Y => t * (h u.2 - g u.1)
    AEMeasurable x P ∧ P.map x = ρ.toMeasure ∧
    AEMeasurable p σ ∧ (∀ᵐ u ∂σ, 0 ≤ p u) ∧
    ρ.toMeasure = σ.withDensity (fun u => ENNReal.ofReal (p u)) ∧
    Integrable k σ ∧ (∀ᵐ u ∂σ, 0 ≤ k u) ∧ (∀ᵐ u ∂ρ.toMeasure, 0 < k u) ∧
    (∫ u, k u ∂σ) ≤ 1 ∧
    (fun ω => k (x ω) / p (x ω)) =ᵐ[P] r ∧ φ ∘ x =ᵐ[P] θ ∧
    M = (∫ u, k u * Real.cos (φ u) ∂σ) ∧
    M = (⟪marginalState μ.toMeasure ρ.toMeasure.fst t hg,
      L (marginalState ν.toMeasure ρ.toMeasure.snd t hh)⟫_ℂ).re ∧
    s = (∫ u, Real.sin (t * (g (R.U α u.1) - g u.1)) ∂ρ.toMeasure) ∧
    (∀ a y, R.rotation.act a (L y) = L (S.rotation.act a y)) ∧
    (∀ m y, S.rotation.IsMode m y → ‖L y‖ ≤ rate α m * ‖y‖)

theorem edge_bound {r θ : Ω → ℝ} {s M : ℝ} (ha : 0 ≤ α)
    (e : Edge P α t r θ s M) :
    UnitMass P r ∧ Omission P (Z r) θ M ∧ |s| ≤ C₀ * (1 - M) := by
  obtain ⟨X,Y,mX,mY,μ,ν,ρ,x,R,S,g,h,hg,hh,L,p,k,hx,hρ,hp,hp₀,hden,hk,hk₀,hpos,
    hmass,hr,hθ,hM,hmat,hs,hcomm,hmode⟩ := e
  have hac : ρ.toMeasure ≪ μ.toMeasure.prod ν.toMeasure := by
    rw [hden]
    exact withDensity_absolutelyContinuous _ _
  have hsine := sl_angular_pair R S ha hac t hg hh L hcomm hmode
  let φ := fun u : X × Y => t * (h u.2 - g u.1)
  have hφ : Measurable φ :=
    measurable_const.mul ((hh.comp measurable_snd).sub (hg.comp measurable_fst))
  have pair := pair_of_densities hx hp hp₀ (hρ.trans hden) hk hk₀
    (by rw [hρ]; exact hpos) hmass hφ.aemeasurable
  refine ⟨pair.1.congr hr, ?_, ?_⟩
  · rw [hM]
    exact pair.2.congr (hr.fun_comp Real.log) hθ
  · rw [hs,hmat]
    exact hsine

/-- Joint density, slab densities and kernels. The endpoint and Markov
comparisons have unit mass on the support of the tilted law. -/
structure Data (P : Measure Ω) (n : ℕ) (α t z : ℝ) where
  f : Ω → ℝ
  A : Ω → ℝ
  B : Ω → ℝ
  p : Fin (n+1) → Ω → ℝ
  pair : Fin n → Ω → ℝ
  L : Fin n → Ω → ℝ
  F : Fin (n+1) → Ω → ℝ
  s : Fin n → ℝ
  M : Fin n → ℝ
  positive : 0 < z
  support : ∀ᵐ ω ∂P, 0 < f ω ∧ 0 ≤ A ω ∧ 0 ≤ B ω ∧
    (∀ j, 0 < p j ω) ∧ ∀ i, 0 < pair i ω
  finite : Integrable (Z (referenceRatio z f A B L)) P
  markov : UnitMass P (markovRatio f p pair)
  first : UnitMass P (endpointRatio A (p 0))
  last : UnitMass P (endpointRatio B (p (Fin.last n)))
  square : ∀ j, MemLp (F j) 2 P
  edge : ∀ i, Edge P α t (pairRatio p pair L i) (phase t F i) (s i) (M i)

namespace Data

def entropy (d : Data P n α t z) := D P (Z (referenceRatio z d.f d.A d.B d.L))
def sine (d : Data P n α t z) := ∑ i, |d.s i|
def increments (d : Data P n α t z) :=
  ∑ i : Fin n, ∫ ω, |d.F i.succ ω - d.F i.castSucc ω|^2 ∂P

theorem signed_sine (d : Data P n α t z) (ha : 0 ≤ α) :
    d.sine ≤ C₀ * (6 * (d.entropy - Real.log z) + t^2 * d.increments) := by
  have e := fun i => edge_bound ha (d.edge i)
  have fac := Factorization.of_densities d.positive d.support d.finite d.markov d.first d.last
    (fun i => (e i).1)
  exact fac.sum_le_of_deficit d.square (fun i => (e i).2.1) C₀_pos.le fun i => (e i).2.2

end Data
end Ordered.Chain
end
