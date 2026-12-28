-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Block
public import Ordered.Proofs.BlockLimits
public import Ordered.Proofs.Witness
public import Ordered.Proofs.Average
public import Ordered.Proofs.Classification

/-! The reductions of Sections 3 and 26. We may invoke the finite-ball
estimate first and then use the extreme points of the full compact set. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter

namespace Ordered

variable {p : Parameters} {K : Specification} {lo hi : State}

/-- A dyadic sequence of block tests. The factor R⁻³ is included in each
test. Only the mass and displacement enter the limiting argument. -/
structure Blocks where
  f : ℕ → Test
  b : ℝ
  pos : 0 < b
  mass : ∀ n, (∫ x, f n x) = b

def separated (n : ℕ) : Space := Pi.single (0 : Fin 3) (3*2^n)

/-- The area-order comparison after inserting the localized periodic moment
bound at the largest admissible even order. All mesh limits precede the limit
in L. This remains an argument of Section 3. -/
def PeriodicBound (p : Parameters) (K : Specification) (w : Blocks) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q, DLR p K P → DLR p K Q → Invariant P → Invariant Q →
    ∀ n : ℕ, ∀ γ : ℝ, 0 < γ → ∃ θ : ℝ, 0 < θ ∧ ∃ᶠ L : ℝ in atTop,
      let R := (2:ℝ)^n
      let f := w.f n
      R^3/2 * (L/(2*R)-3) * (L/(2*R))^2 *
        |pair P f f (separated n) - pair Q f f (separated n)| ≤
        Real.exp (2*C*L^2 / (Block.order θ L : ℝ)) * γ * L^3

def TranslationErgodic (P : State) : Prop :=
  ∀ A : Set Field, MeasurableSet A → (∀ z, translateField z ⁻¹' A =ᵐ[P.toMeasure] A) →
    P.toMeasure A = 0 ∨ P.toMeasure A = 1

/-- The block approximation step of Section 3, including finiteness of
the local smear moments. Only the first of the moving pair is needed. -/
def MeanLimit (p : Parameters) (K : Specification) (w : Blocks) : Prop :=
  ∀ P, DLR p K P → Invariant P → TranslationErgodic P →
    ∃ m, HasMean P m ∧ BlockLimit P w.f (m*w.b)

theorem equal_pairs {w : Blocks} (hb : PeriodicBound p K w) {P Q : State}
    (hp : DLR p K P) (hq : DLR p K Q) (ip : Invariant P) (iq : Invariant Q)
    (n : ℕ) :
    pair P (w.f n) (w.f n) (separated n) = pair Q (w.f n) (w.f n) (separated n) := by
  obtain ⟨C,hc,h⟩ := hb
  exact Block.block_pair_eq (R := (2:ℝ)^n) hc (by positivity) (h P Q hp hq ip iq n)

theorem hasMean_unique {m a : ℝ} {P : State} (w : Blocks)
    (hm : HasMean P m) (ha : HasMean P a) : m = a := by
  have h := (hm (w.f 0)).2.symm.trans (ha (w.f 0)).2
  rw [w.mass] at h
  exact mul_right_cancel₀ w.pos.ne' h

theorem extremes_of_limits (pub : Goel p K lo hi) (hsub : p.mass < criticalMass p)
    {w : Blocks} (hb : PeriodicBound p K w) (hl : MeanLimit p K w)
    {P : State} (he : Extreme p K P) (hiP : Invariant P) : P = lo ∨ P = hi := by
  obtain ⟨a,_,ha,hneg⟩ := pub.below hsub
  have hhi := (Orthants.extreme pub.endpoints).2
  obtain ⟨m,hm,hlim⟩ := hl P he.1 hiP (fun _ => Witness.extreme_ergodic he hiP)
  obtain ⟨b,hb',hlim'⟩ := hl hi hhi.1 pub.plusInvariant
    (fun _ => Witness.extreme_ergodic hhi pub.plusInvariant)
  have hba := hasMean_unique w hb' ha
  subst b
  have heq := square_from_blocks (z := separated) w.pos w.mass hiP pub.plusInvariant hm ha
    hlim hlim' (equal_pairs hb he.1 hhi.1 hiP pub.plusInvariant)
  exact (extremes_from_square pub.endpoints he.1 hm ha hneg heq).symm

/-- Once the quantitative theorem holds, the whole DLR set is invariant.
Krein–Milman can then be applied without changing the compact set. -/
theorem segment_of_limits (pub : Goel p K lo hi) (hsub : p.mass < criticalMass p)
    {w : Blocks} (hb : PeriodicBound p K w) (hl : MeanLimit p K w)
    (qt : Quantitative p K) : Segment p K lo hi := by
  obtain ⟨_,_,_,_,_,tv⟩ := qt
  have hc := convex_of_trace pub.common ⟨hi,(pub.box hi).mpr pub.endpoints.2.1⟩ pub.comparison
  intro P hp _
  exact Average.exists_mix_of_extreme hc pub.compact pub.endpoints
    (fun _ he => extremes_of_limits pub hsub hb hl he
      (invariant_of_translationBound pub.common he.1 tv)) hp

theorem classification_of_limits (pub : Goel p K lo hi) (hsub : p.mass < criticalMass p)
    (cov : Covariant p K) {w : Blocks} (hb : PeriodicBound p K w)
    (hl : MeanLimit p K w) (qt : Quantitative p K) : Classification p K lo hi :=
  classification_of_segment pub hsub cov (segment_of_limits pub hsub hb hl qt) qt

end Ordered
end
