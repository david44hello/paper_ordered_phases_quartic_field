-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import QuarticField.Statements
public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

open scoped ENNReal ContDiff

def pinnedField (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) : State :=
  (pinned p n B η).map (boxField n B)

/-- No mixture of boundary values is used along this sequence. -/
def DeterministicLimit (p : Parameters) (P : State) : Prop :=
  ∃ (n : ℕ → ℕ) (B : ℕ → Finset Site) (η : ∀ j, Pins (B j)),
    Exhausts n B ∧ (∀ j, admissible (n j) (B := B j) (η j)) ∧
    LocalWeak (fun j => pinnedField p (n j) (B j) (η j)) P

theorem DeterministicLimit.box {p : Parameters} {P : State}
    (h : DeterministicLimit p P) : BoxLimit p P := by
  obtain ⟨n, B, η, hx, ha, hw⟩ := h
  exact ⟨n, B, _, hx, fun j => deterministic_mixture p _ _ (η j) (ha j), hw⟩

def Mix (P Q R : State) (t : ℝ) : Prop :=
  R.toMeasure = ENNReal.ofReal t • P.toMeasure + ENNReal.ofReal (1-t) • Q.toMeasure

def GibbsConvex (p : Parameters) (K : Specification) : Prop :=
  ∀ P Q, DLR p K P → DLR p K Q → ∀ t ∈ Icc (0:ℝ) 1, ∃ R, DLR p K R ∧ Mix P Q R t

def Extreme (p : Parameters) (K : Specification) (P : State) : Prop :=
  DLR p K P ∧ ∀ Q R, DLR p K Q → DLR p K R →
    ∀ t ∈ Ioo (0:ℝ) 1, Mix Q R P t → Q = P ∧ R = P

/-- Sequential formulation in the metrizable topology of local weak convergence. -/
def GibbsCompact (p : Parameters) (K : Specification) : Prop :=
  ∀ P : ℕ → State, (∀ n, DLR p K (P n)) →
    ∃ Q : State, DLR p K Q ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ LocalWeak (P ∘ σ) Q

/-- Integer radius R, strict inequalities at the two faces of each coordinate interval. -/
def cube (n R : ℕ) : Finset Site :=
  let k := (R : ℤ) * 2^(n+1)
  Finset.Icc (fun _ => 1 - k) (fun _ => k - 1)

def cutEvent (n : ℕ) (B : Finset Site) : Set (↥B → ℝ) :=
  {φ | ∀ i, |φ i| ≤ (mesh n)⁻¹}

theorem cut_measurable (n : ℕ) (B : Finset Site) : MeasurableSet (cutEvent n B) := by
  unfold cutEvent
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).abs measurable_const

def fixedPins (n R : ℕ) (plus : Bool) : Pins (cube n R) :=
  fun _ => if plus then (mesh n)⁻¹ else -(mesh n)⁻¹

theorem fixed_admissible (n R : ℕ) (plus : Bool) :
    admissible n (B := cube n R) (fixedPins n R plus) := by
  intro i
  cases plus <;> simp [fixedPins, abs_of_pos (mesh_pos n)]

def fixedBox (p : Parameters) (n R : ℕ) (plus : Bool) :=
  pinnedField p n (cube n R) (fixedPins n R plus)

/-- The event is required to have positive probability. This also excludes
an arbitrary value from normalizing a null event. -/
def CutBox (p : Parameters) (n R : ℕ) (plus : Bool) (P : State) : Prop :=
  let B := cube n R
  let μ := (pinned p n B (fixedPins n R plus)).toMeasure
  let E := cutEvent n B
  0 < μ E ∧ P.toMeasure = (μ E)⁻¹ • (μ.restrict E).map (boxField n B)

def IncreasingCylinder (F : Field → ℝ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → Test) (g : (Fin n → ℝ) → ℝ),
    (∀ i x, 0 ≤ f i x) ∧ Monotone g ∧ ContDiff ℝ ∞ g ∧
    (∃ C : ℝ, ∀ x, |g x| ≤ C ∧ ‖fderiv ℝ g x‖ ≤ C) ∧
    F = fun X => g (fun i => X (f i))

def expectation (P : State) (F : Field → ℝ) := ∫ X, F X ∂P.toMeasure

/-- Both signs use the same mesh sequence. The limits in the last two
lines take mesh refinement first and growth of the physical cube second. -/
def ExtremalApprox (p : Parameters) (lo hi : State) : Prop :=
  ∃ C : ℕ → ℕ → Bool → State, (∀ n R b, CutBox p n R b (C n R b)) ∧
  (∃ n : ℕ → ℕ, StrictMono n ∧
    LocalWeak (fun R => C (n R) R false) lo ∧ LocalWeak (fun R => C (n R) R true) hi ∧
    LocalWeak (fun R => fixedBox p (n R) R false) lo ∧
    LocalWeak (fun R => fixedBox p (n R) R true) hi) ∧
  ∀ F, IncreasingCylinder F →
    Tendsto (fun R => liminf (fun n => expectation (C n R false) F) atTop)
      atTop (𝓝 (expectation lo F)) ∧
    Tendsto (fun R => limsup (fun n => expectation (C n R true) F) atTop)
      atTop (𝓝 (expectation hi F))

/-- Proposition 8.1, including the deterministic boundary assertion. -/
def ExtremalStates (p : Parameters) (K : Specification) : Prop :=
  GibbsConvex p K ∧ GibbsCompact p K ∧
  (∀ P, Extreme p K P → DeterministicLimit p P) ∧
  ∃ lo hi, Endpoints p K lo hi ∧ Invariant lo ∧ Invariant hi ∧
    Extreme p K lo ∧ Extreme p K hi ∧ ExtremalApprox p lo hi ∧
    (p.field = 0 → p.mass < criticalMass p → Opposite hi lo)

theorem Below.iff_expectation {P Q : State} :
    Below P Q ↔ ∀ F, IncreasingCylinder F → expectation P F ≤ expectation Q F := by
  constructor
  · rintro h _ ⟨n, f, g, hf, hg, hs, hb, rfl⟩
    exact h n f hf g hg hs hb
  · intro h n f hf g hg hs hb
    exact h _ ⟨n, f, g, hf, hg, hs, hb, rfl⟩


theorem IncreasingCylinder.integrable {F : Field → ℝ} (h : IncreasingCylinder F)
    (P : State) : Integrable F P.toMeasure := by
  obtain ⟨n, f, g, _, _, hg, ⟨C, hC⟩, rfl⟩ := h
  have hm : Measurable (fun X : Field => g (fun i => X (f i))) :=
    hg.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (f i))
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun X => by
    rw [Real.norm_eq_abs]
    exact (hC _).1)

theorem Mix.evaluate {P Q R : State} {t : ℝ} (h : Mix P Q R t) (ht : t ∈ Ioo (0:ℝ) 1)
    {F : Field → ℝ} (hF : IncreasingCylinder F) :
    expectation R F = t * expectation P F + (1-t) * expectation Q F := by
  unfold expectation
  rw [h, integral_add_measure ((hF.integrable P).smul_measure ENNReal.ofReal_ne_top)
    ((hF.integrable Q).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal ht.1.le, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2.le)]
  rfl

private theorem mix_pure {a b c t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : c = t*a + (1-t)*b) (hs : (a ≤ c ∧ b ≤ c) ∨ (c ≤ a ∧ c ≤ b)) :
    a = c ∧ b = c := by
  have h := sub_pos.mpr ht.2
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · constructor
    · exact le_antisymm ha (le_of_not_gt fun lt => by
        linarith only [hm, mul_lt_mul_of_pos_left lt ht.1, mul_le_mul_of_nonneg_left hb h.le])
    · exact le_antisymm hb (le_of_not_gt fun lt => by
        linarith only [hm, mul_lt_mul_of_pos_left lt h, mul_le_mul_of_nonneg_left ha ht.1.le])
  · constructor
    · exact le_antisymm (le_of_not_gt fun lt => by
        linarith only [hm, mul_lt_mul_of_pos_left lt ht.1, mul_le_mul_of_nonneg_left hb h.le]) ha
    · exact le_antisymm (le_of_not_gt fun lt => by
        linarith only [hm, mul_lt_mul_of_pos_left lt h, mul_le_mul_of_nonneg_left ha ht.1.le]) hb

theorem endpoint_extreme {p : Parameters} {K : Specification} {P : State}
    (hP : DLR p K P)
    (order : (∀ Q, DLR p K Q → Below Q P) ∨ (∀ Q, DLR p K Q → Below P Q))
    (determines : ∀ X Y, FieldLaw X → FieldLaw Y →
      (∀ F, IncreasingCylinder F → expectation X F = expectation Y F) → X = Y) :
    Extreme p K P := by
  refine ⟨hP, ?_⟩
  intro Q R hQ hR t ht hm
  have he (F) (hf : IncreasingCylinder F) :
      expectation Q F = expectation P F ∧ expectation R F = expectation P F := by
    refine mix_pure ht (hm.evaluate ht hf) ?_
    rcases order with hu | hl
    · exact Or.inl ⟨Below.iff_expectation.mp (hu Q hQ) F hf,
        Below.iff_expectation.mp (hu R hR) F hf⟩
    · exact Or.inr ⟨Below.iff_expectation.mp (hl Q hQ) F hf,
        Below.iff_expectation.mp (hl R hR) F hf⟩
  exact ⟨determines Q P hQ.1.1 hP.1.1 fun F hf => (he F hf).1,
    determines R P hR.1.1 hP.1.1 fun F hf => (he F hf).2⟩

theorem Endpoints.extreme {p : Parameters} {K : Specification} {lo hi : State}
    (h : Endpoints p K lo hi)
    (determines : ∀ X Y, FieldLaw X → FieldLaw Y →
      (∀ F, IncreasingCylinder F → expectation X F = expectation Y F) → X = Y) :
    Extreme p K lo ∧ Extreme p K hi :=
  ⟨endpoint_extreme h.1 (Or.inr fun _ hQ => (h.2.2 _ hQ).1) determines,
    endpoint_extreme h.2.1 (Or.inl fun _ hQ => (h.2.2 _ hQ).2) determines⟩

end QuarticField
end
