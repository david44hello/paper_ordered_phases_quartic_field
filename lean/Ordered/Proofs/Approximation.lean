-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Chain
public import Ordered.Proofs.Quantitative
public import Ordered.Proofs.Slabs

/-! The normalization is charged once per chain. The approximation is
pointwise in the number of gaps and in the phase parameter. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
namespace Ordered.Chain
open Angular

/-- A tilted approximating chain for fixed observations. The errors here
are on expectations, before using any signed sine estimate. -/
def Approx (P : State) (c : E) (g : ℝ → O) (R A b : ℝ) (n : ℕ)
    (f : ℕ → Field → ℝ) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : ProbabilityMeasure Ω)
    (z : ℝ) (d : Data ν.toMeasure n (angle n) t z),
    -Real.log z ≤ b * R^2 ∧ d.entropy ≤ A * R^2 + Real.log 2 ∧
    |sineSum P c (g (angle n)) n f t - d.sine| ≤ ε ∧
    |d.increments - incrementSum P n f| ≤ ε

def Approximations (Q : State) (c : E) (g : ℝ → O) (R b : ℝ) : Prop :=
  ∀ P : State, ∀ A : ℝ, 0 ≤ A → Dominated P Q c R A →
    ∀ n : ℕ, 0 < n → ∀ f, OnSlabs c R n f → ∀ t : ℝ, 0 < t →
      Approx P c g R A b n f t

theorem remove_error {P : State} {c : E} {g : ℝ → O} {R A b : ℝ} {n : ℕ}
    {f : ℕ → Field → ℝ} {t : ℝ} (h : Approx P c g R A b n f t) :
    sineSum P c (g (angle n)) n f t ≤ C₀ *
      (6 * (A * R^2 + Real.log 2 + b * R^2) + t^2 * incrementSum P n f) := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hc := C₀_pos
  have ht : 0 < 1 + C₀ * t^2 := by positivity
  let ε := δ / (1 + C₀ * t^2)
  obtain ⟨Ω,m,ν,z,d,hz,hd,h₁,h₂⟩ := h ε (div_pos hδ ht)
  have e : (1 + C₀ * t^2)*ε = δ := mul_div_cancel₀ _ ht.ne'
  have bound := d.signed_sine (angle_nonneg n)
  have cost : d.entropy - Real.log z ≤ A * R^2 + Real.log 2 + b * R^2 := by linarith
  linarith only [e, (abs_le.mp h₁).2, bound,
    mul_le_mul_of_nonneg_left cost hc.le,
    mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 (show 0 ≤ C₀*t^2 by positivity)]

def factor (b : ℝ) := C₀ * (6 * (1+b))

theorem factor_pos {b : ℝ} (hb : 0 ≤ b) : 0 < factor b :=
  mul_pos C₀_pos (by positivity)

theorem sineLaw {Q : State} {c : E} {g : ℝ → O} {R b : ℝ}
    (hr : 1 ≤ R) (hb : 0 ≤ b) (h : Approximations Q c g R b) :
    SineLaw Q c g R (factor b) := by
  intro P A ha hd n hn f hf t ht
  have h₀ : 0 ≤ incrementSum P n f :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine (remove_error (h P A ha hd n hn f hf t ht)).trans ?_
  rw [factor, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ C₀_pos.le
  have hl : Real.log 2 ≤ R^2 := by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hl, show 0 ≤ b*A*R^2 by positivity, show 0 ≤ b*t^2*incrementSum P n f by positivity,
    show 0 ≤ t^2*incrementSum P n f by positivity]

end Ordered.Chain
end
