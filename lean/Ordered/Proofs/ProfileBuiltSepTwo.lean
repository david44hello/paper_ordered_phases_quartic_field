-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepWindow

/-! Two disjoint cubic charts in one finite graph are independent in the cut law, given the spins outside of both. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Ordered.Surface Ordered.Surface.Split LatticeGibbs.Quartic

variable {n : ℕ} {D : Finset QuarticField.Site} {p : QuarticField.Parameters}
  {I : Type} [Fintype I] {J : I → I → ℝ} {r l : I → ℝ} {F F₀ F₁ : (↥D → ℝ) → ℝ}

/-- The coefficients in the chart are those of the infinite lattice. -/
structure SepPhysical (d : Chart p n D J 0) (r l : I → ℝ) : Prop where
  quadratic : ∀ i : In d.A, r i.val = QuarticField.diagonal p n
  quartic : ∀ i : In d.A, l i.val = p.coupling * QuarticField.mesh n ^ 3

/-- The normalized cut law of the graph. -/
def sepCut (n : ℕ) (J : I → I → ℝ) (r l : I → ℝ) : Measure (I → ℝ) :=
  normalized (gibbsMeasure J 0 r l) (clip n I)

variable (hs : ∀ i j, J i j = J j i) (hl : ∀ i, 0 < l i)

include hl in
theorem sepCut_pos : 0 < gibbsMeasure J 0 r l (clip n I) := by
  refine pos_of_ne_zero fun hz => ?_
  rw [gibbsMeasure,withDensity_apply_eq_zero (measurable_density _ _ _ _)] at hz
  have hpos := Metric.isOpen_ball.measure_pos (volume : Measure (I → ℝ))
    ((Metric.nonempty_ball (x := (0 : I → ℝ))).mpr (inv_pos.mpr (QuarticField.mesh_pos n)))
  refine hpos.ne' (measure_mono_null ?_ hz)
  intro φ hφ
  refine ⟨(ENNReal.ofReal_pos.mpr (density_pos _ _ _ _ hl φ)).ne',?_⟩
  intro j
  rw [Metric.mem_ball,dist_zero_right] at hφ
  exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm φ j).trans hφ.le)

include hl in
theorem sepCut_prob : IsProbabilityMeasure (sepCut n J r l) := by
  have := isProbabilityMeasure_gibbsMeasure J 0 r l hl
  exact normalized_prob _ (sepCut_pos hl)

theorem sepCut_clip : ∀ᵐ φ ∂sepCut n J r l, φ ∈ clip n I := by
  apply Measure.ae_smul_measure
  exact ae_restrict_mem (clip_meas n I)

/-- The conditional mean of a test of the chart. -/
def sepGiven (d : Chart p n D J 0) (F : (↥D → ℝ) → ℝ) (φ : I → ℝ) : ℝ :=
  ∫ x, F x ∂cut p n D (right d.A φ ∘ d.layer)

theorem sepLaw_eq (d : Chart p n D J 0) (h : SepPhysical d r l) (y : Out d.A → ℝ) :
    Split.law d.A J 0 r l y = full p n (Jl d.A J) (source d.A J 0 y) := by
  have hr : left d.A r = quad p n _ := funext h.quadratic
  have hl : left d.A l = quart p n _ := funext h.quartic
  rw [Split.law,hr,hl]
  rfl

theorem sepGiven_eq (d : Chart p n D J 0) (h : SepPhysical d r l) (F : (↥D → ℝ) → ℝ) :
    sepGiven d F = conditional d.A J 0 r l (clip n (In d.A)) (F ∘ d.read) ∘ right d.A := by
  funext φ
  unfold sepGiven
  rw [← d.transport F]
  unfold Chart.given
  rw [Function.comp_apply,conditional,conditional,sepLaw_eq d h]
  rfl

theorem sepGiven_bound (d : Chart p n D J 0) (hb : ∀ x, |F x| ≤ 1) (φ : I → ℝ) :
    |sepGiven d F φ| ≤ 1 := by
  have := cut_prob p n D (right d.A φ ∘ d.layer)
  simpa only [sepGiven,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := cut p n D (right d.A φ ∘ d.layer)) (f := F) (C := 1)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

include hl in
theorem sepGiven_measurable (d : Chart p n D J 0) (h : SepPhysical d r l) (hf : Measurable F) :
    Measurable (sepGiven d F) := by
  rw [sepGiven_eq d h]
  exact (conditional_measurable d.A J 0 r l hl (clip_meas _ _) (hf.comp d.measurable)).comp
    (right_measurable d.A)

include hs hl in
/-- Resample one chart next to a function of the other spins. -/
theorem sep_one (d : Chart p n D J 0) (h : SepPhysical d r l) (hf : Measurable F)
    (hb : ∀ x, |F x| ≤ 1) {H : (I → ℝ) → ℝ} (hH : Measurable H) (hu : ∀ φ, |H φ| ≤ 1)
    (hr : ∀ φ ψ, (∀ i, ¬ d.A i → φ i = ψ i) → H φ = H ψ) :
    (∫ φ, F (d.read φ) * H φ ∂sepCut n J r l) = ∫ φ, sepGiven d F φ * H φ ∂sepCut n J r l := by
  have hp (y : Out d.A → ℝ) : 0 < Split.law d.A J 0 r l y (clip n (In d.A)) :=
    (sepLaw_eq d h y).symm ▸ clip_pos p n (Jl d.A J) (source d.A J 0 y)
  have hm : Measurable (fun φ => F (d.read φ) * H φ) := (hf.comp d.measurable).mul hH
  have hc := cut_resample d.A J 0 r l hs hl (clip_meas n (In d.A)) (clip_meas n (Out d.A)) hp hm
    (M := 1) (fun φ => by
      rw [abs_mul]
      exact mul_le_one₀ (hb _) (abs_nonneg _) (hu _))
  unfold sepCut
  rw [clip_split n d.A]
  refine hc.trans (integral_congr_ae (ae_of_all _ fun φ => ?_))
  dsimp only
  rw [sepGiven_eq d h,Function.comp_apply,conditional,conditional,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [Function.comp_apply]
  congr 1
  exact hr _ _ fun i hi => join_right d.A x (right d.A φ) ⟨i,hi⟩

include hs hl in
/-- Conditional independence of the two charts. -/
theorem sep_two (d₀ d₁ : Chart p n D J 0) (h₀ : SepPhysical d₀ r l) (h₁ : SepPhysical d₁ r l)
    (hd : ∀ i : ↥D, ¬ d₀.A (d₁.e i).val) (hd' : ∀ j, ¬ d₁.A (d₀.layer j).val)
    (hf₀ : Measurable F₀) (hf₁ : Measurable F₁) (hb₀ : ∀ x, |F₀ x| ≤ 1) (hb₁ : ∀ x, |F₁ x| ≤ 1) :
    (∫ φ, F₀ (d₀.read φ) * F₁ (d₁.read φ) ∂sepCut n J r l) =
      ∫ φ, sepGiven d₀ F₀ φ * sepGiven d₁ F₁ φ ∂sepCut n J r l := by
  rw [sep_one hs hl d₀ h₀ hf₀ hb₀ (H := fun φ => F₁ (d₁.read φ)) (hf₁.comp d₁.measurable)
    (fun _ => hb₁ _) (fun φ ψ h => congrArg F₁ (funext fun i => h _ (hd i)))]
  have h := sep_one hs hl d₁ h₁ hf₁ hb₁ (H := sepGiven d₀ F₀) (sepGiven_measurable hl d₀ h₀ hf₀)
    (sepGiven_bound d₀ hb₀) (fun φ ψ h => by
      have he : right d₀.A φ ∘ d₀.layer = right d₀.A ψ ∘ d₀.layer := funext fun j => h _ (hd' j)
      unfold sepGiven
      rw [he])
  simp only [mul_comm (sepGiven d₀ F₀ _)]
  exact h

end Ordered.Profile.Built
end
