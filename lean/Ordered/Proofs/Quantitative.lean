-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Motion
public import Ordered.Proofs.Expansion
public import Ordered.Proofs.Lift

/-! Assembling the two conclusions at every real mass. The three inputs
are the annular comparison and sine law, the identification of predictions
on the slabs, and motion smoothing. These are separate proof obligations. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology
namespace Ordered

variable {p : Parameters} {K : Specification} {v : E} {r₀ A C : ℝ}

/-- One annular comparison law per placement, independent of H, the
interior law, the number of slabs and the test. -/
def AnnularEstimate (p : Parameters) (K : Specification) (r₀ A C : ℝ) : Prop :=
  ∀ R : ℝ, (∃ k : ℤ, R = 2^k) → 2*r₀ ≤ R →
    ∀ v : E, ∀ a : Motion.Axes v, ∀ c : E, ‖c‖ ≤ R → ∃ Q : State,
      SineLaw Q c a.rotation R C ∧
      ∀ H P, Interior p K H P → 8*R ≤ H → Dominated P Q c R A

/-- The local trace and kernel covariance interface. No estimate on the
rotation increments or on the probabilities of events occurs here. -/
def RotationReadings (p : Parameters) (K : Specification) (r₀ : ℝ) : Prop :=
  ∀ H P, Interior p K H P → ∀ r : ℝ, r₀ ≤ r → 64*r ≤ H →
    ∀ F, SmoothLocal P r F → ∀ R : ℝ, (∃ k : ℤ, R = 2^k) → 2*r ≤ R → 8*R ≤ H →
      ∀ v : E, ∀ a : Motion.Axes v, ∀ c : E, ‖c‖ ≤ R →
        SlabPredictions P F H R c a.rotation

/-- Choose either signed center along the first coordinate of the frame. -/
theorem taylor_center {P : State} {r : ℝ} {F : Field → ℝ}
    (hf : SmoothLocal P r F) (a : Motion.Axes v) (s : ℝ) :
    AngularTaylor P F (s • a.w) a.rotation
      (mean P (a.generator 0 F) - s * mean P (dTest F v)) := by
  obtain ⟨C,ε,hc,hε,h⟩ := a.estimates hf s
  refine ⟨C, hc.le, ?_⟩
  filter_upwards [angle_tendsto.eventually (ge_mem_nhds hε)] with n hn
  obtain ⟨h₁,h₂⟩ := h s (Or.inl rfl) (angle n) ⟨angle_nonneg n,hn⟩
  refine ⟨h₁, ?_⟩
  have eq : mean P (F ∘ rotate (s • a.w) (a.rotation (angle n)) - F) =
      mean P (a.rotated (s • a.w) (angle n) F) - mean P F :=
    integral_sub (a.integrable_rotated _ _ hf) (hf.memLp.integrable one_le_two)
  rw [eq]
  exact h₂

theorem scales_of_annular (ha : 0 ≤ A) (hc : 0 < C) (hr₀ : 1 ≤ r₀)
    (h : AnnularEstimate p K r₀ A C) (read : RotationReadings p K r₀) :
    Scales p K (C * (A+1)) r₀ := by
  intro H P hp r hr hH v hv F hf R hd hrR hRH
  let a := Motion.axes hv
  have hR : 0 < R := by linarith
  have one (s : ℝ) (hs : |s| = R) :
      SignedExpansion P F H R (s • a.w)
        (mean P (a.generator 0 F) - s * mean P (dTest F v)) (C * (A+1)) := by
    have hw : ‖s • a.w‖ ≤ R := by rw [norm_smul, a.norm_w, Real.norm_eq_abs, hs, mul_one]
    obtain ⟨Q,hsine,hdom⟩ := h R hd (by linarith) v a (s • a.w) hw
    exact expansion hf (taylor_center hf a s)
      (read H P hp r hr hH F hf R hd hrR hRH v a _ hw)
      ha (hdom H P hp hRH) hsine hc
  refine ⟨R • a.w,mean P (a.generator 0 F),?_,one R (abs_of_pos hR),?_⟩
  · rw [norm_smul, a.norm_w, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  · simpa only [neg_smul, neg_mul, sub_neg_eq_add] using
      one (-R) ((abs_neg R).trans (abs_of_pos hR))

def gradientConstant (C A : ℝ) := max 1 (5 * (2 * (C * (A+1)) / width)^2)

theorem gradient_of_annular (ha : 0 ≤ A) (hc : 0 < C) (hr₀ : 1 ≤ r₀)
    (h : AnnularEstimate p K r₀ A C) (read : RotationReadings p K r₀) :
    Gradient p K (gradientConstant C A) r₀ := by
  have step := gradient_of_scales (by positivity : 0 < C * (A+1)) hr₀
    (scales_of_annular ha hc hr₀ h read)
  intro H P hp r hr hH v hv F hf
  have hr' : 0 < r := by linarith
  have hl : 0 < Real.log (H/r) := Real.log_pos ((one_lt_div hr').mpr (by linarith))
  exact (step H P hp r hr hH v hv F hf).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hl.le)
      (integral_nonneg fun _ => sq_nonneg _))

/-- Theorem 25.1 conditional on the annular law, predictions and smoothing. -/
theorem quantitative_of_annular (ha : 0 ≤ A) (hc : 0 < C) (hr₀ : 1 ≤ r₀)
    (h : AnnularEstimate p K r₀ A C) (read : RotationReadings p K r₀)
    (sm : Lift.Smoothing p K r₀) : Quantitative p K :=
  Lift.quantitative_of_gradient (gradient_of_annular ha hc hr₀ h read)
    (le_max_left _ _) hr₀ sm

end Ordered
end
