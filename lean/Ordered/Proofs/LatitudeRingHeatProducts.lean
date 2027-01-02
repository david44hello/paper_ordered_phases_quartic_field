-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatConsistent

/-! Separated tests are closed under multiplication by five bounded coordinates. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal BoundedContinuousFunction
namespace Ordered.Charts.RingHeat
open AxisCells

variable (P : Physical)

/-- Separated tests, before linear combinations. -/
def Tests : Set (Coordinates → ℝ) :=
  {F | ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Function.Periodic g P.period ∧ ∃ k a β, F = test P g k a β}

def coord (i : Fin 5) (y : Coordinates) : ℝ :=
  ![cos (2*π/P.period * y.1), sin (2*π/P.period * y.1), sin (y.2.1/P.R) * cos y.2.2,
    sin (y.2.1/P.R) * sin y.2.2, cos (y.2.1/P.R)] i

theorem test_mem {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hp : Function.Periodic g P.period)
    (k a : ℕ) (β : ℝ) : test P g k a β ∈ Submodule.span ℝ (Tests P) :=
  Submodule.subset_span ⟨g,hg,hp,k,a,β,rfl⟩

/-- Multiplication by one of the two horizontal coordinates, with any phase. -/
theorem horizontal_mem {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hp : Function.Periodic g P.period)
    (k a : ℕ) (β γ : ℝ) : (fun y => sin (y.2.1/P.R) * cos (y.2.2 + γ) * test P g k a β y) ∈
      Submodule.span ℝ (Tests P) := by
  rcases k with _ | k
  · have he : (fun y : Coordinates => sin (y.2.1/P.R) * cos (y.2.2 + γ) * test P g 0 a β y) =
        test P (fun t => cos β * g t) 1 a γ := by
      funext y
      simp only [test, sphereTest, zonal, wave]
      norm_num
      ring
    rw [he]
    exact test_mem P (by fun_prop) (fun t => by simp only [hp t]) _ _ _
  · have he : (fun y : Coordinates => sin (y.2.1/P.R) * cos (y.2.2 + γ) * test P g (k+1) a β y) =
        (1/2:ℝ) • test P g (k+2) a (β+γ) + ((1/2:ℝ) • test P g k a (β-γ) -
          (1/2:ℝ) • test P g k (a+2) (β-γ)) := by
      funext y
      simp only [test, sphereTest, zonal, wave, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      have h1 : cos (y.2.2+γ) * cos ((k+1:ℕ)*y.2.2+β) =
          (cos ((k+2:ℕ)*y.2.2+(β+γ)) + cos (k*y.2.2+(β-γ)))/2 := by
        have e1 : ((k+2:ℕ):ℝ)*y.2.2+(β+γ) = ((k+1:ℕ)*y.2.2+β) + (y.2.2+γ) := by push_cast; ring
        have e2 : (k:ℝ)*y.2.2+(β-γ) = ((k+1:ℕ)*y.2.2+β) - (y.2.2+γ) := by push_cast; ring
        rw [e1, e2, cos_add (((k+1:ℕ):ℝ)*y.2.2+β), cos_sub (((k+1:ℕ):ℝ)*y.2.2+β)]
        ring
      have h2 := sin_sq_add_cos_sq (y.2.1/P.R)
      linear_combination (sin (y.2.1/P.R) * g y.1 * (sin (y.2.1/P.R)^(k+1) *
        cos (y.2.1/P.R)^a)) * h1 + (1/2) * g y.1 * sin (y.2.1/P.R)^k * cos (y.2.1/P.R)^a *
          cos (k*y.2.2+(β-γ)) * h2
    rw [he]
    exact add_mem (Submodule.smul_mem _ _ (test_mem P hg hp _ _ _))
      (sub_mem (Submodule.smul_mem _ _ (test_mem P hg hp _ _ _))
        (Submodule.smul_mem _ _ (test_mem P hg hp _ _ _)))

theorem coord_mem (i : Fin 5) {F : Coordinates → ℝ} (hF : F ∈ Submodule.span ℝ (Tests P)) :
    coord P i * F ∈ Submodule.span ℝ (Tests P) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨g,hg,hp,k,a,β,rfl⟩ := hF
    have hT := P.period_pos.ne'
    have hω (t : ℝ) : 2*π/P.period * (t + P.period) = 2*π/P.period*t + 2*π := by field_simp
    fin_cases i
    · have he : coord P 0 * test P g k a β = test P (fun t => cos (2*π/P.period*t) * g t) k a β := by
        funext y; simp [coord, test]; ring
      change coord P 0 * _ ∈ _
      rw [he]
      exact test_mem P (by fun_prop) (fun t => by simp only [hp t, hω, cos_add_two_pi]) _ _ _
    · have he : coord P 1 * test P g k a β = test P (fun t => sin (2*π/P.period*t) * g t) k a β := by
        funext y; simp [coord, test]; ring
      change coord P 1 * _ ∈ _
      rw [he]
      exact test_mem P (by fun_prop) (fun t => by simp only [hp t, hω, sin_add_two_pi]) _ _ _
    · have h := horizontal_mem P hg hp k a β 0
      simp only [add_zero] at h
      exact h
    · have h := horizontal_mem P hg hp k a β (-(π/2))
      simp only [← sub_eq_add_neg, cos_sub_pi_div_two] at h
      exact h
    · have he : coord P 4 * test P g k a β = test P g k (a+1) β := by
        funext y; simp [coord, test, sphereTest, zonal]; ring
      change coord P 4 * _ ∈ _
      rw [he]
      exact test_mem P hg hp _ _ _
  | zero => rw [mul_zero]; exact zero_mem _
  | add F G _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul c F _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

end Ordered.Charts.RingHeat
end
