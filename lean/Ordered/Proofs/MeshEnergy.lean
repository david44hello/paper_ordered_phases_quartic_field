-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.PeriodicMass
public import QuarticField.EntireTilt
public import Ordered.Proofs.ReferenceTilt
public import Ordered.Proofs.Tilt

/-! Section 2, uniform exponential moments in a fixed volume. Center at zero
mass and use convexity of log Z between the two endpoint masses. This
choice of centering changes only the scalar normalizer. -/
@[expose] public section
noncomputable section

open MeasureTheory QuarticField Filter Real
open scoped Topology
namespace Ordered.Mesh
open PeriodicMass

/-- Only the diagonal, at each fixed mass, of [G] Lemma 3.1. -/
def Diagonal (p : Parameters) (s : ℕ) : Prop :=
  ∀ m : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x, |moment p s n m x - green n 0| ≤ C

variable {p : Parameters} {s : ℕ}

def Q (p : Parameters) (s n : ℕ) (x : Torus n s → ℝ) :=
  -2 * Mass.center (family p s n) x

theorem measurable_Q (p : Parameters) (s n : ℕ) : Measurable (Q p s n) := by
  unfold Q Mass.center Mass.energy
  fun_prop

theorem expected_bound (h : Diagonal p s) (m : ℝ) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      |Mass.expected (family p s n) 0 - Mass.expected (family p s n) m| ≤ C := by
  obtain ⟨A,ha⟩ := h 0
  obtain ⟨B,hb⟩ := h m
  refine ⟨(side s : ℝ)^3 / 2 * (A+B),?_⟩
  filter_upwards [ha,hb] with n h₀ hm
  have step (x : Torus n s) : |moment p s n 0 x - moment p s n m x| ≤ A+B := by
    have ht := abs_sub_le (moment p s n 0 x) (green n 0) (moment p s n m x)
    rw [abs_sub_comm (green n 0)] at ht
    exact ht.trans (add_le_add (h₀ x) (hm x))
  rw [expected,expected,← mul_sub,← Finset.sum_sub_distrib,abs_mul,
    abs_of_pos (half_pos (pow_pos (mesh_pos n) 3))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => step x)) (half_pos (pow_pos (mesh_pos n) 3)).le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,← volume_eq s n]
  ring

theorem den_bound (h : Diagonal p s) (m : ℝ) :
    ∃ C : ℝ, ∀ n, Mass.den (family p s n) m ≤ C := by
  obtain ⟨B,hB⟩ := expected_bound h m
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  let f := fun n => Mass.den (family p s n) m
  obtain ⟨M,hM⟩ := ((Set.finite_Iic N).image f).bddAbove
  refine ⟨max M (exp (|m| * B)), fun n => ?_⟩
  rcases le_total n N with hn|hn
  · exact le_max_of_le_left (hM (Set.mem_image_of_mem f hn))
  refine le_max_of_le_right ((Mass.upper _ _).trans (exp_le_exp.mpr ?_))
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hN n hn) (abs_nonneg _))

theorem finite_tilt (p : Parameters) (s n : ℕ) (m : ℝ) (f : (Torus n s → ℝ) → ℝ) :
    (∫ x, Tilt.realTiltWeight 0 m (Q p s n x) * f x ∂(torus p s n 0).toMeasure) =
      Mass.den (family p s n) m * ∫ x, f x ∂(torus p s n m).toMeasure := by
  have he (x) : Tilt.realTiltWeight 0 m (Q p s n x) =
      Mass.den (family p s n) m * Mass.ratio (family p s n) 0 m x := by
    rw [← Mass.factor]
    unfold Tilt.realTiltWeight Q
    congr 1
    ring
  rw [← prob_eq, ← prob_eq]
  simp_rw [he, mul_assoc, integral_const_mul, Mass.int_ratio]

theorem exp_moment (h : Diagonal p s) (a : ℝ) :
    ∃ C : ℝ, ∀ n, Integrable (fun x => exp (a * |Q p s n x|)) (torus p s n 0).toMeasure ∧
      (∫ x, exp (a * |Q p s n x|) ∂(torus p s n 0).toMeasure) ≤ C := by
  obtain ⟨A,hA⟩ := den_bound h (-2*a)
  obtain ⟨B,hB⟩ := den_bound h (2*a)
  refine ⟨A+B,fun n => ?_⟩
  let law := (torus p s n 0).toMeasure
  let w := fun m x => exp (m * Mass.center (family p s n) x)
  have hi (m : ℝ) : Integrable (w m) law := by
    unfold law
    rw [← prob_eq]
    exact Mass.exponential_integrable _ _
  have hw (m : ℝ) : (∫ x, w m x ∂law) = Mass.den (family p s n) m := by
    unfold law w
    rw [← prob_eq]
    simp_rw [Mass.factor, integral_const_mul, Mass.int_one, mul_one]
  have bound (x) : exp (a * |Q p s n x|) ≤ (w (-2*a) + w (2*a)) x := by
    rw [Pi.add_apply]
    rcases le_total 0 (Q p s n x) with hq|hq
    · rw [abs_of_nonneg hq]
      have eq : a * Q p s n x = -2*a * Mass.center (family p s n) x := by unfold Q; ring
      rw [eq]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hq]
      have eq : a * (-Q p s n x) = 2*a * Mass.center (family p s n) x := by unfold Q; ring
      rw [eq]
      exact le_add_of_nonneg_left (exp_pos _).le
  have hsum := (hi (-2*a)).add (hi (2*a))
  have hint : Integrable (fun x => exp (a * |Q p s n x|)) law :=
    hsum.mono_nonneg (measurable_const.mul (measurable_Q p s n).abs).exp.aestronglyMeasurable
      (ae_of_all _ fun x => (exp_pos _).le) (ae_of_all _ bound)
  refine ⟨hint,(integral_mono hint hsum bound).trans ?_⟩
  rw [integral_add' (hi _) (hi _),hw,hw]
  exact add_le_add (hA n) (hB n)

end Ordered.Mesh
end
