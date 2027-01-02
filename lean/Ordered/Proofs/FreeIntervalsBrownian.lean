-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesBrownian
public import Ordered.Proofs.FreeIntervalsFrame
public import Mathlib.Probability.ProductMeasure

/-! §22. Construct a stationary countable family of independent real OU
oscillators on one Brownian space. The i-th bridge uses only [i,i+1].
Logistic time followed by variance normalization gives the OU covariance
on the whole real line, without choosing a common origin in physical time. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals

open ProbabilityTheory Ordered.RingModes.Noise
namespace OU

abbrev State := ℕ → ℝ
abbrev Rate := LineOperator.Oscillator.Frequencies
def μ : Measure State := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

def W (t : ℝ≥0) (x : Path) := x t
def inc (i : ℕ) (u : ℝ≥0) := W (i + u) - W i

theorem W_mem (t : ℝ≥0) : MemLp (W t) 2 law :=
  (original.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

theorem inc_mem (i : ℕ) (u : ℝ≥0) : MemLp (inc i u) 2 law :=
  (W_mem _).sub (W_mem _)

theorem inc_mean (i : ℕ) (u : ℝ≥0) : (∫ x, inc i u x ∂law) = 0 := by
  rw [inc,integral_sub' ((W_mem _).integrable (by norm_num))
    ((W_mem _).integrable (by norm_num))]
  exact sub_eq_zero.mpr ((original.integral_eval _).trans (original.integral_eval _).symm)

theorem inc_cov (i j : ℕ) {u v : ℝ≥0} (hu : u ≤ 1) (hv : v ≤ 1) :
    covariance (inc i u) (inc j v) law = if i = j then ↑(min u v) else (0:ℝ) := by
  rw [inc,inc,covariance_sub_sub (W_mem _) (W_mem _) (W_mem _) (W_mem _)]
  have h (s t : ℝ≥0) : covariance (W s) (W t) law = ↑(min s t) :=
    original.covariance_eval s t
  simp only [h]
  rcases lt_trichotomy i j with hij|rfl|hij
  · have he : (i:ℝ≥0) + u ≤ j :=
      (add_le_add le_rfl hu).trans (by exact_mod_cast hij)
    have hij' : (i:ℝ≥0) ≤ j := by exact_mod_cast hij.le
    rw [ite_eq_right hij.ne,min_eq_left (he.trans (le_add_of_nonneg_right (show 0 ≤ v by positivity))),
      min_eq_left he,min_eq_left (hij'.trans (le_add_of_nonneg_right (show 0 ≤ v by positivity))),
      min_eq_left hij']
    ring
  · rw [ite_eq_left rfl,min_add_add_left,
      min_eq_right (le_add_of_nonneg_right (show 0 ≤ u by positivity)),
      min_eq_left (le_add_of_nonneg_right (show 0 ≤ v by positivity)),min_self]
    push_cast
    ring
  · have he : (j:ℝ≥0) + v ≤ i :=
      (add_le_add le_rfl hv).trans (by exact_mod_cast hij)
    have hij' : (j:ℝ≥0) ≤ i := by exact_mod_cast hij.le
    rw [ite_eq_right hij.ne',min_eq_right (he.trans (le_add_of_nonneg_right (show 0 ≤ u by positivity))),
      min_eq_right (hij'.trans (le_add_of_nonneg_right (show 0 ≤ u by positivity))),min_eq_right he,
      min_eq_right hij']
    ring

def tick (r : ℝ) : ℝ≥0 := ⟨r^2 / (1+r^2),by positivity⟩

theorem tick_le (r : ℝ) : tick r ≤ 1 :=
  (div_le_one (by positivity : 0 < 1+r^2)).mpr (by linarith)

theorem tick_mono {r s : ℝ} (hr : 0 < r) (h : r ≤ s) : tick r ≤ tick s := by
  change r^2 / (1+r^2) ≤ s^2 / (1+s^2)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

def bridge (i : ℕ) (r : ℝ) : Path → ℝ :=
  (r⁻¹+r) • inc i (tick r) - r • inc i 1

theorem bridge_mean (i : ℕ) (r : ℝ) : (∫ x, bridge i r x ∂law) = 0 := by
  simp only [bridge,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [integral_sub (((inc_mem _ _).integrable (by norm_num)).const_mul _)
    (((inc_mem _ _).integrable (by norm_num)).const_mul _),
    integral_const_mul,integral_const_mul,inc_mean,inc_mean]
  ring

theorem bridge_cov (i j : ℕ) (r s : ℝ) :
    covariance (bridge i r) (bridge j s) law =
    if i = j then (r⁻¹+r)*(s⁻¹+s)*↑(min (tick r) (tick s)) -
      (r⁻¹+r)*s*(tick r:ℝ) - r*(s⁻¹+s)*(tick s:ℝ) + r*s else 0 := by
  rw [bridge,bridge,covariance_sub_sub ((inc_mem _ _).const_smul _)
    ((inc_mem _ _).const_smul _) ((inc_mem _ _).const_smul _) ((inc_mem _ _).const_smul _)]
  simp only [covariance_smul_left,covariance_smul_right,inc_cov i j (tick_le r) (tick_le s),
    inc_cov i j (tick_le r) le_rfl,inc_cov i j le_rfl (tick_le s),inc_cov i j le_rfl le_rfl,
    min_eq_left (tick_le r),min_eq_right (tick_le s),min_self,NNReal.coe_one]
  split_ifs <;> ring

theorem bridge_same (i : ℕ) {r s : ℝ} (hr : 0 < r) (h : r ≤ s) :
    covariance (bridge i r) (bridge i s) law = r/s := by
  have hs := hr.trans_le h
  rw [bridge_cov,ite_eq_left rfl,min_eq_left (tick_mono hr h)]
  have coe_tick (z : ℝ) : (tick z : ℝ) = z^2/(1+z^2) := rfl
  rw [coe_tick,coe_tick]
  field_simp
  ring

def scale (R : Rate) (i : ℕ) (t : ℝ) := Real.exp (R.ω i * t)
def coord (R : Rate) (t : ℝ) (i : ℕ) := bridge i (scale R i t)
def x (R : Rate) (t : ℝ) (ω : Path) (i : ℕ) := coord R t i ω

variable (R : Rate)

theorem meas (t : ℝ) (i : ℕ) : Measurable (coord R t i) := by
  unfold coord bridge inc W
  fun_prop

theorem x_meas (t : ℝ) : Measurable (x R t) := Measurable.of_eval (meas R t)

theorem mean (t : ℝ) (i : ℕ) : (∫ ω, coord R t i ω ∂law) = 0 := bridge_mean _ _

theorem cov_le (i : ℕ) {t s : ℝ} (h : t ≤ s) :
    covariance (coord R t i) (coord R s i) law = Real.exp (-(s-t) * R.ω i) := by
  have he : scale R i t ≤ scale R i s :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (zero_le_one.trans (R.gap i)))
  rw [coord,coord,bridge_same i (show 0 < scale R i t from Real.exp_pos _) he,scale,scale,← Real.exp_sub]
  congr 1
  ring

theorem cov (t s : ℝ) (i j : ℕ) : covariance (coord R t i) (coord R s j) law =
    if i = j then Real.exp (-|s-t| * R.ω i) else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    rcases le_total t s with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),cov_le R i h]
    rw [covariance_comm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),cov_le R i h]
  rw [coord,coord,bridge_cov,ite_eq_right h,ite_eq_right h]

/-- Joint Gaussianity over all (time, real mode) indices. -/
theorem gaussian : IsGaussianProcess (fun p : ℝ × ℕ => coord R p.1 p.2) law := by
  classical
  apply original.isGaussianProcess.of_isGaussianProcess
  rintro ⟨t,i⟩
  let r := scale R i t
  let I : Finset ℝ≥0 := {(i:ℝ≥0), i + tick r, (i:ℝ≥0)+1}
  let L (t : ℝ≥0) (ht : t ∈ I) : (I → ℝ) →L[ℝ] ℝ := .proj ⟨t,ht⟩
  let Δ (u : ℝ≥0) (hu : (i:ℝ≥0)+u ∈ I) := L (i+u) hu - L i (by simp [I])
  exact ⟨I,(r⁻¹+r) • Δ (tick r) (by simp [I]) - r • Δ 1 (by simp [I]),fun _ => rfl⟩

end OU

end Ordered.MeridianApprox.FreeIntervals
end
