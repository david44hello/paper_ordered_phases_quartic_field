-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Finite
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Std.Internal.Order.Automation
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Mass
open LatticeGibbs.Quartic

/-- A finite quartic family with variable quadratic coefficient
rᵢ + a³ m, representing a move of the mass at fixed mesh and side. -/
structure Family (I : Type) where
  J : I → I → ℝ
  field : I → ℝ
  r : I → ℝ
  l : I → ℝ
  pos : ∀ i, 0 < l i
  cell : ℝ

variable {I : Type} [Fintype I] (p : Family I)

def quad (m : ℝ) (i : I) := p.r i + p.cell * m

def Z (m : ℝ) := partitionFn p.J p.field (quad p m) p.l

def prob (m : ℝ) := gibbsLaw p.J p.field (quad p m) p.l p.pos

def dens (m : ℝ) := density p.J p.field (quad p m) p.l

def energy (x : I → ℝ) := p.cell / 2 * ∑ i, x i ^ 2

def ratio (m n : ℝ) (x : I → ℝ) := dens p n x / dens p m x

def secondRatio (m t : ℝ) := Z p m * Z p (m+2*t) / Z p (m+t)^2

theorem zpos (m : ℝ) : 0 < Z p m := partitionFn_pos _ _ _ _ p.pos

theorem dpos (m : ℝ) (x : I → ℝ) : 0 < dens p m x := density_pos _ _ _ _ p.pos x

theorem ratio_pos (m n : ℝ) (x : I → ℝ) : 0 < ratio p m n x :=
  div_pos (dpos p n x) (dpos p m x)

theorem int_dens (m : ℝ) (f : (I → ℝ) → ℝ) :
    (∫ x, f x ∂(prob p m).toMeasure) = ∫ x, dens p m x * f x := by
  change (∫ x, f x ∂gibbsMeasure p.J p.field (quad p m) p.l) = _
  rw [gibbsMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_density _ _ _ _) (by simp)]
  apply integral_congr_ae
  filter_upwards with x
  change (ENNReal.ofReal (dens p m x)).toReal * f x = dens p m x * f x
  rw [ENNReal.toReal_ofReal (dpos p m x).le]

theorem int_ratio (m n : ℝ) (f : (I → ℝ) → ℝ) :
    (∫ x, ratio p m n x * f x ∂(prob p m).toMeasure) =
      ∫ x, f x ∂(prob p n).toMeasure := by
  rw [int_dens, int_dens]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change dens p m x * (ratio p m n x * f x) = dens p n x * f x
  rw [← mul_assoc, ratio, mul_div_cancel₀ _ (dpos p m x).ne']

theorem int_one (m n : ℝ) :
    (∫ x, ratio p m n x ∂(prob p m).toMeasure) = 1 := by
  simpa using int_ratio p m n (fun _ => 1)

theorem ratio_integrable (m n : ℝ) :
    Integrable (ratio p m n) (prob p m).toMeasure :=
  integrable_of_integral_eq_one (int_one p m n)

theorem energy_integrable (m : ℝ) :
    Integrable (energy p) (prob p m).toMeasure := by
  unfold energy
  apply Integrable.const_mul
  refine integrable_finsetSum _ (fun i _ => ?_)
  simp_rw [sq]
  exact integrable_pair _ _ _ _ p.pos i i

theorem log_ratio (m n : ℝ) (x : I → ℝ) :
    Real.log (ratio p m n x) =
    Real.log (Z p m) - Real.log (Z p n) - (n-m) * energy p x := by
  have logd (b : ℝ) : Real.log (dens p b x) =
      -Real.log (Z p b) + logWeight p.J p.field (quad p b) p.l x := by
    change Real.log ((Z p b)⁻¹ * weight p.J p.field (quad p b) p.l x) = _
    rw [Real.log_mul (inv_ne_zero (zpos p b).ne') (weight_pos _ _ _ _ _).ne',
      Real.log_inv, weight, Real.log_exp]
  rw [ratio, Real.log_div (dpos p n x).ne' (dpos p m x).ne', logd, logd]
  have diff : logWeight p.J p.field (quad p n) p.l x -
      logWeight p.J p.field (quad p m) p.l x = -(n-m) * energy p x := by
    unfold logWeight energy quad
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith only [diff]

/-- Jensen's inequality applied at the first mass bounds the change in
log partition by the expected quadratic energy there. -/
theorem log_increment (m n : ℝ) :
    Real.log (Z p m) - Real.log (Z p n) ≤
      (n-m) * ∫ x, energy p x ∂(prob p m).toMeasure := by
  let a := Real.log (Z p m) - Real.log (Z p n)
  have ht (x : I → ℝ) : a - (n-m) * energy p x ≤ ratio p m n x - 1 := by
    rw [show a - (n-m) * energy p x = Real.log (ratio p m n x) from (log_ratio p m n x).symm]
    exact Real.log_le_sub_one_of_pos (ratio_pos p m n x)
  have h := integral_mono ((integrable_const a).sub ((energy_integrable p m).const_mul (n-m)))
    ((ratio_integrable p m n).sub (integrable_const 1)) ht
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) ((energy_integrable p m).const_mul _),
    integral_sub (ratio_integrable p m n) (integrable_const _), int_one, integral_const,
    integral_const, integral_const_mul, probReal_univ, one_smul, one_smul] at h
  exact sub_nonpos.mp (h.trans (sub_self _).le)


theorem second_pos (m t : ℝ) : 0 < secondRatio p m t :=
  div_pos (mul_pos (zpos _ _) (zpos _ _)) (pow_pos (zpos _ _) _)

theorem log_second (m t : ℝ) :
    Real.log (secondRatio p m t) =
      Real.log (Z p m) + Real.log (Z p (m+2*t)) - 2 * Real.log (Z p (m+t)) := by
  rw [secondRatio, Real.log_div (mul_pos (zpos p m) (zpos p _)).ne' (pow_pos (zpos p _) _).ne',
    Real.log_mul (zpos p _).ne' (zpos p _).ne', Real.log_pow]
  norm_num

theorem sq_ratio (m t : ℝ) (x : I → ℝ) :
    ratio p m (m+t) x ^ 2 = secondRatio p m t * ratio p m (m+2*t) x := by
  apply Real.log_injOn_pos (show 0 < _ from pow_pos (ratio_pos p m (m+t) x) 2)
    (show 0 < _ from mul_pos (second_pos p m t) (ratio_pos p m _ x))
  rw [Real.log_pow, Real.log_mul (second_pos p m t).ne' (ratio_pos p _ _ x).ne',
    log_second, log_ratio, log_ratio]
  push_cast
  ring

theorem sq_integrable (m t : ℝ) :
    Integrable (fun x => ratio p m (m+t) x ^ 2) (prob p m).toMeasure := by
  simp_rw [sq_ratio]
  exact (ratio_integrable p m _).const_mul _

theorem second_moment (m t : ℝ) :
    (∫ x, ratio p m (m+t) x ^ 2 ∂(prob p m).toMeasure) = secondRatio p m t := by
  simp_rw [sq_ratio, integral_const_mul, int_one, mul_one]

theorem distance_sq (m t : ℝ) :
    (∫ x, (ratio p m (m+t) x - 1)^2 ∂(prob p m).toMeasure) = secondRatio p m t - 1 := by
  have hi := (ratio_integrable p m (m+t)).const_mul 2
  simp only [sub_sq, mul_one, one_pow]
  have hsub : Integrable (fun x => ratio p m (m+t) x ^ 2 - 2 * ratio p m (m+t) x)
      (prob p m).toMeasure := (sq_integrable p m t).sub hi
  rw [integral_add hsub (integrable_const _),
      integral_sub (sq_integrable p m t) hi, second_moment, integral_const_mul, int_one,
      integral_const, probReal_univ, one_smul]
  ring

def expected (m : ℝ) := ∫ x, energy p x ∂(prob p m).toMeasure

/-- The centered energy in the paper is obtained by subtracting the
same constant at both masses. It cancels from the difference below. -/
theorem sandwich (m t : ℝ) :
    1 ≤ secondRatio p m t ∧
    secondRatio p m t ≤ Real.exp (t * (expected p m - expected p (m+2*t))) := by
  constructor
  · apply sub_nonneg.mp
    rw [← distance_sq]
    exact integral_nonneg fun _ => sq_nonneg _
  · rw [← Real.log_le_iff_le_exp (second_pos p m t), log_second]
    unfold expected
    linarith only [log_increment p m (m+t), log_increment p (m+2*t) (m+t)]


theorem ratio_mem (m t : ℝ) : MemLp (ratio p m (m+t)) 2 (prob p m).toMeasure :=
  (memLp_two_iff_integrable_sq (ratio_integrable p m _).aestronglyMeasurable).mpr
    (sq_integrable p m t)

theorem moment_bound (m t : ℝ) {F : (I → ℝ) → ℝ}
    (hF : MemLp F 2 (prob p m).toMeasure) {r : ℝ} (hr : 0 < r) :
    2*r * |(∫ x, F x ∂(prob p (m+t)).toMeasure) - ∫ x, F x ∂(prob p m).toMeasure| ≤
      r^2 * (secondRatio p m t - 1) + ∫ x, F x ^ 2 ∂(prob p m).toMeasure := by
  let μ := (prob p m).toMeasure
  let w := ratio p m (m+t)
  have hsub : MemLp (fun x => w x - 1) 2 μ :=
    (ratio_mem p m t).sub (memLp_const _)
  have hi := (ratio_mem p m t).integrable_mul hF
  have hi' := hF.integrable (by norm_num)
  have hs := hsub.integrable_sq.const_mul (r^2)
  have h := norm_integral_le_of_norm_le (hs.add hF.integrable_sq)
    (f := fun x => 2*r * (w x * F x - F x)) (by
      filter_upwards with x
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_le]
      constructor <;> linarith only [sq_nonneg (r*(w x-1) - F x), sq_nonneg (r*(w x-1) + F x)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*r),
    integral_add hs hF.integrable_sq, integral_const_mul] at h
  have hi'' : Integrable (fun x => w x * F x) μ := hi
  rw [integral_sub hi'' hi'] at h
  unfold w μ at h
  rw [int_ratio, distance_sq] at h
  exact h

section Limits
variable {V : ℕ → Type} [∀ n, Fintype (V n)] (q : ∀ n, Family (V n))
    {m : ℝ} {t : ℕ → ℝ}

/-- Uniform control of the difference of the two expected energies suffices
for L² convergence of the relative density. -/
theorem second_limit (ht : Tendsto t atTop (𝓝 0))
    {M : ℝ} (hb : ∀ᶠ n in atTop,
      |expected (q n) m - expected (q n) (m+2*t n)| ≤ M) :
    Tendsto (fun n => secondRatio (q n) m (t n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n => Real.exp (|t n| * M)) atTop (𝓝 1) := by
    simpa using (ht.abs.mul_const M).rexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => (sandwich (q n) m (t n)).1) ?_
  filter_upwards [hb] with n hn
  exact (sandwich (q n) m (t n)).2.trans (Real.exp_le_exp.mpr
    ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hn (abs_nonneg _))))

/-- Transfer the expectation of any sequence of observables whose second
moments stay bounded at the fixed mass. -/
theorem move (ht : Tendsto t atTop (𝓝 0))
    {M : ℝ} (hb : ∀ᶠ n in atTop,
      |expected (q n) m - expected (q n) (m+2*t n)| ≤ M)
    (F : ∀ n, (V n → ℝ) → ℝ)
    {C : ℝ} (hF : ∀ᶠ n in atTop, MemLp (F n) 2 (prob (q n) m).toMeasure ∧
      (∫ x, F n x ^ 2 ∂(prob (q n) m).toMeasure) ≤ C) :
    Tendsto (fun n => (∫ x, F n x ∂(prob (q n) (m+t n)).toMeasure) -
      ∫ x, F n x ∂(prob (q n) m).toMeasure) atTop (𝓝 0) := by
  have hlim := second_limit q ht hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := (|C|+1)/ε
  have hr : 0 < r := by unfold r; positivity
  have hsmall : Tendsto (fun n => r^2 * (secondRatio (q n) m (t n) - 1)) atTop (𝓝 0) := by
    simpa using (hlim.sub_const 1).const_mul (r^2)
  filter_upwards [hF, hsmall.eventually (gt_mem_nhds zero_lt_one)] with n hn hs
  rw [Real.dist_eq, sub_zero]
  have h := (moment_bound (q n) m (t n) hn.1 hr).trans (add_le_add hs.le hn.2)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*r by positivity)
  have eq : r * ε = |C| + 1 := div_mul_cancel₀ _ hε.ne'
  linarith only [h, eq, le_abs_self C, abs_nonneg C]


/-- At each mesh the event is allowed to be any measurable subset of
that mesh's configuration space. The estimate is uniform over events. -/
theorem variation (ht : Tendsto t atTop (𝓝 0))
    {M : ℝ} (hb : ∀ᶠ n in atTop,
      |expected (q n) m - expected (q n) (m+2*t n)| ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : Set (V n → ℝ), MeasurableSet A →
      |(prob (q n) (m+t n)).toMeasure.real A - (prob (q n) m).toMeasure.real A| < ε := by
  let r := 1/ε
  have hr : 0 < r := by unfold r; positivity
  have hsmall : Tendsto (fun n => r^2 * (secondRatio (q n) m (t n) - 1)) atTop (𝓝 0) := by
    simpa using ((second_limit q ht hb).sub_const 1).const_mul (r^2)
  filter_upwards [hsmall.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro A hA
  let μ := (prob (q n) m).toMeasure
  have hf : MemLp (A.indicator (1 : (V n → ℝ) → ℝ)) 2 μ :=
    (memLp_const (1:ℝ)).indicator hA.nullMeasurableSet
  have bound : (∫ x, (A.indicator (1 : (V n → ℝ) → ℝ) x)^2 ∂μ) ≤ 1 := by
    have hi := integral_mono hf.integrable_sq (integrable_const (1:ℝ))
      (show (fun x => (A.indicator (1 : (V n → ℝ) → ℝ) x)^2) ≤ (fun _ => (1:ℝ)) from
        fun x => by by_cases h : x ∈ A <;> simp [h])
    simpa using hi
  have h := (moment_bound (q n) m (t n) hf hr).trans_lt (add_lt_add_of_lt_of_le hn bound)
  rw [integral_indicator_one hA, integral_indicator_one hA] at h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*r by positivity)
  rw [mul_assoc 2 r ε, show r * ε = 1 from div_mul_cancel₀ _ hε.ne', mul_one]
  exact h.trans_le (by norm_num)

end Limits

end Mass

end QuarticField
end
