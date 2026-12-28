-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeFree
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## From cutoff estimates to the exponential interaction

Use the subsequence of longitude cutoffs `N = 16^n`. Then the cutoff
error is bounded in p-th mean by `C p² (1/2)^n` and the cutoff interaction
is bounded below by `-C n²`. We integrate a telescoping series of bounded
continuous functions. The layer from `n` to `n+1` is controlled by the
moment of order `n²`, which yields a summable bound common to all grids.
-/

open MeasureTheory

/-- The probability spaces may vary, also between the two periods. -/
structure Interaction where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  V : Ω → ℝ
  cut : ℕ → Ω → ℝ
  measurable : Measurable V
  cut_measurable : ∀ n, Measurable (cut n)

attribute [instance] Interaction.meas Interaction.prob

namespace Interaction

def weight (X : Interaction) := ∫ z, exp (-X.V z) ∂X.μ

def errorSize (C : ℝ) (p n : ℕ) := C * (p : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n

/-- External cutoff estimates, at `N = 16^n`. The same constant can be
enlarged to cover all the grids of a given fixed-ring limit. -/
structure Control (X : Interaction) (C : ℝ) : Prop where
  pos : 0 < C
  lower : ∀ n : ℕ, 1 ≤ n → ∀ᵐ z ∂X.μ, -C * (n : ℝ) ^ 2 ≤ X.cut n z
  moment : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, 2 ≤ p →
    Integrable (fun z => |X.V z - X.cut n z| ^ p) X.μ ∧
    (∫ z, |X.V z - X.cut n z| ^ p ∂X.μ) ≤ errorSize C p n ^ p

/-- Weak convergence is only required at fixed finite cutoff. -/
def CutoffLimit (X : ℕ → Interaction) (Y : Interaction) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f : ℝ → ℝ, Continuous f → (∃ A, ∀ x, |f x| ≤ A) →
    Tendsto (fun i => ∫ z, f ((X i).cut n z) ∂(X i).μ) atTop (𝓝 (∫ z, f (Y.cut n z) ∂Y.μ))

def clip (y x : ℝ) := exp (min (-x) y)

theorem clip_continuous (y : ℝ) : Continuous (clip y) := by unfold clip; fun_prop

theorem clip_le (y x : ℝ) : clip y x ≤ exp y := exp_le_exp.mpr (min_le_right _ _)

private theorem exp_sub_bound {u v y : ℝ} (hu : u ≤ y) (_hv : v ≤ y) :
    exp u - exp v ≤ exp y * |u - v| := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (v - u)) (exp_pos u).le
  rw [← exp_add, add_sub_cancel] at h
  refine le_trans (b := exp u * (u - v)) (by linarith) ?_
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) (abs_nonneg _))

theorem clip_lipschitz (y x z : ℝ) : |clip y x - clip y z| ≤ exp y * |x - z| := by
  have h : |min (-x) y - min (-z) y| ≤ |x - z| := by
    rw [abs_le]
    rcases le_total (-x) y with hx | hx <;>
      rcases le_total (-z) y with hz | hz <;>
      simp only [min_eq_left hx, min_eq_right hx, min_eq_left hz, min_eq_right hz] <;>
      constructor <;> linarith [le_abs_self (x-z), neg_le_abs (x-z)]
  refine (abs_le.mpr ⟨?_, exp_sub_bound (min_le_right _ _) (min_le_right _ _)⟩).trans
    (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  rw [neg_le_sub_iff_le_add]
  have h' := exp_sub_bound (min_le_right (-z) y) (min_le_right (-x) y)
  rw [abs_sub_comm] at h'
  linarith

theorem clip_integrable (X : Interaction) {f : X.Ω → ℝ} (hf : Measurable f) (y : ℝ) :
    Integrable (fun z => clip y (f z)) X.μ :=
  (integrable_const (exp y)).mono'
    (((clip_continuous y).measurable.comp hf).aestronglyMeasurable)
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (show 0 < clip y (f z) from exp_pos _)]
      exact clip_le _ _)

def level (C : ℝ) (n : ℕ) := (C + 1) * (n : ℝ) ^ 2

def layer (C : ℝ) : ℕ → ℝ → ℝ
  | 0 => clip 0
  | n+1 => fun x => clip (level C (n+1)) x - clip (level C n) x

theorem layer_nonneg {C : ℝ} (hC : 0 < C) (n : ℕ) (x : ℝ) : 0 ≤ layer C n x := by
  cases n with
  | zero => exact (exp_pos _).le
  | succ n =>
    rw [layer, sub_nonneg, clip, clip, exp_le_exp]
    apply min_le_min le_rfl
    unfold level
    gcongr
    exact Nat.le_succ _

theorem layer_integrable (X : Interaction) (C : ℝ) (n : ℕ) :
    Integrable (fun z => layer C n (X.V z)) X.μ := by
  cases n with
  | zero => exact X.clip_integrable X.measurable 0
  | succ n => exact (X.clip_integrable X.measurable _).sub (X.clip_integrable X.measurable _)

theorem layer_sum {C : ℝ} (hC : 0 < C) (x : ℝ) :
    HasSum (fun n => layer C n x) (exp (-x)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => layer_nonneg hC n x)]
  have htel (m : ℕ) : ∑ n ∈ range (m+1), layer C n x = clip (level C m) x := by
    induction m with
    | zero => simp [layer, level]
    | succ m ih => rw [sum_range_succ, ih, layer]; ring
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨m,hm⟩ := exists_nat_gt (-x)
  filter_upwards [eventually_ge_atTop (m+2)] with n hn
  obtain _ | n := n
  · omega
  rw [htel, clip, min_eq_left]
  unfold level
  have hnm : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith [mul_nonneg hC.le (sq_nonneg (n : ℝ))]

def majorant (C : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => if n < 2 then exp (level C (n+1))
    else exp (level C (n+1)) * errorSize C (n^2) n ^ (n^2)

theorem majorant_summable {C : ℝ} (hC : 0 < C) : Summable (majorant C) := by
  rw [← summable_nat_add_iff 1]
  refine (summable_geometric_of_lt_one (exp_pos (-1)).le
    (exp_lt_one_iff.mpr (by norm_num))).of_norm_bounded_eventually_nat ?_
  have hlim : Tendsto (fun n : ℕ => errorSize C (n^2) n) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one 4
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul C
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    unfold errorSize
    push_cast
    ring
  filter_upwards [eventually_ge_atTop 2, hlim.eventually
    (gt_mem_nhds (exp_pos (-(4 * (C + 1) + 1))))] with n hn h
  rw [majorant, ite_eq_right (not_lt.mpr hn), Real.norm_eq_abs, abs_of_nonneg (by
    unfold errorSize
    positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by unfold errorSize; positivity) (le_of_lt h) (n^2)) (exp_pos _).le) ?_
  rw [← exp_natCast_mul, ← exp_add, ← exp_natCast_mul, exp_le_exp]
  unfold level
  push_cast
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hsq : ((n : ℝ) + 1)^2 ≤ 4 * (n : ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ C+1 by linarith)]

variable {X Y : Interaction} {C : ℝ}

theorem Control.layer_bound (h : X.Control C) (n : ℕ) :
    (∫ z, layer C n (X.V z) ∂X.μ) ≤ majorant C n := by
  cases n with
  | zero =>
    have hu := integral_mono (X.layer_integrable C 0) (integrable_const 1)
      (fun z => show layer C 0 (X.V z) ≤ 1 by simpa [layer] using clip_le 0 (X.V z))
    simpa [majorant] using hu
  | succ n =>
    have hu (z : X.Ω) : layer C (n+1) (X.V z) ≤ exp (level C (n+1)) := by
      rw [layer]
      exact (sub_le_self _ (exp_pos _).le).trans (clip_le _ _)
    rw [majorant]
    split
    · simpa using integral_mono (X.layer_integrable C (n+1))
        (integrable_const (exp (level C (n+1)))) hu
    next hn =>
      have hn₁ : 1 ≤ n := by omega
      have hn₂ : 2 ≤ n ^ 2 := by nlinarith
      obtain ⟨hi,hb⟩ := h.moment n hn₁ (n^2) hn₂
      apply le_trans _ (mul_le_mul_of_nonneg_left hb (exp_pos (level C (n+1))).le)
      rw [← integral_const_mul]
      refine integral_mono_ae (X.layer_integrable C (n+1))
        (hi.const_mul (exp (level C (n+1)))) ?_
      filter_upwards [h.lower n hn₁] with z hz
      by_cases hl : -X.V z ≤ level C n
      · have hh : layer C (n+1) (X.V z) ≤ 0 := by
          rw [layer, sub_nonpos, clip, clip, min_eq_left hl, exp_le_exp]
          exact min_le_left _ _
        exact hh.trans (by positivity)
      · refine (hu z).trans (le_mul_of_one_le_right (exp_pos _).le
          (one_le_pow₀ ?_))
        apply le_trans _ (neg_le_abs _)
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
        unfold level at hl
        nlinarith

theorem Control.hasSum_weight (h : X.Control C) :
    HasSum (fun n => ∫ z, layer C n (X.V z) ∂X.μ) X.weight := by
  have hs : Summable (fun n => ∫ z, ‖layer C n (X.V z)‖ ∂X.μ) := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (layer_nonneg h.pos _ _)]
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => layer_nonneg h.pos _ _)
      h.layer_bound (majorant_summable h.pos)
  have ht := hasSum_integral_of_summable_integral_norm (X.layer_integrable C) hs
  simp_rw [(layer_sum h.pos _).tsum_eq] at ht
  exact ht

theorem Control.weight_pos (h : X.Control C) : 0 < X.weight := by
  have hp : 0 < ∫ z, layer C 0 (X.V z) ∂X.μ :=
    integral_exp_pos (f := fun z => min (-X.V z) 0) (X.layer_integrable C 0)
  exact hp.trans_le (le_hasSum h.hasSum_weight 0
    (fun n _ => integral_nonneg fun _ => layer_nonneg h.pos n _))

theorem Control.exp_integrable (h : X.Control C) : Integrable (fun z => exp (-X.V z)) X.μ := by
  by_contra hh
  exact h.weight_pos.ne' (integral_undef hh)

/-- Error in the bounded test from a second moment estimate. -/
theorem Control.clip_error (h : X.Control C) (y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |(∫ z, clip y (X.V z) ∂X.μ) - (∫ z, clip y (X.cut n z) ∂X.μ)| ≤
      exp y * errorSize C 2 n := by
  let a := errorSize C 2 n
  have ha : 0 < a := by have := h.pos; unfold a errorSize; positivity
  have hv := X.clip_integrable X.measurable y
  have hw := X.clip_integrable (X.cut_measurable n) y
  obtain ⟨hint,h₂⟩ := h.moment n hn 2 le_rfl
  rw [← integral_sub hv hw]
  apply abs_integral_le_integral_abs.trans
  let B (z : X.Ω) := exp y * ((|X.V z - X.cut n z| ^ 2 + a ^ 2) / (2 * a))
  have hB : Integrable B X.μ :=
    ((hint.add (integrable_const (a^2))).div_const (2*a)).const_mul (exp y)
  refine (integral_mono (hv.sub hw).abs hB (fun z => ?_)).trans ?_
  · apply (clip_lipschitz _ _ _).trans
    unfold B
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos y).le
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|X.V z - X.cut n z| - a)]
  · unfold B
    rw [integral_const_mul, integral_div, integral_add hint (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos y).le
    rw [div_le_iff₀ (by positivity)]
    change _ + a ^ 2 ≤ a * (2 * a)
    change _ ≤ a ^ 2 at h₂
    linarith

variable {U : ℕ → Interaction}

theorem CutoffLimit.tendsto_clip (h : CutoffLimit U Y)
    (hU : ∀ i, (U i).Control C) (hY : Y.Control C) (y : ℝ) :
    Tendsto (fun i => ∫ z, clip y ((U i).V z) ∂(U i).μ) atTop
      (𝓝 (∫ z, clip y (Y.V z) ∂Y.μ)) := by
  have ht : Tendsto (fun n => exp y * errorSize C 2 n) atTop (𝓝 0) := by
    simpa [errorSize] using!
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
        (by norm_num)).const_mul (C * (↑(2 : ℕ) : ℝ)^2)).const_mul (exp y)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₃ : 0 < ε / 3 := by linarith
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds h₃))).exists
  have hw := h n hn (clip y) (clip_continuous y) ⟨exp y, fun x => by
    rw [abs_of_pos (show 0 < clip y x from exp_pos _)]
    exact clip_le y x⟩
  filter_upwards [Metric.tendsto_nhds.mp hw _ h₃] with i hi
  have hx := (hU i).clip_error y hn
  have hy := hY.clip_error y hn
  rw [Real.dist_eq] at hi ⊢
  rw [abs_lt] at hi ⊢
  rw [abs_le] at hx hy
  constructor <;> linarith

theorem CutoffLimit.tendsto_layer (h : CutoffLimit U Y)
    (hU : ∀ i, (U i).Control C) (hY : Y.Control C) (n : ℕ) :
    Tendsto (fun i => ∫ z, layer C n ((U i).V z) ∂(U i).μ) atTop
      (𝓝 (∫ z, layer C n (Y.V z) ∂Y.μ)) := by
  cases n with
  | zero => exact h.tendsto_clip hU hY 0
  | succ n =>
    have he (X : Interaction) : (∫ z, layer C (n+1) (X.V z) ∂X.μ) =
        (∫ z, clip (level C (n+1)) (X.V z) ∂X.μ) - ∫ z, clip (level C n) (X.V z) ∂X.μ :=
      integral_sub (X.clip_integrable X.measurable _) (X.clip_integrable X.measurable _)
    simp_rw [he]
    exact (h.tendsto_clip hU hY _).sub (h.tendsto_clip hU hY _)

/-- Passage through the unbounded Boltzmann exponential from finite-cutoff
weak convergence and the two quantitative cutoff estimates. -/
theorem CutoffLimit.tendsto_weight (h : CutoffLimit U Y)
    (hU : ∀ i, (U i).Control C) (hY : Y.Control C) :
    Tendsto (fun i => (U i).weight) atTop (𝓝 Y.weight) := by
  simp_rw [← hY.hasSum_weight.tsum_eq, ← (hU _).hasSum_weight.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (majorant_summable hY.pos)
    (h.tendsto_layer hU hY) (Eventually.of_forall fun i n => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg
    (fun z => layer_nonneg hY.pos n ((U i).V z)))]
  exact (hU i).layer_bound n

theorem CutoffLimit.tendsto_log_weight (h : CutoffLimit U Y)
    (hU : ∀ i, (U i).Control C) (hY : Y.Control C) :
    Tendsto (fun i => log (U i).weight) atTop (𝓝 (log Y.weight)) :=
  (h.tendsto_weight hU hY).log hY.weight_pos.ne'

end Interaction

end Ordered.Longitude
