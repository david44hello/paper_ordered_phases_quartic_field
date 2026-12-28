-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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

namespace Ordered.Pressure

open Filter Topology

/-! ## §23. Reflected profile, thermal defect and geometric comparison

The argument uses the actual interval integrals. `Traces` represents one
ring count at a fixed radius. The two constant traces have periods L and
2L respectively. The loop trace is for the varying reflected profile.
-/

open MeasureTheory Set
open scoped Interval

def halfTime (R : ℝ) := R * Real.log 5
def rise (R t : ℝ) := Real.exp (t / R)
def profile (R t : ℝ) := rise R (min t (2 * halfTime R - t))

variable {R : ℝ}

theorem halfTime_pos (hR : 0 < R) : 0 < halfTime R :=
  mul_pos hR (Real.log_pos (by norm_num))

theorem rise_mem (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 (halfTime R)) :
    rise R t ∈ Icc 1 5 := by
  unfold rise
  refine ⟨Real.one_le_exp_iff.mpr (div_nonneg ht.1 hR.le), ?_⟩
  rw [← Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 5), div_le_iff₀ hR, mul_comm]
  exact ht.2

theorem profile_mem (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 (2 * halfTime R)) :
    profile R t ∈ Icc 1 5 := by
  apply rise_mem hR
  refine ⟨le_min ht.1 (sub_nonneg.mpr ht.2), min_le_iff.mpr ?_⟩
  rcases le_total t (halfTime R) with h | h
  · exact .inl h
  · exact .inr (by linarith)

theorem continuous_profile (R : ℝ) : Continuous (profile R) := by
  unfold profile rise
  fun_prop

theorem on_profile (hR : 0 < R) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 5)) :
    ContinuousOn (fun t => f (profile R t)) (Icc 0 (2 * halfTime R)) :=
  hf.comp (continuous_profile R).continuousOn (fun _ h => profile_mem hR h)

theorem integrable_profile (hR : 0 < R) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 5)) :
    IntervalIntegrable (fun t => f (profile R t)) volume 0 (2 * halfTime R) :=
  ContinuousOn.intervalIntegrable_of_Icc (by have := halfTime_pos hR; positivity)
    (on_profile hR hf)

/-- Uniform average on physical time, evaluated at the corresponding
constant dilation. -/
def avg (R : ℝ) (f : ℝ → ℝ) :=
  (∫ t in 0..2 * halfTime R, f (profile R t)) / (2 * halfTime R)

theorem avg_const (hR : 0 < R) (a : ℝ) : avg R (fun _ => a) = a := by
  have hL := halfTime_pos hR
  rw [avg, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

theorem avg_smul (R a : ℝ) (f : ℝ → ℝ) : avg R (fun x => a * f x) = a * avg R f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem avg_sub (hR : 0 < R) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 1 5)) (hg : ContinuousOn g (Icc 1 5)) :
    avg R (fun x => f x - g x) = avg R f - avg R g := by
  unfold avg
  rw [intervalIntegral.integral_sub (integrable_profile hR hf) (integrable_profile hR hg),
    sub_div]

theorem avg_add (hR : 0 < R) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 1 5)) (hg : ContinuousOn g (Icc 1 5)) :
    avg R (fun x => f x + g x) = avg R f + avg R g := by
  unfold avg
  rw [intervalIntegral.integral_add (integrable_profile hR hf) (integrable_profile hR hg),
    add_div]

theorem avg_mono (hR : 0 < R) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 1 5)) (hg : ContinuousOn g (Icc 1 5))
    (h : ∀ a ∈ Icc (1 : ℝ) 5, f a ≤ g a) : avg R f ≤ avg R g := by
  have ht : 0 < 2 * halfTime R := by have := halfTime_pos hR; positivity
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on ht.le (integrable_profile hR hf)
      (integrable_profile hR hg) fun _ ha => h _ (profile_mem hR ha)) ht.le

/-- Reflection turns the time average on the full period into the average
on the rising half, with no change in the time density. -/
theorem avg_rise (hR : 0 < R) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 5)) :
    avg R f = (∫ t in 0..halfTime R, f (rise R t)) / halfTime R := by
  have hL := halfTime_pos hR
  have hT : halfTime R ≤ 2 * halfTime R := by linarith
  have hf' := on_profile hR hf
  have ha := ContinuousOn.intervalIntegrable_of_Icc hL.le
    (hf'.mono (Icc_subset_Icc_right hT)) (μ := volume)
  have hb := ContinuousOn.intervalIntegrable_of_Icc hT
    (hf'.mono (Icc_subset_Icc_left hL.le)) (μ := volume)
  have e₁ : (∫ t in 0..halfTime R, f (profile R t)) =
      ∫ t in 0..halfTime R, f (rise R t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hL.le]
    intro t ht
    simp only [profile, min_eq_left (show t ≤ 2 * halfTime R - t by linarith [ht.2])]
  have e₂ : (∫ t in halfTime R..2 * halfTime R, f (profile R t)) =
      ∫ t in 0..halfTime R, f (rise R t) := by
    calc
      _ = ∫ t in halfTime R..2 * halfTime R, f (rise R (2 * halfTime R - t)) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hT]
        intro t ht
        simp only [profile, min_eq_right (show 2 * halfTime R - t ≤ t by linarith [ht.1])]
      _ = _ := by
        simpa only [sub_self, sub_zero, show 2 * halfTime R - halfTime R = halfTime R by ring]
          using intervalIntegral.integral_comp_sub_left (a := halfTime R) (b := 2 * halfTime R)
            (fun t => f (rise R t)) (2 * halfTime R)
  rw [avg, ← intervalIntegral.integral_add_adjacent_intervals ha hb, e₁, e₂]
  ring

structure Traces where
  short : ℝ → ℝ
  full : ℝ → ℝ
  loop : ℝ
  short_pos : ∀ a ∈ Icc (1 : ℝ) 5, 0 < short a
  full_pos : ∀ a ∈ Icc (1 : ℝ) 5, 0 < full a
  loop_pos : 0 < loop
  short_cont : ContinuousOn short (Icc 1 5)
  full_cont : ContinuousOn full (Icc 1 5)

namespace Traces

variable (D : Traces)

def logL (a : ℝ) := Real.log (D.short a)
def logT (a : ℝ) := Real.log (D.full a)
def thermal (a : ℝ) := 2 * D.logL a - D.logT a
def change (R : ℝ) := avg R D.logT - Real.log D.loop
def charge (R : ℝ) := 2 * avg R D.logL - Real.log D.loop

theorem logL_cont : ContinuousOn D.logL (Icc 1 5) :=
  D.short_cont.log (fun a ha => (D.short_pos a ha).ne')

theorem logT_cont : ContinuousOn D.logT (Icc 1 5) :=
  D.full_cont.log (fun a ha => (D.full_pos a ha).ne')

theorem thermal_cont : ContinuousOn D.thermal (Icc 1 5) :=
  (continuousOn_const.mul D.logL_cont).sub D.logT_cont

/-- Exact accounting identity behind (pr:paired). -/
theorem charge_eq (hR : 0 < R) : D.charge R = D.change R + avg R D.thermal := by
  unfold charge change thermal
  rw [avg_sub hR (f := fun a => 2 * D.logL a)
    (continuousOn_const.mul D.logL_cont) D.logT_cont, avg_smul]
  ring

/-- The physical input (fr:all) at the constant period L, with the sphere
area coefficient absorbed into the cost B. -/
def ThermalBound (B : ℝ) := ∀ a ∈ Icc (1 : ℝ) 5, D.thermal a ∈ Icc 0 B

theorem charge_bounds (hR : 0 < R) {B : ℝ} (h : D.ThermalBound B) :
    D.change R ≤ D.charge R ∧ D.charge R ≤ D.change R + B := by
  have hl := avg_mono hR (continuousOn_const (c := (0 : ℝ))) D.thermal_cont
    (fun a ha => (h a ha).1)
  have hr := avg_mono hR D.thermal_cont (continuousOn_const (c := B))
    (fun a ha => (h a ha).2)
  rw [avg_const hR] at hl hr
  rw [D.charge_eq hR]
  exact ⟨le_add_of_nonneg_right hl, add_le_add_right hr _⟩

end Traces

/-- A local density contributes the full time integral on a constant
profile minus its integral on the reflected one. The density may include
the entire spatial area and may depend on the ring count. -/
def contrast (R : ℝ) (f : ℝ → ℝ) (a : ℝ) :=
  2 * halfTime R * f a - ∫ t in 0..2 * halfTime R, f (profile R t)

theorem contrast_cont (R : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 5)) :
    ContinuousOn (contrast R f) (Icc 1 5) :=
  (continuousOn_const.mul hf).sub continuousOn_const

theorem avg_contrast (hR : 0 < R) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 5)) :
    avg R (contrast R f) = 0 := by
  have hL := halfTime_pos hR
  unfold contrast
  rw [avg_sub hR (f := fun a => 2 * halfTime R * f a)
    (g := fun _ => ∫ t in 0..2 * halfTime R, f (profile R t))
    (continuousOn_const.mul hf) continuousOn_const, avg_const hR, avg_smul, avg]
  field_simp
  ring

/-- Error in the pre-averaging comparison. `row` includes the stationary
line scalar terms, and `bulk` is the area times flat pressure. The common
free log normalization has already dropped out of the log difference. -/
def error (R : ℝ) (D : Traces) (row bulk : ℝ → ℝ) (a : ℝ) :=
  D.logT a - Real.log D.loop + contrast R row a - contrast R bulk a

theorem error_cont (R : ℝ) (D : Traces) {row bulk : ℝ → ℝ}
    (hr : ContinuousOn row (Icc 1 5)) (hb : ContinuousOn bulk (Icc 1 5)) :
    ContinuousOn (error R D row bulk) (Icc 1 5) :=
  ((D.logT_cont.sub continuousOn_const).add (contrast_cont R hr)).sub (contrast_cont R hb)

/-- Both extensive contributions cancel exactly before estimating anything. -/
theorem avg_error (hR : 0 < R) (D : Traces) {row bulk : ℝ → ℝ}
    (hr : ContinuousOn row (Icc 1 5)) (hb : ContinuousOn bulk (Icc 1 5)) :
    avg R (error R D row bulk) = D.change R := by
  have hlog : ContinuousOn (fun a => D.logT a - Real.log D.loop) (Icc 1 5) :=
    D.logT_cont.sub continuousOn_const
  unfold error
  rw [avg_sub hR (f := fun a => D.logT a - Real.log D.loop + contrast R row a)
        (hlog.add (contrast_cont R hr)) (contrast_cont R hb),
      avg_add hR hlog (contrast_cont R hr), avg_contrast hR hr, avg_contrast hR hb,
      avg_sub hR D.logT_cont (g := fun _ => Real.log D.loop) continuousOn_const,
      avg_const hR, add_zero, sub_zero]
  rfl

/-- Upper limit in eventual form, avoiding the default value of real
`limsup` for unbounded sequences. -/
def UpperLimit (f : ℕ → ℝ) (B : ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ B + ε

theorem upperLimit_of_limsup {f : ℕ → ℝ} {B : ℝ}
    (hb : IsBoundedUnder (· ≤ ·) atTop f) (h : limsup f atTop ≤ B) :
    UpperLimit f B := by
  intro ε hε
  exact (eventually_lt_of_limsup_lt (h.trans_lt (lt_add_of_pos_right _ hε)) hb).mono
    fun _ hn => hn.le

/-- Compactness supplies the uniformity needed before taking a profile
average. No continuity in ring count is used. -/
theorem uniform_of_converging_tests {F : ℕ → ℝ → ℝ} {B : ℝ}
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : ℕ → ℝ, (∀ i, a i ∈ Icc (1 : ℝ) 5) →
      ∀ x ∈ Icc (1 : ℝ) 5, Tendsto a atTop (𝓝 x) →
      UpperLimit (fun i => F (φ i) (a i)) B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ Icc (1 : ℝ) 5, F n a ≤ B + ε := by
  by_contra hn
  have hf : ∃ᶠ n in atTop, ¬ ∀ a ∈ Icc (1 : ℝ) 5, F n a ≤ B + ε := not_eventually.mp hn
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hf
  push Not at hbad
  choose a ha hv using hbad
  obtain ⟨x, hx, ψ, hψ, ht⟩ := isCompact_Icc.tendsto_subseq ha
  have hu := h (φ ∘ ψ) (hφ.comp hψ) (a ∘ ψ) (fun i => ha _) x hx ht ε hε
  obtain ⟨i, hi⟩ := hu.exists
  exact (hv (ψ i)).not_ge hi

/-- (pr:change) from the collar, transport and flat-chart comparison for
each converging sequence of test constants. Those geometric estimates
are the remaining physical input here. -/
theorem pr_change (hR : 0 < R) (D : ℕ → Traces) {row : ℕ → ℝ → ℝ} {bulk : ℝ → ℝ}
    (hr : ∀ n, ContinuousOn (row n) (Icc 1 5)) (hb : ContinuousOn bulk (Icc 1 5))
    {B : ℝ} (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : ℕ → ℝ,
      (∀ i, a i ∈ Icc (1 : ℝ) 5) → ∀ x ∈ Icc (1 : ℝ) 5, Tendsto a atTop (𝓝 x) →
      UpperLimit (fun i => error R (D (φ i)) (row (φ i)) bulk (a i)) B) :
    UpperLimit (fun n => (D n).change R) B := by
  intro ε hε
  filter_upwards [uniform_of_converging_tests
    (F := fun n => error R (D n) (row n) bulk) h ε hε] with n hn
  have ha := avg_mono hR (error_cont R (D n) (hr n) hb)
    (continuousOn_const (c := B + ε)) hn
  rwa [avg_error hR (D n) (hr n) hb, avg_const hR] at ha

namespace Traces

variable (D : Traces)

/-- Integrated log pressure on a rising subinterval. Differences of a
primitive make the additivity under arbitrary refinements explicit. -/
def primitive (R t : ℝ) :=
  ∫ s in 0..t, D.logL (rise R s) / halfTime R

def cost (R a b : ℝ) := D.primitive R b - D.primitive R a

def weight (R a b : ℝ) := Real.exp (-D.cost R a b)

def mass (R : ℝ) := (D.weight R 0 (halfTime R)) ^ 2 * D.loop

theorem weight_pos (R a b : ℝ) : 0 < D.weight R a b := Real.exp_pos _

theorem weight_mul (R a b c : ℝ) :
    D.weight R a b * D.weight R b c = D.weight R a c := by
  unfold weight cost
  rw [← Real.exp_add]
  congr 1
  ring

@[simp] theorem weight_same (R a : ℝ) : D.weight R a a = 1 := by
  simp [weight, cost]

theorem cost_integral (hR : 0 < R) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ halfTime R) :
    D.cost R a b = ∫ t in a..b, D.logL (rise R t) / halfTime R := by
  have hc : ContinuousOn (fun t => D.logL (rise R t) / halfTime R) (Icc 0 (halfTime R)) :=
    (D.logL_cont.comp (show Continuous (rise R) by unfold rise; fun_prop).continuousOn
      (fun _ ht => rise_mem hR ht)).div_const _
  have hi := ContinuousOn.intervalIntegrable_of_Icc ha
    (hc.mono (Icc_subset_Icc_right (hab.trans hb))) (μ := volume)
  have hj := ContinuousOn.intervalIntegrable_of_Icc hab
    (hc.mono (Icc_subset_Icc ha hb)) (μ := volume)
  rw [cost, primitive, primitive, ← intervalIntegral.integral_add_adjacent_intervals hi hj]
  ring

theorem cost_full (hR : 0 < R) : D.cost R 0 (halfTime R) = avg R D.logL := by
  rw [D.cost_integral hR le_rfl (halfTime_pos hR).le le_rfl, avg_rise hR D.logL_cont,
    intervalIntegral.integral_div]

/-- Both arcs use the same scalar. This is the mass for the whole loop. -/
theorem mass_eq (hR : 0 < R) : D.mass R = Real.exp (-D.charge R) := by
  rw [mass, weight, D.cost_full hR, sq, ← Real.exp_add, charge,
    neg_sub, sub_eq_add_neg, add_comm (Real.log _), Real.exp_add _ (Real.log D.loop),
    Real.exp_log D.loop_pos]
  congr 2
  ring

theorem mass_pos (R : ℝ) : 0 < D.mass R :=
  mul_pos (pow_pos (D.weight_pos _ _ _) _) D.loop_pos

theorem neg_log_mass (hR : 0 < R) : -Real.log (D.mass R) = D.charge R := by
  rw [D.mass_eq hR, Real.log_exp, neg_neg]

/-- Every finite subdivision, including both arbitrary collars. The
subinterval factors may be squared after telescoping or before. -/
theorem paired_subdivision (R : ℝ) (t : ℕ → ℝ) (m : ℕ) :
    (D.weight R 0 (t 0)) ^ 2 *
        (∏ i ∈ Finset.range m, D.weight R (t i) (t (i + 1)) ^ 2) *
        (D.weight R (t m) (halfTime R)) ^ 2 * D.loop = D.mass R := by
  have ht : ∀ j : ℕ, (D.weight R 0 (t 0)) ^ 2 *
        (∏ i ∈ Finset.range j, D.weight R (t i) (t (i + 1)) ^ 2) =
        (D.weight R 0 (t j)) ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, ← mul_pow, D.weight_mul]
  rw [ht, ← mul_pow, D.weight_mul, mass]

theorem mass_lower (hR : 0 < R) {B C : ℝ} (ht : D.ThermalBound B)
    (hg : D.change R ≤ C) : Real.exp (-(B + C)) ≤ D.mass R := by
  rw [D.mass_eq hR, Real.exp_le_exp, neg_le_neg_iff, add_comm]
  exact (D.charge_bounds hR ht).2.trans (add_le_add_left hg _)

end Traces

/-- The upper limit in (pr:change) costs one arbitrarily small extra
multiple of R² after fixing R. Neither constant depends on a partition. -/
theorem eventually_mass_lower (hR : 0 < R) (D : ℕ → Traces) {A B δ : ℝ}
    (ht : ∀ᶠ n in atTop, (D n).ThermalBound (A * R ^ 2))
    (hg : UpperLimit (fun n => (D n).change R) (B * R ^ 2)) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Real.exp (-((A + B + δ) * R ^ 2)) ≤ (D n).mass R := by
  filter_upwards [ht, hg (δ * R ^ 2) (by positivity)] with n ht' hg'
  rw [show (A + B + δ) * R ^ 2 = A * R ^ 2 + (B * R ^ 2 + δ * R ^ 2) by ring]
  exact (D n).mass_lower hR ht' hg'

end Ordered.Pressure
