-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeFree

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Scalar time covariance on a fixed longitude mode -/

def amplitude (e w : ℝ) := 2 * w * √(1 + (e * w / 2) ^ 2)

def profile (v A t : ℝ) := exp (-(v * |t|)) / A

def line (e w : ℝ) := profile (eta e w) (amplitude e w)

def loop (v A P t : ℝ) :=
  (exp (-(v * t)) + exp (-(v * (P - t)))) / A / (1 - exp (-(P * v)))

def image (v A P : ℝ) := loop v A P 0 - profile v A 0

theorem amplitude_le {w : ℝ} (e : ℝ) (hw : 0 ≤ w) : 2 * w ≤ amplitude e w := by
  have h : 1 ≤ √(1 + (e * w / 2) ^ 2) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (e * w / 2)]
  exact le_mul_of_one_le_right (by positivity) h

theorem amplitude_pos {w : ℝ} (e : ℝ) (hw : 0 < w) : 0 < amplitude e w :=
  (mul_pos two_pos hw).trans_le (amplitude_le e hw.le)

theorem eta_mul {e : ℝ} (he : 0 < e) (w : ℝ) : eta e w * e = step e w :=
  div_mul_cancel₀ _ he.ne'

private theorem recurrence {e : ℝ} (he : 0 < e) (w : ℝ) {t : ℝ} (ht : e ≤ t) :
    (2 + (e * w) ^ 2) * line e w t - line e w (t + e) - line e w (t - e) = 0 := by
  unfold line profile
  rw [abs_of_nonneg (he.le.trans ht), abs_of_nonneg (by linarith : 0 ≤ t + e),
    abs_of_nonneg (sub_nonneg.mpr ht), mul_add, mul_sub, eta_mul he,
    neg_add, neg_sub, sub_eq_add_neg (step e w), exp_add, exp_add, ← step_cosh, cosh_eq]
  ring

theorem line_even (e w t : ℝ) : line e w (-t) = line e w t := by
  simp [line, profile]

/-- Relative to weight `e`, the unit impulse of the precision operator
`w² - Δ_e` is `1/e` at zero. This is the equation multiplied by `e²`. -/
theorem line_impulse {e w : ℝ} (he : 0 < e) (hw : 0 < w) (j : ℤ) :
    (2 + (e * w) ^ 2) * line e w (j * e) -
      line e w (j * e + e) - line e w (j * e - e) = if j = 0 then e else 0 := by
  by_cases hj : j = 0
  · subst j
    simp only [Int.cast_zero, zero_mul, zero_add, zero_sub, line_even, ↓reduceIte]
    unfold line profile
    rw [abs_zero, mul_zero, neg_zero, exp_zero, abs_of_pos he, eta_mul he, ← step_cosh,
      cosh_eq]
    have h : 2 * sinh (step e w) = e * amplitude e w := step_sinh e w
    rw [sinh_eq] at h
    have hp := amplitude_pos e hw
    field_simp
    linarith
  rw [ite_eq_right hj]
  rcases lt_or_gt_of_ne hj with h | h
  · have hm : (1:ℝ) ≤ -(j : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ -j by omega)
    have ht : e ≤ -(j * e) := by linarith [mul_le_mul_of_nonneg_right hm he.le]
    have hs := recurrence he w ht
    rw [show -(j * e) + e = -(j * e - e) by ring,
      show -(j * e) - e = -(j * e + e) by ring, line_even, line_even, line_even] at hs
    linarith
  · have hm : (1:ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ j by omega)
    exact recurrence he w (le_mul_of_one_le_left he.le hm)

/-- Both half-lines of images, including both endpoints of the representative interval. -/
theorem hasSum_images {v P t : ℝ} (A : ℝ) (hv : 0 < v) (hP : 0 < P)
    (ht : t ∈ Set.Icc 0 P) :
    HasSum (fun j : ℤ => profile v A (t + j * P)) (loop v A P t) := by
  have hgeo := hasSum_geometric_of_lt_one (exp_pos (-(P*v))).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hP hv)))
  have h₁ : HasSum (fun j : ℕ => profile v A (t + ((j : ℤ) : ℝ) * P))
      (exp (-(v * t)) / A * (1 - exp (-(P * v)))⁻¹) := by
    refine (hgeo.mul_left _).congr_fun fun j => ?_
    rw [profile, Int.cast_natCast, abs_of_nonneg (add_nonneg ht.1 (by positivity)),
      ← exp_natCast_mul, div_mul_eq_mul_div, ← exp_add]
    congr 2
    ring
  have h₂ : HasSum (fun j : ℕ => profile v A (t + ((-((j : ℤ) + 1) : ℤ) : ℝ) * P))
      (exp (-(v * (P - t))) / A * (1 - exp (-(P * v)))⁻¹) := by
    refine (hgeo.mul_left _).congr_fun fun j => ?_
    have hj : t + -((j : ℝ) + 1) * P ≤ 0 := by
      linarith [ht.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hP.le]
    rw [profile, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      abs_of_nonpos hj, ← exp_natCast_mul, div_mul_eq_mul_div, ← exp_add]
    congr 2
    ring
  unfold loop
  rw [add_div, add_div, div_eq_mul_inv (_ / A), div_eq_mul_inv (_ / A)]
  exact HasSum.of_nat_of_neg_add_one h₁ h₂

theorem image_eq {v P : ℝ} (A : ℝ) (hv : 0 < v) (hP : 0 < P) :
    image v A P = 2 / A * (exp (-(P*v)) / (1 - exp (-(P*v)))) := by
  have h : 0 < 1 - exp (-(P*v)) := sub_pos.mpr
    (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hP hv)))
  unfold image loop profile
  rw [abs_zero, mul_zero, sub_zero, neg_zero, exp_zero, mul_comm v P]
  by_cases hA : A = 0
  · simp [hA]
  field_simp
  ring

theorem tendsto_amplitude {e w : ℕ → ℝ} {u : ℝ} (he : Tendsto e atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 u)) :
    Tendsto (fun i => amplitude (e i) (w i)) atTop (𝓝 (2 * u)) := by
  simpa [amplitude] using! (hw.const_mul 2).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add (((he.mul hw).div_const 2).pow 2)).sqrt

theorem tendsto_profile {v A t : ℕ → ℝ} {u a s : ℝ} (hv : Tendsto v atTop (𝓝 u))
    (hA : Tendsto A atTop (𝓝 a)) (ha : a ≠ 0) (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun i => profile (v i) (A i) (t i)) atTop (𝓝 (profile u a s)) :=
  (hv.mul ht.abs).neg.rexp.div hA ha

theorem tendsto_loop {v A t : ℕ → ℝ} {u a s P : ℝ} (hv : Tendsto v atTop (𝓝 u))
    (hA : Tendsto A atTop (𝓝 a)) (ha : a ≠ 0) (ht : Tendsto t atTop (𝓝 s))
    (hu : 0 < u) (hP : 0 < P) :
    Tendsto (fun i => loop (v i) (A i) P (t i)) atTop (𝓝 (loop u a P s)) := by
  have h : 0 < 1 - exp (-(P*u)) := sub_pos.mpr
    (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hP hu)))
  exact (((hv.mul ht).neg.rexp.add
    (hv.mul (tendsto_const_nhds.sub ht)).neg.rexp).div hA ha).div
      (tendsto_const_nhds.sub (hv.const_mul P).neg.rexp) h.ne'

variable {b R : ℝ}

theorem Band.tendsto_amplitude (f : Band) {g : ℕ → Grid b R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (k : ℤ) :
    Tendsto (fun i => amplitude (g i).e (f.freq (wave (g i).m k))) atTop
      (𝓝 (2 * f.freq |(k : ℝ)|)) :=
  Ordered.Longitude.tendsto_amplitude (Grid.tendsto_e hm)
    (f.cont.continuousAt.tendsto.comp (tendsto_wave hm k))

theorem Band.tendsto_line (f : Band) {g : ℕ → Grid b R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (k : ℤ)
    {t : ℕ → ℝ} {s : ℝ} (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun i => line (g i).e (f.freq (wave (g i).m k)) (t i)) atTop
      (𝓝 (profile (f.freq |(k : ℝ)|) (2 * f.freq |(k : ℝ)|) s)) :=
  tendsto_profile (f.tendsto_rate hm k) (f.tendsto_amplitude hm k)
    (mul_pos two_pos (f.freq_pos (abs_nonneg _))).ne' ht

theorem Band.tendsto_loop (f : Band) {g : ℕ → Grid b R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (k : ℤ)
    {t : ℕ → ℝ} {s P : ℝ} (ht : Tendsto t atTop (𝓝 s)) (hP : 0 < P) :
    Tendsto (fun i => loop (f.rate (g i) k)
      (amplitude (g i).e (f.freq (wave (g i).m k))) P (t i)) atTop
      (𝓝 (loop (f.freq |(k : ℝ)|) (2 * f.freq |(k : ℝ)|) P s)) :=
  Ordered.Longitude.tendsto_loop (f.tendsto_rate hm k) (f.tendsto_amplitude hm k)
    (mul_pos two_pos (f.freq_pos (abs_nonneg _))).ne' ht (f.freq_pos (abs_nonneg _)) hP

theorem Band.line_bound (f : Band) (g : Grid b R) {k : ℤ} (hk : k ∈ basic g.m) (t : ℝ) :
    |line g.e (f.freq (wave g.m k)) t| ≤
      exp (-(f.slope R * |t|)) / (2 * f.slope R * (1 + |(k : ℝ)|)) := by
  have hq := wave_nonneg g.hm hk
  have hw := f.freq_pos hq
  have hs := f.slope_pos g.R_pos
  have h₁ := f.rate_lower g hk
  have h₂ : f.slope R ≤ f.rate g k := by
    linarith [mul_nonneg hs.le (abs_nonneg (k : ℝ))]
  have h₃ := eta_le g.he hw.le
  have h₄ := amplitude_le g.e hw.le
  change f.rate g k ≤ _ at h₃
  have hA := amplitude_pos g.e hw
  unfold line profile
  rw [abs_of_pos (by positivity)]
  apply div_le_div₀ (by positivity) _ (by positivity) (by linarith)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)))

def Band.gridImage (f : Band) (g : Grid b R) (P : ℝ) (k : ℤ) :=
  image (f.rate g k) (amplitude g.e (f.freq (wave g.m k))) P

def Band.contImage (f : Band) (P : ℝ) (k : ℤ) :=
  image (f.freq |(k : ℝ)|) (2 * f.freq |(k : ℝ)|) P

theorem Band.tendsto_image (f : Band) {g : ℕ → Grid b R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (k : ℤ) {P : ℝ} (hP : 0 < P) :
    Tendsto (fun i => f.gridImage (g i) P k) atTop (𝓝 (f.contImage P k)) :=
  (f.tendsto_loop hm k tendsto_const_nhds hP).sub (f.tendsto_line hm k tendsto_const_nhds)

theorem Band.image_bound (f : Band) (g : Grid b R) {P : ℝ} (hP : 0 < P)
    {k : ℤ} (hk : k ∈ basic g.m) :
    ‖f.gridImage g P k‖ ≤ (1 / f.a) * geom (P * f.slope R) k := by
  have ha := f.ha
  have hq := wave_nonneg g.hm hk
  have hw := f.freq_pos hq
  have hA := amplitude_pos g.e hw
  have hab : 2 * f.a ≤ amplitude g.e (f.freq (wave g.m k)) := by
    linarith [amplitude_le g.e hw.le, f.lower _ hq, mul_nonneg ha.le hq]
  have hr : 0 < f.rate g k := eta_pos g.he hw
  have he : 0 < 1 - exp (-(P * f.rate g k)) := sub_pos.mpr
    (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hP hr)))
  rw [gridImage, image_eq _ hr hP, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine mul_le_mul ?_ (occupation_bound (mul_pos hP (f.slope_pos g.R_pos)) ?_)
    (by positivity) (by positivity)
  · rw [div_le_div_iff₀ hA ha]
    linarith
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (f.rate_lower g hk) hP.le

theorem Band.tendsto_image_sum (f : Band) {g : ℕ → Grid b R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) {P : ℝ} (hP : 0 < P) :
    Tendsto (fun i => ∑ k ∈ basic (g i).m, f.gridImage (g i) P k) atTop
      (𝓝 (∑' k : ℤ, f.contImage P k)) :=
  tendsto_basic_sum hm
    ((summable_geom (mul_pos hP (f.slope_pos (g 0).R_pos))).mul_left (1 / f.a))
    (fun i _ hk => f.image_bound (g i) hP hk) (fun k => f.tendsto_image hm k hP)

/-- The variance of a loop increment from the time symbol. The factor
`1 - exp(-v(P-t))` cancels against the geometric denominator in the bound. -/
theorem loop_increment {v A P t : ℝ} (hv : 0 < v) (hA : 2 * v ≤ A)
    (hP : 0 < P) (ht : t ∈ Set.Icc 0 P) :
    2 * (loop v A P 0 - loop v A P t) ∈ Set.Icc 0 t := by
  have hp : 0 < A := by linarith
  have hl : 0 < 1 - exp (-(v * P)) := sub_pos.mpr
    (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hv hP)))
  have h₁ : 0 ≤ 1 - exp (-(v * t)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv.le ht.1)))
  have h₂ : 0 ≤ 1 - exp (-(v * (P - t))) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv.le (sub_nonneg.mpr ht.2))))
  have h₃ : 1 - exp (-(v * (P - t))) ≤ 1 - exp (-(v * P)) := by
    gcongr
    exact sub_le_self _ ht.1
  have he : exp (-(v * t)) * exp (-(v * (P - t))) = exp (-(v * P)) := by
    rw [← exp_add]
    congr 1
    ring
  have h : 2 * (loop v A P 0 - loop v A P t) =
      2 * (1 - exp (-(v * t))) * (1 - exp (-(v * (P - t)))) / (A * (1 - exp (-(v * P)))) := by
    unfold loop
    rw [mul_zero, neg_zero, exp_zero, sub_zero, mul_comm P v]
    field_simp
    linarith
  rw [h]
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity), ← mul_assoc t]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (-(v * t)),
      mul_le_mul_of_nonneg_left hA ht.1]) h₃ h₂ (mul_nonneg ht.1 hp.le)

theorem discrete_loop_increment {e w P t : ℝ} (he : 0 < e) (hw : 0 < w)
    (hP : 0 < P) (ht : t ∈ Set.Icc 0 P) :
    2 * (loop (eta e w) (amplitude e w) P 0 - loop (eta e w) (amplitude e w) P t)
      ∈ Set.Icc 0 t :=
  loop_increment (eta_pos he hw) ((mul_le_mul_of_nonneg_left (eta_le he hw.le) two_pos.le).trans
    (amplitude_le e hw.le)) hP ht

end Ordered.Longitude
