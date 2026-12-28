-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeMatrix
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Line counterterm, with periodized longitude on the grid

There is a direct domination argument for the line cube that avoids a
uniform Hausdorff--Young theorem. Keep the full decay rate in the time
exponential. After integrating a product of three modes over time, the
extra reciprocal of the sum of the frequencies makes the majorant
summable even over *all* triples. This covers every grid alias at once.
-/

open MeasureTheory

namespace Cube

abbrev Triple := ℤ × ℤ × ℤ

def total (r : Triple) := r.1 + r.2.1 + r.2.2
def width (k : ℤ) : ℝ := 1 + |(k : ℝ)|
def rate (r : Triple) := width r.1 + width r.2.1 + width r.2.2
def denom (r : Triple) := width r.1 * width r.2.1 * width r.2.2

theorem width_pos (k : ℤ) : 0 < width k := by unfold width; positivity

theorem rate_pos (r : Triple) : 0 < rate r := by unfold rate width; positivity

theorem denom_pos (r : Triple) : 0 < denom r := by unfold denom width; positivity

def oneBound (k : ℤ) := 1 / width k ^ (4 / 3 : ℝ)

theorem oneBound_summable : Summable oneBound := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 4/3 by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [oneBound, width, add_comm] using h

theorem majorant_summable : Summable (fun r : Triple => 1 / (denom r * rate r)) := by
  have h₀ : 0 ≤ oneBound := fun k => by unfold oneBound width; positivity
  have h := oneBound_summable.mul_of_nonneg
    (oneBound_summable.mul_of_nonneg oneBound_summable h₀ h₀) h₀
    (fun _ => mul_nonneg (h₀ _) (h₀ _))
  refine Summable.of_nonneg_of_le (fun r => one_div_nonneg.mpr
    (mul_nonneg (denom_pos r).le (rate_pos r).le)) (fun r => ?_) h
  have hd := denom_pos r
  have hr := rate_pos r
  have h₁ := width_pos r.1
  have h₂ := width_pos r.2.1
  have h₃ := width_pos r.2.2
  have hD : denom r ≤ rate r ^ 3 := by
    rw [pow_succ, sq, denom]
    gcongr <;> unfold rate <;> linarith
  have ht : (denom r) ^ (1/3 : ℝ) ≤ rate r := by
    apply le_trans (Real.rpow_le_rpow hd.le hD (by norm_num : (0:ℝ) ≤ 1/3))
    rw [← Real.rpow_natCast_mul hr.le, show (↑(3:ℕ) : ℝ) * (1/3) = 1 by norm_num, rpow_one]
  unfold oneBound
  rw [one_div_mul_one_div, one_div_mul_one_div, ← mul_assoc,
    ← Real.mul_rpow h₁.le h₂.le, ← Real.mul_rpow (mul_nonneg h₁.le h₂.le) h₃.le]
  change 1 / (denom r * rate r) ≤ 1 / (denom r) ^ (4 / 3 : ℝ)
  rw [show (4:ℝ)/3 = 1 + 1/3 by norm_num, rpow_add hd, rpow_one]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ht hd.le)

def bound (H s : ℝ) (r : Triple) (t : ℝ) :=
  H ^ 3 / denom r * exp (-(s * rate r) * |t|)

theorem integral_bound (H : ℝ) {s : ℝ} (hs : 0 < s) (r : Triple) :
    (∫ t : ℝ, bound H s r t) = (2 * H ^ 3 / s) * (1 / (denom r * rate r)) := by
  have hr := rate_pos r
  have hd := denom_pos r
  unfold bound
  rw [integral_const_mul, integral_comp_abs (f := fun x => exp (-(s * rate r) * x)),
    integral_exp_mul_Ioi (by exact neg_neg_of_pos (mul_pos hs hr)), mul_zero, exp_zero]
  field_simp

theorem bound_integrable (H : ℝ) {s : ℝ} (hs : 0 < s) (r : Triple) :
    Integrable (bound H s r) := by
  have he : Integrable (bound 1 s r) := by
    by_contra hn
    have h := integral_undef hn
    rw [integral_bound 1 hs] at h
    have := rate_pos r
    have := denom_pos r
    exact (by positivity : 0 < 2 * (1:ℝ) ^ 3 / s * (1 / (denom r * rate r))).ne' h
  unfold bound
  simpa [bound, ← mul_assoc, div_eq_mul_inv] using! he.const_mul (H ^ 3)

def product (K : ℤ → ℝ → ℝ) (r : Triple) (t : ℝ) :=
  K r.1 t * K r.2.1 t * K r.2.2 t

def Envelope (K : ℤ → ℝ → ℝ) (H s : ℝ) :=
  ∀ k t, ‖K k t‖ ≤ H / width k * exp (-(s * width k) * |t|)

theorem Envelope.product_bound {K : ℤ → ℝ → ℝ} {H s : ℝ} (h : Envelope K H s)
    (r : Triple) (t : ℝ) : ‖product K r t‖ ≤ bound H s r t := by
  unfold product
  rw [norm_mul, norm_mul]
  have h₁ := h r.1 t
  have h₂ := h r.2.1 t
  have h₃ := h r.2.2 t
  refine le_trans (mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))
    h₃ (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans h₁) ((norm_nonneg _).trans h₂))) ?_
  rw [mul_mul_mul_comm (H / _) (exp _) (H / _) (exp _), ← exp_add,
    mul_mul_mul_comm (_ * _) (exp _) (H / _) (exp _), ← exp_add, bound, rate, denom]
  apply le_of_eq
  congr 1
  · simp only [div_eq_mul_inv, mul_inv]
    ring
  · congr 1
    ring

/-- A marked triple contributes the time integral of its coefficient product. -/
def mode (mark : Triple → Prop) [DecidablePred mark] (K : ℤ → ℝ → ℝ) (r : Triple) : ℝ :=
  if mark r then ∫ t, product K r t else 0

def cube (mark : Triple → Prop) [DecidablePred mark] (K : ℤ → ℝ → ℝ) :=
  ∑' r, mode mark K r

theorem mode_bound {K : ℤ → ℝ → ℝ} {H s : ℝ} (hs : 0 < s) (h : Envelope K H s)
    (hm : ∀ k, Measurable (K k)) (mark : Triple → Prop) [DecidablePred mark] (r : Triple) :
    ‖mode mark K r‖ ≤ (2 * H ^ 3 / s) * (1 / (denom r * rate r)) := by
  rw [← integral_bound H hs, mode]
  have hi := bound_integrable H hs r
  have hb := h.product_bound r
  split
  · exact (norm_integral_le_integral_norm _).trans
      (integral_mono (hi.mono' (by unfold product; fun_prop)
        (Eventually.of_forall hb) |>.norm) hi hb)
  · rw [norm_zero]
    exact integral_nonneg fun t => (norm_nonneg _).trans (hb t)

/-- Allows both a varying resonance predicate and varying time samples. -/
theorem tendsto_cube {K : ℕ → ℤ → ℝ → ℝ} {L : ℤ → ℝ → ℝ} {H s : ℝ}
    {mark : ℕ → Triple → Prop} [∀ n, DecidablePred (mark n)]
    {keep : Triple → Prop} [DecidablePred keep]
    (hs : 0 < s) (h : ∀ n, Envelope (K n) H s) (hm : ∀ n k, Measurable (K n k))
    (hK : ∀ k t, Tendsto (fun n => K n k t) atTop (𝓝 (L k t)))
    (hmark : ∀ r, ∀ᶠ n in atTop, mark n r ↔ keep r) :
    Tendsto (fun n => cube (mark n) (K n)) atTop (𝓝 (cube keep L)) := by
  unfold cube
  refine tendsto_tsum_of_dominated_convergence
    (majorant_summable.mul_left (2 * H^3 / s)) (fun r => ?_)
    (Eventually.of_forall fun n r => mode_bound hs (h n) (hm n) (mark n) r)
  by_cases hr : keep r
  · rw [mode, ite_eq_left hr]
    have hc : Tendsto (fun n => ∫ t, product (K n) r t) atTop
        (𝓝 (∫ t, product L r t)) := by
      refine tendsto_integral_of_dominated_convergence (bound H s r)
        (fun n => by unfold product; fun_prop) (bound_integrable H hs r)
        (fun n => Eventually.of_forall ((h n).product_bound r))
        (Eventually.of_forall fun t => ?_)
      exact ((hK _ t).mul (hK _ t)).mul (hK _ t)
    exact hc.congr' ((hmark r).mono fun n hn => (ite_eq_left (hn.mpr hr)).symm)
  · rw [mode, ite_eq_right hr]
    exact tendsto_const_nhds.congr' ((hmark r).mono fun n hn =>
      (ite_eq_right (mt hn.mp hr)).symm)

/-! ## Piecewise constant time samples and cyclic aliases -/

def cell (e t : ℝ) := (⌊t / e⌋ : ℝ) * e

theorem cell_bounds {e : ℝ} (he : 0 < e) (t : ℝ) : t - e ≤ cell e t ∧ cell e t ≤ t := by
  have h := (div_lt_iff₀ he).mp (Int.lt_floor_add_one (t/e))
  exact ⟨by unfold cell; linarith, (le_div_iff₀ he).mp (Int.floor_le (t/e))⟩

theorem tendsto_cell {e : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (ht : Tendsto e atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => cell (e i) t) atTop (𝓝 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun i => (cell_bounds (he i) t).1) (fun i => (cell_bounds (he i) t).2)
  simpa using! (tendsto_const_nhds (x := t)).sub ht

theorem cell_integral {e : ℝ} (he : 0 < e) (f : ℝ → ℝ)
    (hi : Integrable (fun t => f (cell e t))) :
    (∫ t, f (cell e t)) = ∑' j : ℤ, e * f (j * e) := by
  let I (j : ℤ) := Set.Ico ((j : ℝ)*e) ((j+1 : ℝ)*e)
  have hm (j : ℤ) : MeasurableSet (I j) := measurableSet_Ico
  have iff (t : ℝ) (j : ℤ) : t ∈ I j ↔ ⌊t/e⌋ = j := by
    rw [Int.floor_eq_iff, le_div_iff₀ he, div_lt_iff₀ he]
    rfl
  have hu : (⋃ j, I j) = Set.univ := Set.eq_univ_of_forall fun t =>
    Set.mem_iUnion.mpr ⟨_, (iff t _).mpr rfl⟩
  have hd : Pairwise (Function.onFun Disjoint I) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun t h₁ h₂ => hij (((iff t i).mp h₁).symm.trans ((iff t j).mp h₂))
  have hs := integral_iUnion (μ := volume) hm hd
    (show IntegrableOn (fun t => f (cell e t)) (⋃ j, I j) by rw [hu, integrableOn_univ]; exact hi)
  rw [hu, setIntegral_univ] at hs
  rw [hs]
  refine tsum_congr fun j => ?_
  rw [setIntegral_congr_fun (hm j) (g := fun _ => f (j*e)) ?_, setIntegral_const,
    Real.volume_real_Ico_of_le (by linarith : (j:ℝ)*e ≤ (j+1:ℝ)*e), smul_eq_mul]
  · ring
  · intro t ht
    simp [cell, (iff t j).mp ht]

def modes (m : ℕ) : Finset Triple :=
  ((basic m) ×ˢ (basic m) ×ˢ (basic m)).filter (fun r => (m : ℤ) ∣ total r)

theorem eventually_modes {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (r : Triple) :
    ∀ᶠ n in atTop, r ∈ modes (m n) ↔ total r = 0 := by
  filter_upwards [eventually_basic hm r.1, eventually_basic hm r.2.1,
    eventually_basic hm r.2.2, hm.eventually (eventually_gt_atTop (total r).natAbs)]
    with n h₁ h₂ h₃ hlarge
  simp only [modes, mem_filter, mem_product, h₁, h₂, h₃, true_and]
  exact ⟨fun hd => by
    by_contra hne
    have h := Int.natAbs_le_of_dvd_ne_zero hd hne
    simp only [Int.natAbs_natCast] at h
    exact not_le.mpr hlarge h, fun h => h ▸ dvd_zero _⟩

variable {b R : ℝ}

def samples (g : Grid b R) (K : ℤ → ℝ → ℝ) (k : ℤ) (t : ℝ) :=
  if k ∈ basic g.m then K k (cell g.e t) else 0

theorem samples_measurable (g : Grid b R) (K : ℤ → ℝ → ℝ) (k : ℤ) :
    Measurable (samples g K k) := by
  unfold samples
  by_cases hk : k ∈ basic g.m
  · have hf : Measurable (fun j : ℤ => K k (j*g.e)) := measurable_of_countable _
    simp only [hk, ↓reduceIte, cell]
    exact hf.comp (Int.measurable_floor.comp (measurable_id.div_const _))
  · simp only [hk, ↓reduceIte]
    exact measurable_const

/-- Unnormalized longitudinal integral divided by the angular period.
Time uses the full line lattice with weight `e`. -/
def gridCube (g : Grid b R) (K : ℤ → ℝ → ℝ) :=
  ∑ r ∈ modes g.m, ∑' j : ℤ, g.e * product K r (j * g.e)

theorem gridCube_eq (g : Grid b R) (K : ℤ → ℝ → ℝ) {H s : ℝ} (hs : 0 < s)
    (h : Envelope (samples g K) H s) :
    gridCube g K = cube (fun r => r ∈ modes g.m) (samples g K) := by
  unfold gridCube cube
  rw [tsum_eq_sum (f := mode (fun r => r ∈ modes g.m) (samples g K)) (s := modes g.m)
    (fun r hr => ite_eq_right hr)]
  refine sum_congr rfl fun r hr => ?_
  rw [mode, ite_eq_left hr]
  simp only [modes, mem_filter, mem_product] at hr
  have he : product (samples g K) r = fun t => product K r (cell g.e t) := by
    ext t
    simp [product, samples, hr.1.1, hr.1.2.1, hr.1.2.2]
  rw [he]
  refine (cell_integral g.he (product K r) ?_).symm
  rw [← he]
  have hm := samples_measurable g K
  exact (bound_integrable H hs r).mono' (by unfold product; fun_prop)
    (Eventually.of_forall (h.product_bound r))

theorem cell_envelope (g : Grid b R) {K : ℤ → ℝ → ℝ} {H s : ℝ}
    (hs : 0 < s) (hH : 0 ≤ H)
    (h : ∀ k ∈ basic g.m, ∀ t, ‖K k t‖ ≤ H / width k * exp (-(s * width k) * |t|)) :
    Envelope (samples g K) (H * exp (s * (4 * π * R))) s := by
  intro k t
  have hw := width_pos k
  rw [samples]
  split
  next hk =>
    have h₁ : g.e * g.m ≤ R * (2 * π) := by
      rw [← le_div_iff₀ (Nat.cast_pos.mpr g.hm), mul_div_assoc]
      exact g.aspect
    have h₂ : |(k:ℝ)| ≤ g.m := by
      rw [mem_basic] at hk
      have h' : |k| ≤ (g.m:ℤ) := by rw [abs_le]; omega
      exact_mod_cast h'
    have h₃ : width k * g.e ≤ 4 * π * R := by
      have hm : 1 ≤ (g.m:ℝ) := by exact_mod_cast g.hm
      have hk' : width k ≤ 2 * g.m := by unfold width; linarith
      linarith [mul_le_mul_of_nonneg_right hk' g.he.le]
    have h₄ : |t| ≤ |cell g.e t| + g.e := by
      have hh := abs_add_le (cell g.e t) (t - cell g.e t)
      rw [add_sub_cancel, abs_of_nonneg (sub_nonneg.mpr (cell_bounds g.he t).2)] at hh
      linarith [(cell_bounds g.he t).1]
    apply (h k hk (cell g.e t)).trans
    rw [mul_div_right_comm H, mul_assoc (H / _), ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₄ (mul_pos hs hw).le,
      mul_le_mul_of_nonneg_left h₃ hs.le]
  · rw [norm_zero]; positivity

theorem gridCube_limit {g : ℕ → Grid b R} (hm : Tendsto (fun n => (g n).m) atTop atTop)
    {K : ℕ → ℤ → ℝ → ℝ} {L : ℤ → ℝ → ℝ} {H s : ℝ} (hs : 0 < s) (hH : 0 ≤ H)
    (h : ∀ n k, k ∈ basic (g n).m → ∀ t,
      ‖K n k t‖ ≤ H / width k * exp (-(s * width k) * |t|))
    (hK : ∀ k (t : ℕ → ℝ) (u : ℝ), Tendsto t atTop (𝓝 u) →
      Tendsto (fun n => K n k (t n)) atTop (𝓝 (L k u))) :
    Tendsto (fun n => gridCube (g n) (K n)) atTop
      (𝓝 (cube (fun r => total r = 0) L)) := by
  have he (n : ℕ) := cell_envelope (g n) hs hH (h n)
  have ht (k : ℤ) (t : ℝ) : Tendsto (fun n => samples (g n) (K n) k t) atTop (𝓝 (L k t)) := by
    refine (hK k _ t (tendsto_cell (fun n => (g n).he) (Grid.tendsto_e hm) t)).congr' ?_
    exact (eventually_basic hm k).mono fun n hn => (ite_eq_left hn).symm
  have hx := tendsto_cube (mark := fun n r => r ∈ modes (g n).m)
    (keep := fun r => total r = 0) hs he (fun n => samples_measurable _ _) ht
    (eventually_modes hm)
  exact hx.congr' (Eventually.of_forall fun n => (gridCube_eq (g n) (K n) hs (he n)).symm)

theorem band_envelope (f : Band) (g : Grid b R) {k : ℤ} (hk : k ∈ basic g.m) (t : ℝ) :
    ‖line g.e (f.freq (wave g.m k)) t‖ ≤
      1 / (2 * f.slope R) / width k * exp (-(f.slope R * width k) * |t|) := by
  have hw := f.freq_pos (wave_nonneg g.hm hk)
  have ha := amplitude_pos g.e hw
  have hs := f.slope_pos g.R_pos
  have h₁ : f.slope R * width k ≤ eta g.e (f.freq (wave g.m k)) := f.rate_lower g hk
  have h₂ : 2 * f.slope R * width k ≤ amplitude g.e (f.freq (wave g.m k)) := by
    linarith [eta_le g.he hw.le, amplitude_le g.e hw.le]
  have hx := width_pos k
  rw [line, profile, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_div, div_mul_eq_mul_div, one_mul, neg_mul]
  refine div_le_div₀ (exp_pos _).le (exp_le_exp.mpr ?_) (by positivity) h₂
  exact neg_le_neg (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))

end Cube

namespace Meridian

open Ordered.Longitude.Cube Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Meridian E) {b R : ℝ}

/-- Common decay constant in the scalar bounds. -/
def decay (R : ℝ) :=
  √(min 1 M.d / 2) * (2 / π) /
    (1 + √(1 + ‖M.B.toContinuousLinearMap‖ + ‖M.D.toContinuousLinearMap‖) * R * (2 * π))

theorem decay_pos (hR : 0 < R) : 0 < M.decay R := by
  have := M.hd
  unfold decay
  positivity

theorem sharp_line_bound (g : Grid b R) {k : ℤ} (hk : k ∈ basic g.m) (t : ℝ) (x y : E) :
    ‖M.gridLine g k t x y‖ ≤
      ((finrank ℝ E : ℝ) * ‖x‖ * ‖y‖ / (2 * M.decay R)) / width k *
        exp (-(M.decay R * width k) * |t|) := by
  let A := 1 / (2 * M.decay R) / width k * exp (-(M.decay R * width k) * |t|)
  refine (M.entry_bound _ _ x y (B := fun _ => A) (fun i =>
    band_envelope (M.band i) g hk t)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold A
  exact le_of_eq (by ring)

theorem tendsto_cube {g : ℕ → Grid b R} (hm : Tendsto (fun n => (g n).m) atTop atTop)
    (x y : E) :
    Tendsto (fun n => gridCube (g n) (fun k t => M.gridLine (g n) k t x y)) atTop
      (𝓝 (cube (fun r => total r = 0) (fun k t => M.contLine k t x y))) := by
  have hs := M.decay_pos (g 0).R_pos
  exact gridCube_limit hm hs (H := (finrank ℝ E : ℝ) * ‖x‖ * ‖y‖ / (2 * M.decay R))
    (by positivity) (fun n _ hk t => M.sharp_line_bound (g n) hk t x y)
    (fun k _ _ ht => M.tendsto_line hm k ht x y)

variable {ι : Type*} [Fintype ι]

/-- `x i` includes the Fourier normalization and the inverse square root
of the spatial weight of ring `i`. The angular quadrature has mass `2π`. -/
def gridJ (g : Grid b R) (x : ι → E) (w L : ι → ℝ) (i : ι) :=
  2 * π * ∑ j, w j * L j * gridCube g (fun k t => M.gridLine g k t (x i) (x j))

def contJ (x : ι → E) (w L : ι → ℝ) (i : ι) :=
  2 * π * ∑ j, w j * L j * cube (fun r => total r = 0)
    (fun k t => M.contLine k t (x i) (x j))

theorem tendsto_J {g : ℕ → Grid b R} (hm : Tendsto (fun n => (g n).m) atTop atTop)
    (x : ι → E) (w L : ι → ℝ) (i : ι) :
    Tendsto (fun n => M.gridJ (g n) x w L i) atTop (𝓝 (M.contJ x w L i)) :=
  (tendsto_finsetSum univ fun j _ =>
    (M.tendsto_cube hm (x i) (x j)).const_mul (w j * L j)).const_mul (2 * π)

end Meridian

end Ordered.Longitude
