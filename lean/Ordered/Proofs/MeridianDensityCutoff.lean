-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityReflection
public import Mathlib.Analysis.PSeries
public import Ordered.Proofs.MeridianDensityIdentify

/-! Section 22. Symmetric Fourier cutoffs at coincident times. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

open scoped Real
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The N-th symmetric Fourier cutoff includes both modes ±N. -/
def cutoff (f : ℤ → ℂ) (N : ℕ) :=
  (∑ n ∈ Finset.range (N+1), f n) +
    (∑ n ∈ Finset.range (N+1), f (-(n:ℤ))) - f 0

theorem cutoff_limit {f : ℤ → ℂ} {z : ℂ} (h : HasSum f z) :
    Tendsto (cutoff f) atTop (𝓝 z) := by
  have h' := summable_int_iff_summable_nat_and_neg.mp h.summable
  rw [← h.tsum_eq, Summable.tsum_of_nat_of_neg h'.1 h'.2]
  exact ((h'.1.hasSum.tendsto_sum_nat.add h'.2.hasSum.tendsto_sum_nat).sub_const (f 0)).comp
    (tendsto_add_atTop_nat 1)

theorem cutoff_sum {ι : Type} [Fintype ι] (f : ι → ℤ → ℂ) (n : ℕ) :
    cutoff (fun k => ∑ i, f i k) n = ∑ i, cutoff (f i) n := by
  unfold cutoff
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_comm]
  congr 2
  exact Finset.sum_comm

theorem cutoff_mul (f : ℤ → ℂ) (c : ℂ) (n : ℕ) :
    cutoff (fun k => c * f k) n = c * cutoff f n := by
  simp only [cutoff,← Finset.mul_sum,mul_sub,mul_add]

theorem weighted_bound {f : ℕ → ℝ} {z : ℕ → ℂ} {b : ℝ}
    (hf : Antitone f) (hn : ∀ n, 0 ≤ f n) (hb : ∀ n, ‖∑ i ∈ Finset.range n, z i‖ ≤ b)
    (n : ℕ) : ‖∑ i ∈ Finset.range (n+1), f i • z i‖ ≤ f 0 * b := by
  rw [Finset.sum_range_by_parts, Nat.add_sub_cancel]
  have H : ∀ i : ℕ, ‖(f (i+1) - f i) • (∑ j ∈ Finset.range (i+1), z j)‖ ≤
      (f i - f (i+1)) * b := by
    intro i
    have hi := hf (Nat.le_succ i)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hi),neg_sub]
    exact mul_le_mul_of_nonneg_left (hb _) (sub_nonneg.mpr hi)
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    (show ‖f n • ∑ i ∈ Finset.range (n+1), z i‖ ≤ f n * b from ?_)
    (norm_sum_le_of_le _ (fun i _ => H i))) ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn n)]
    exact mul_le_mul_of_nonneg_left (hb _) (hn _)
  · rw [← Finset.sum_mul, Finset.sum_range_sub', sub_mul]
    exact le_of_eq (by ring)

variable {θ a : ℝ}

def geometricBound (θ : ℝ) := 2 / ‖wave 1 θ - 1‖

theorem phase_ne_one (hθ : θ ∈ Ioo 0 (2*π)) : wave 1 θ ≠ 1 := by
  intro h
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
  have hi := congrArg Complex.im hn
  simp only [Int.cast_one,mul_one,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.intCast_re,Complex.intCast_im,Complex.re_ofNat,
    Complex.im_ofNat,Complex.mul_re,mul_zero,zero_mul,add_zero,sub_zero] at hi
  rcases le_or_gt n 0 with hl|hr
  · have hn' : (n:ℝ) ≤ 0 := by exact_mod_cast hl
    exact hθ.1.not_ge (hi.trans_le (mul_nonpos_of_nonpos_of_nonneg hn' Real.two_pi_pos.le))
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact hθ.2.not_ge ((le_mul_of_one_le_left Real.two_pi_pos.le hn').trans_eq hi.symm)

theorem wave_nat (k : ℕ) (θ : ℝ) : wave (k:ℤ) θ = (wave 1 θ)^k := by
  simp only [wave,← Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

theorem wave_bound (hθ : θ ∈ Ioo 0 (2*π)) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, wave (i:ℤ) θ‖ ≤ geometricBound θ := by
  simp_rw [wave_nat]
  rw [geometricBound,le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (phase_ne_one hθ))),
    ← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_pow,wave_norm,one_pow,norm_one];norm_num)

theorem wave_bound_neg (hθ : θ ∈ Ioo 0 (2*π)) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, wave (-(i:ℤ)) θ‖ ≤ geometricBound θ := by
  have he (i : ℤ) : wave (-i) θ = conj (wave i θ) := by
    rw [wave, wave,← Complex.exp_conj]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,map_intCast,Int.cast_neg]
    congr 1
    ring
  simp_rw [he, ← map_sum,Complex.norm_conj]
  exact wave_bound hθ n

def rational (a : ℝ) (k : ℤ) := ((a:ℂ)^2 + (k:ℂ)^2)⁻¹

theorem rational_real (a : ℝ) (k : ℤ) :
    rational a k = (((a^2 + (k:ℝ)^2)⁻¹ : ℝ) : ℂ) := by
  unfold rational
  push_cast
  rfl

theorem rational_summable (a : ℝ) : Summable (rational a) := by
  have h := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2:ℕ))).add
    (hasSum_ite_eq (0:ℤ) ((a^2)⁻¹)).summable
  apply Summable.of_norm_bounded h
  intro k
  rw [rational_real, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases hk : k = 0
  · simp [hk]
  have hp : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  simpa [hk,one_div] using
    (inv_anti₀ (sq_pos_of_ne_zero hp) (le_add_of_nonneg_left (sq_nonneg a)))

def angularSum (a θ : ℝ) (k : ℤ) := wave k θ * rational a k

theorem cutoff_bound (hθ : θ ∈ Ioo 0 (2*π)) (ha : 0 < a) (n : ℕ) :
    ‖cutoff (angularSum a θ) n‖ ≤ (a^2)⁻¹ * (2 * geometricBound θ + 1) := by
  let r (i : ℕ) := (a^2 + (i:ℝ)^2)⁻¹
  have hm : Antitone r := by
    intro i j hij
    apply inv_anti₀ (by positivity : 0 < a^2 + (i:ℝ)^2)
    gcongr
  have h₀ (i) : 0 ≤ r i := by unfold r; positivity
  have h := weighted_bound hm h₀ (wave_bound hθ) n
  have h' := weighted_bound hm h₀ (wave_bound_neg hθ) n
  have ep (i : ℕ) : angularSum a θ i = r i • wave i θ := by
    rw [angularSum,rational_real,Complex.real_smul,Int.cast_natCast,mul_comm]
  have en (i : ℕ) : angularSum a θ (-i) = r i • wave (-i) θ := by
    rw [angularSum,rational_real,Complex.real_smul,Int.cast_neg,neg_sq,
      Int.cast_natCast,mul_comm]
  have e0 : ‖angularSum a θ 0‖ = (a^2)⁻¹ := by
    rw [angularSum,norm_mul,wave_norm,one_mul,rational_real,Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp
  have e : r 0 = (a^2)⁻¹ := by simp [r]
  simp only [cutoff,ep,en]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h h')) e0.le).trans_eq ?_)
  rw [e]
  ring

def periodic (a : ℝ) : C(Angular.Angle,ℂ) where
  toFun := AddCircle.liftIoc (2*π) 0 (fun r => resolvent a r)
  continuous_toFun := AddCircle.liftIoc_zero_continuous (by
    simp only [resolvent,images,Complex.ofReal_zero,sub_zero,Complex.ofReal_mul,
      Complex.ofReal_ofNat,sub_self]
    rw [add_comm]) (resolvent_cont _).continuousOn

theorem periodic_eq (a : ℝ) {r : ℝ} (hr : r ∈ period) :
    periodic a (r : Angular.Angle) = resolvent a r :=
  AddCircle.liftIoc_coe_apply (p := 2*π) (a := 0) (x := r)
    (f := fun r : ℝ => resolvent a r) (by simpa [period] using hr)

theorem periodic_coeff (ha : 0 < a) (k : ℤ) :
    AddCircle.fourierCoeff (periodic a) k = (2*π)⁻¹ • rational a k := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,one_div,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  congr 1
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc (g := fun r : ℝ =>
    wave (-k) r * resolvent a r) ?_) ?_
  · intro r hr
    change AddCircle.fourier (-k) (r : Angular.Angle) • periodic a (r : Angular.Angle) = _
    rw [wave_on_circle,periodic_eq a hr,smul_eq_mul]
  · rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,images_integral ha,
      Int.cast_neg,neg_sq]
    rfl

theorem angular_converges (hθ : θ ∈ Ioo 0 (2*π)) (ha : 0 < a) :
    Tendsto (cutoff (angularSum a θ)) atTop (𝓝 ((2 * π) • resolvent a θ)) := by
  have hs : Summable (AddCircle.fourierCoeff (periodic a)) := by
    simp_rw [show AddCircle.fourierCoeff (periodic a) =
      fun k => (2*π)⁻¹ • rational a k from funext (periodic_coeff ha)]
    exact (rational_summable a).const_smul _
  have ht := (AddCircle.hasSum_fourier_series_apply_of_summable hs
    (θ : Angular.Angle)).const_smul (2*π)
  rw [periodic_eq a (Ioo_subset_Ioc_self hθ)] at ht
  apply cutoff_limit
  refine ht.congr_fun fun k => ?_
  rw [periodic_coeff ha,wave_on_circle,smul_eq_mul,← smul_mul_assoc,
    smul_inv_smul₀ Real.two_pi_pos.ne',angularSum,mul_comm]

end Ordered.MeridianDensity
end
