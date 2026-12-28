-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeFourier
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.RingTheory.PiTensorProduct

/-!
# A real orthogonal basis on the longitude mesh
The Hartley functions
cos + sin give one real mode for every residue, including 0 and the
single Nyquist mode. Even multipliers recover the Fourier synthesis.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Longitude Real Finset
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m]

theorem signed_mem (k : ZMod m) : k.valMinAbs ∈ basic m := by
  rw [mem_basic]
  have hk := k.valMinAbs_mem_Ioc
  constructor <;> linarith [hk.1,hk.2]

theorem basic_sum {A : Type*} [AddCommMonoid A] (f : ℤ → A) :
    ∑ k : ZMod m, f k.valMinAbs = ∑ k ∈ basic m, f k := by
  refine sum_bij (fun k _ => k.valMinAbs) (fun k _ => signed_mem k)
    (fun _ _ _ _ h => ZMod.injective_valMinAbs h) ?_ (fun _ _ => rfl)
  intro k hk
  rw [mem_basic] at hk
  refine ⟨(k : ZMod m), mem_univ _, (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩⟩
  constructor <;> linarith [hk.1,hk.2]

def q (k : ZMod m) := wave m k.valMinAbs

theorem q_nonneg (k : ZMod m) : 0 ≤ q k :=
  (show 0 ≤ 2 / π * |(k.valMinAbs : ℝ)| by positivity).trans
    (wave_bounds (NeZero.pos _) (signed_mem k)).1

omit [NeZero m] in
theorem q_neg (k : ZMod m) : q (-k) = q k := by
  have h : |((-k).valMinAbs : ℝ)| = |(k.valMinAbs : ℝ)| := by
    exact_mod_cast (ZMod.abs_valMinAbs_eq_abs_valMinAbs (a := -k) (b := k)).mpr (Or.inr rfl)
  unfold q wave
  rw [h]

def phase (k j : ZMod m) := ZMod.stdAddChar (k*j)
def cas (k j : ZMod m) : ℝ := (phase k j).re + (phase k j).im

theorem phase_symm (k j : ZMod m) : phase k j = phase j k := by
  simp only [phase,mul_comm k j]

theorem cas_symm (k j : ZMod m) : cas k j = cas j k := by rw [cas,cas,phase_symm k j]

theorem phase_add (k i j : ZMod m) : phase k (i+j) = phase k i * phase k j := by
  rw [phase,mul_add,AddChar.map_add_eq_mul]; rfl

theorem phase_neg (k j : ZMod m) : phase k (-j) = conj (phase k j) := by
  rw [phase,mul_neg,AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (ZMod.toCircle (k*j))

theorem phase_neg_left (k j : ZMod m) : phase (-k) j = conj (phase k j) := by
  rw [phase_symm,phase_neg,phase_symm j k]

theorem phase_zero (k : ZMod m) : phase k 0 = 1 := by
  simp [phase,AddChar.map_zero_eq_one]

theorem phase_sum (a : ZMod m) :
    ∑ k : ZMod m, phase k a = if a = 0 then (m : ℂ) else 0 := by
  simp_rw [phase_symm _ a]
  split
  next ha => simp [phase,ha,AddChar.map_zero_eq_one,ZMod.card]
  next ha => exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m ha)

theorem cas_mul (k i j : ZMod m) : cas k i * cas k j =
    (phase k (i-j)).re + (phase k (i+j)).im := by
  rw [sub_eq_add_neg, phase_add, phase_neg, phase_add]
  simp only [cas,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

/-- Cancellation of the sine contribution includes self-paired residues. -/
theorem cas_filter (a : ZMod m → ℝ) (ha : ∀ k, a (-k) = a k) (i j : ZMod m) :
    ∑ k, a k * (cas k i * cas k j) =
      ∑ k, a k * (phase k (i-j)).re := by
  have hz : ∑ k, a k * (phase k (i+j)).im = 0 := by
    have he := Equiv.sum_comp (Equiv.neg (ZMod m))
      (fun k => a k * (phase k (i+j)).im)
    simp only [Equiv.neg_apply, ha, phase_neg_left, Complex.conj_im,
      mul_neg, Finset.sum_neg_distrib] at he
    linarith
  simp only [cas_mul, mul_add, sum_add_distrib, hz, add_zero]

theorem cas_sum (i j : ZMod m) :
    ∑ k, cas k i * cas k j = if i = j then (m : ℝ) else 0 := by
  have he := cas_filter (fun _ => 1) (fun _ => rfl) i j
  simp only [one_mul, ← Complex.re_sum, phase_sum, sub_eq_zero] at he
  rw [he]
  split <;> simp

theorem cas_orthogonal (k l : ZMod m) :
    ∑ j, cas k j * cas l j = if k = l then (m : ℝ) else 0 := by
  simpa only [cas_symm _ k, cas_symm _ l] using cas_sum k l

def root (m : ℕ) := Complex.exp (2 * π * Complex.I / m)

theorem phase_zpow (k : ℤ) (j : ZMod m) :
    phase (k : ZMod m) j = (root m ^ j.val) ^ k := by
  rw [phase, ← show ((k * (j.val : ℤ) : ℤ) : ZMod m) = k*j by simp,
    ZMod.stdAddChar_coe, root, ← Complex.exp_natCast_mul, ← Complex.exp_intCast_mul]
  push_cast
  congr 1
  ring

theorem phase_one (k : ZMod m) :
    (phase k 1).re = cos (k.valMinAbs * (2*π/m)) := by
  rw [phase, mul_one, ← ZMod.coe_valMinAbs k, ZMod.stdAddChar_coe,
    ← Complex.exp_ofReal_mul_I_re]
  push_cast
  congr 2
  ring

/-- Eigenvalue of the centered second difference, including the sign. -/
theorem cas_difference (k j : ZMod m) :
    (2 * cas k j - cas k (j+1) - cas k (j-1)) / (2*π/m)^2 = q k ^ 2 * cas k j := by
  have hc : (phase k 1).re =
      1 - 2*sin (k.valMinAbs * (2*π/m) / 2)^2 := by
    rw [phase_one, ← cos_two_mul_eq_one_sub]
    congr 1; ring
  rw [q, wave_sq (NeZero.pos _)]
  simp only [cas, sub_eq_add_neg, phase_add, phase_neg,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hc]
  ring

/-- An even multiplier on the pencil is real in longitude space, and
coincides with the full (unpaired) sum on the basic set. -/
theorem synth_real (a : ℝ → ℝ) (i j : ZMod m) :
    Cube.synth (basic m) (fun k => a (wave m k)) (root m ^ (i-j).val) =
      ((∑ k : ZMod m, a (q k) * (cas k i * cas k j) : ℝ) : ℂ) := by
  have he : Cube.synth (basic m) (fun k => a (wave m k)) (root m ^ (i-j).val) =
      ∑ k : ZMod m, (a (q k) : ℂ) * phase k (i-j) := by
    rw [Cube.synth, ← basic_sum]
    apply sum_congr rfl
    intro k _
    rw [← phase_zpow, ZMod.coe_valMinAbs]
    rfl
  rw [he, cas_filter (fun k => a (q k)) (by intro k; rw [q_neg])]
  apply Complex.ext
  · simp [Complex.re_sum]
  · have hu := Equiv.sum_comp (Equiv.neg (ZMod m))
      (fun k => a (q k) * (phase k (i-j)).im)
    simp only [Equiv.neg_apply, q_neg, phase_neg_left, Complex.conj_im,
      mul_neg, sum_neg_distrib] at hu
    simp [Complex.im_sum]
    linarith

end Ordered.RingModes
