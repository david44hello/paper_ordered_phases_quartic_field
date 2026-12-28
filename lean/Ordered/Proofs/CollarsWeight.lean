-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleVacuum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar

/-!
# Section 20 weighted kernel estimates and localization

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Scale

namespace Weighted

variable {ι : Type*} [Fintype ι]

/-- v is the volume element and w is the localization weight.
All expressions are unnormalized. The same M divides both sides. -/
def act (v : ι → ℝ) (K : ι → ι → ℝ) (f : ι → ℝ) (i : ι) :=
  ∑ j, v j * K i j * f j

def inner (v w f g : ι → ℝ) := ∑ i, v i * w i * (f i * g i)

def energy (v w f : ι → ℝ) := ∑ i, v i * w i * (f i)^2

def mass (v : ι → ℝ) (K : ι → ι → ℝ) (i : ι) := ∑ j, v j * K i j

def conjugate (K : ι → ι → ℝ) (w : ι → ℝ) (i j : ι) := K i j * w j / w i

variable {v w : ι → ℝ} {K : ι → ι → ℝ} {R S : ℝ}

theorem pairing (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (f g : ι → ℝ) :
    inner v w f g ^ 2 ≤ energy v w f * energy v w g := by
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => mul_nonneg (mul_nonneg (hv i) (hw i)) (sq_nonneg _))
    (fun i _ => mul_nonneg (mul_nonneg (hv i) (hw i)) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))

theorem jensen (hv : ∀ i, 0 ≤ v i) (hk : ∀ i j, 0 ≤ K i j) (f : ι → ℝ) (i : ι) :
    act v K f i ^ 2 ≤ mass v K i * act v K (fun j => f j ^ 2) i := by
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun j _ => mul_nonneg (hv j) (hk i j))
    (fun j _ => mul_nonneg (mul_nonneg (hv j) (hk i j)) (sq_nonneg _))
    (fun j _ => le_of_eq (by ring))

/-- The weighted column sums are kept separate from the ordinary rows. -/
theorem schur (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hk : ∀ i j, 0 ≤ K i j)
    (hr : 0 ≤ R) (hrow : ∀ i, mass v K i ≤ R)
    (hcol : ∀ j, (∑ i, v i * w i * K i j) ≤ S * w j) (f : ι → ℝ) :
    energy v w (act v K f) ≤ R * S * energy v w f := by
  calc
    _ ≤ ∑ i, v i * w i * (R * act v K (fun j => f j^2) i) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((jensen hv hk f i).trans (mul_le_mul_of_nonneg_right (hrow i) ?_))
        (mul_nonneg (hv i) (hw i))
      exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hv j) (hk i j)) (sq_nonneg _)
    _ = ∑ j, R * v j * (f j)^2 * (∑ i, v i * w i * K i j) := by
      simp only [act, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      rw [energy, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (hcol j)
        (mul_nonneg (mul_nonneg hr (hv j)) (sq_nonneg _))).trans_eq ?_
      ring

theorem conjugate_act (v w : ι → ℝ) (K : ι → ι → ℝ) (f : ι → ℝ) (i : ι) :
    act v (conjugate K w) f i = act v K (fun j => w j * f j) i / w i := by
  unfold act conjugate
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Conjugating exchanges the two row estimates. -/
theorem both (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 < w i) (hk : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K j i = K i j) (hr : 0 ≤ R) (hs' : 0 ≤ S)
    (hrow : ∀ i, mass v K i ≤ R) (hwt : ∀ i, mass v (conjugate K w) i ≤ S)
    (f : ι → ℝ) :
    energy v w (act v K f) ≤ R * S * energy v w f ∧
      energy v w (fun i => act v K (fun j => w j * f j) i / w i) ≤ R * S * energy v w f := by
  constructor
  · refine schur hv (fun i => (hw i).le) hk hr hrow (fun j => ?_) f
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hwt j) (hw j).le)
    rw [mass,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjugate, hs i j]
    have := hw j
    field_simp
  · simp_rw [← conjugate_act, mul_comm R S]
    refine schur (K := conjugate K w) hv (fun i => (hw i).le)
      (fun i j => div_nonneg (mul_nonneg (hk i j) (hw j).le) (hw i).le) hs' hwt (fun j => ?_) f
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hrow j) (hw j).le)
    rw [mass,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjugate,hs i j]
    have := hw i
    field_simp

/-- Integrated squared increment for one realization of the field. -/
def increment (v w : ι → ℝ) (T : ι → ι → ℝ) (g : ι → ℝ) :=
  pair v fun i j => w i * T i j * (g i - g j)^2

theorem increment_eq (v w : ι → ℝ) (T : ι → ι → ℝ) (g : ι → ℝ)
    (hs : ∀ i j, T j i = T i j) (hm : ∀ i, mass v T i = 1) :
    increment v w T g =
      2 * inner v w g (fun i => g i - act v T g i) +
        energy v (fun i => act v T w i - w i) g := by
  let F := fun i j => w i * T i j * (g i - g j)^2
  let A := fun i j => w i * T i j * (g i^2 - 2*g i*g j)
  let B := fun i j => w j * T i j * g i^2
  have he : pair v F = pair v A + pair v B := by
    rw [← pair_swap v B, ← Scale.pair_add]
    apply pair_congr
    intro i j
    unfold F A B
    rw [hs i j]
    ring
  change pair v F = _
  rw [he, pair, pair, inner,energy,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [A,B,act]
  calc
    _ = v i*w i*(g i^2 * mass v T i - 2*g i * ∑ j, v j*T i j*g j) +
        v i*(∑ j, v j*T i j*w j)*g i^2 := by
      simp only [mass,mul_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hm]; ring

end Weighted
namespace Weighted

variable {ι : Type*} [Fintype ι] {v w : ι → ℝ}

theorem energy_nonneg (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (g : ι → ℝ) :
    0 ≤ energy v w g :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hv i) (hw i)) (sq_nonneg _)

/-- Squared form of the increment estimate. For g = H_s f, input M
includes the factor s⁻⁴, and θ includes min(1,u s). This works with
the reciprocal localization weight and the same normalization M. -/
theorem increment_bound (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    {T : ι → ι → ℝ} (hs : ∀ i j, T j i = T i j) (hm : ∀ i, mass v T i = 1)
    {M θ : ℝ} (hθ : 0 ≤ θ) (g : ι → ℝ)
    (hg : energy v w g ≤ M) (hd : energy v w (fun i => g i - act v T g i) ≤ θ^2*M)
    (hT : ∀ i, act v T w i - w i ≤ θ*w i) :
    increment v w T g ≤ 3 * θ * M := by
  have hM := (energy_nonneg hv hw g).trans hg
  have hp : inner v w g (fun i => g i - act v T g i) ≤ θ*M := by
    have hh := (pairing hv hw g (fun i => g i - act v T g i)).trans
      (mul_le_mul hg hd (energy_nonneg hv hw _) hM)
    exact le_of_sq_le_sq (hh.trans_eq (by ring)) (mul_nonneg hθ hM)
  have he : energy v (fun i => act v T w i - w i) g ≤ θ*M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hθ)
    rw [energy,energy,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (hT i) (mul_nonneg (hv i) (sq_nonneg (g i)))]
  rw [increment_eq v w T g hs hm]
  linarith

/-- The integrated translation inequality on sampled times. A forward or
backward single-step rotation may be used for σ. -/
def variation (σ : Equiv.Perm ι) (a : ι → ℝ) := ∑ i, |a (σ i) - a i|

theorem variation_symm (σ : Equiv.Perm ι) (a : ι → ℝ) :
    variation σ.symm a = variation σ a := by
  unfold variation
  rw [← Equiv.sum_comp σ (fun i => |a (σ.symm i) - a i|)]
  exact Finset.sum_congr rfl fun i _ => by rw [Equiv.symm_apply_apply,abs_sub_comm]

theorem translation (σ : Equiv.Perm ι) (a : ι → ℝ) (n : ℕ) :
    (∑ i, |a (σ^[n] i) - a i|) ≤ (n : ℝ) * variation σ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Equiv.sum_comp σ (fun i => |a (σ^[n] i) - a i|)
    calc
      _ ≤ ∑ i, (|a (σ^[n] (σ i)) - a (σ i)| + |a (σ i) - a i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Function.iterate_succ_apply]
        exact abs_sub_le _ _ _
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,h,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add_left ih _

theorem dirichlet (σ : Equiv.Perm ι) (a : ι → ℝ) {L ε : ℝ} (he : 0 < ε)
    (hl : ∀ i, |a (σ i)-a i| ≤ L*ε) :
    (∑ i, (a (σ i)-a i)^2 / ε) ≤ L*variation σ a := by
  unfold variation
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (div_le_iff₀ he).mpr ?_
  rw [← sq_abs, sq, mul_right_comm L]
  exact mul_le_mul_of_nonneg_right (hl i) (abs_nonneg _)

end Weighted

end Ordered.Collars
