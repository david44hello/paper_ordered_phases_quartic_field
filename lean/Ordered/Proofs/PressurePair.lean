-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressureShift
public import Ordered.Proofs.PressureTrace
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section
noncomputable section

namespace Ordered.Pressure

open Filter Topology

/-! ## §23. One transfer, a collar and the completed pair

Singular numbers are approximation numbers, indexed from zero. The
Schatten Hölder estimate on the unnormalized transfer and the identification
of the sewn collar kernel are explicit inputs. The operator estimates
and the change from the variable exponent to the fourth power follow here.
-/

open scoped TensorProduct InnerProductSpace
open UniformSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def singular (K : H →L[ℂ] H) (i : ℕ) := sInf {r : ℝ | ∃ F : H →L[ℂ] H,
    LinearMap.rank F.toLinearMap ≤ i ∧ r = ‖K - F‖}

theorem singular_nonneg (K : H →L[ℂ] H) (i : ℕ) : 0 ≤ singular K i := by
  refine le_csInf ⟨‖K - 0‖, 0, by simp, rfl⟩ ?_
  rintro _ ⟨F, _, rfl⟩
  exact norm_nonneg _

theorem singular_zero (K : H →L[ℂ] H) : singular K 0 = ‖K‖ := by
  unfold singular
  have h : {r : ℝ | ∃ F : H →L[ℂ] H,
      LinearMap.rank F.toLinearMap ≤ ((0 : ℕ) : Cardinal) ∧ r = ‖K - F‖} = {‖K‖} := by
    ext r
    constructor
    · rintro ⟨F, hr, rfl⟩
      rw [Nat.cast_zero, nonpos_iff_eq_zero, LinearMap.rank, Submodule.rank_eq_zero,
        LinearMap.range_eq_bot] at hr
      have hF : F = 0 := ContinuousLinearMap.coe_injective hr
      simp [hF]
    · rintro (rfl : r = ‖K‖)
      exact ⟨0, by simp, by simp⟩
  rw [h, csInf_singleton]

/-- `p` is L divided by the interval length and `c` is its integrated
pressure. This condition is on the raw singular numbers. -/
def SchattenBound (K : H →L[ℂ] H) (p c : ℝ) : Prop :=
  ∃ z : ℝ, HasSum (fun i => singular K i ^ p) z ∧ z ≤ Real.exp (c * p)

variable {K : H →L[ℂ] H} {p c : ℝ}

theorem SchattenBound.normalized (h : SchattenBound K p c) :
    ∃ z : ℝ, HasSum (fun i => (Real.exp (-c) * singular K i) ^ p) z ∧ z ≤ 1 := by
  obtain ⟨z, hs, hz⟩ := h
  refine ⟨Real.exp (-c) ^ p * z, ?_, ?_⟩
  · simp_rw [Real.mul_rpow (Real.exp_pos _).le (singular_nonneg K _)]
    exact hs.mul_left _
  · calc
      _ ≤ Real.exp (-c) ^ p * Real.exp (c * p) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 1 := by rw [← Real.exp_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

theorem SchattenBound.singular_le (h : SchattenBound K p c) (hp : 0 < p) (i : ℕ) :
    Real.exp (-c) * singular K i ≤ 1 := by
  obtain ⟨z, hs, hz⟩ := h.normalized
  apply (Real.rpow_le_rpow_iff (mul_nonneg (Real.exp_pos _).le (singular_nonneg K i))
    zero_le_one hp).mp
  rw [Real.one_rpow]
  exact (le_hasSum hs i fun j _ => Real.rpow_nonneg
    (mul_nonneg (Real.exp_pos _).le (singular_nonneg K j)) _).trans hz

theorem SchattenBound.opNorm (h : SchattenBound K p c) (hp : 0 < p) :
    Real.exp (-c) * ‖K‖ ≤ 1 := by
  simpa only [singular_zero] using h.singular_le hp 0

/-- The raw L² kernel of K* K or K K* has this squared norm. -/
def CollarKernel {E : Type*} [NormedAddCommGroup E] (K : H →L[ℂ] H) (v : E) : Prop :=
  HasSum (fun i => singular K i ^ 4) (‖v‖ ^ 2)

/-- A collar of length at least L/4 gives a normalized endpoint of norm
at most one, regardless of the orientation of the sewn collar. -/
theorem SchattenBound.collar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : SchattenBound K p c) (hp : 0 < p) (hp4 : p ≤ 4)
    {v : E} (hv : CollarKernel K v) : ‖((Real.exp (-c) : ℂ) ^ 2) • v‖ ≤ 1 := by
  obtain ⟨z, hs, hz⟩ := h.normalized
  have hm : HasSum (fun i => (Real.exp (-c) * singular K i) ^ 4)
      ((Real.exp (-c)) ^ 4 * ‖v‖ ^ 2) := by
    simp_rw [mul_pow]
    exact HasSum.mul_left _ hv
  have hb : Real.exp (-c) ^ 4 * ‖v‖ ^ 2 ≤ 1 := by
    refine (hasSum_le (fun i => ?_) hm hs).trans hz
    rw [← Real.rpow_natCast, Nat.cast_ofNat]
    exact
      Real.rpow_le_rpow_of_exponent_ge' (mul_nonneg (Real.exp_pos _).le (singular_nonneg K i))
        (h.singular_le hp i) hp.le hp4
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (sq_le_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow, ← pow_mul, one_pow]
  exact hb

/-- The bound for a constant segment follows already from the semigroup
trace identity at the single reference period. -/
theorem schatten_constant {D : Traces} {R h α : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hα : α ∈ Set.Icc (1 : ℝ) 5)
    (htrace : HasSum (fun i => singular K i ^ (halfTime R / h)) (D.short α)) :
    SchattenBound K (halfTime R / h) (h * (D.logL α / halfTime R)) := by
  refine ⟨D.short α, htrace, ?_⟩
  have hL := halfTime_pos hR
  rw [show h * (D.logL α / halfTime R) * (halfTime R / h) = D.logL α by field_simp,
    Traces.logL, Real.exp_log (D.short_pos α hα)]

/-- Pressure-normalized transfer on the rising arc. -/
def normalized (D : Traces) (R a b : ℝ) (K : H →L[ℂ] H) : H →L[ℂ] H :=
  (D.weight R a b : ℂ) • K

theorem norm_normalized (D : Traces) (R a b : ℝ) (K : H →L[ℂ] H) :
    ‖normalized D R a b K‖ = D.weight R a b * ‖K‖ := by
  rw [normalized, norm_smul, Complex.norm_real, Real.norm_of_nonneg (D.weight_pos _ _ _).le]

theorem normalized_contraction {D : Traces} {R a b : ℝ} (hR : 0 < R) (hab : a < b)
    (h : SchattenBound K (halfTime R / (b - a)) (D.cost R a b)) :
    ‖normalized D R a b K‖ ≤ 1 := by
  rw [norm_normalized]
  exact h.opNorm (div_pos (halfTime_pos hR) (sub_pos.mpr hab))

/-- Hilbert tensor product, i.e. the completion for the inner product
on algebraic tensors. -/
abbrev Pair (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] := Completion (E ⊗[ℂ] F)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def tensor (A : E →L[ℂ] H) (B : F →L[ℂ] H) : Pair E F →L[ℂ] Pair H H :=
  (TensorProduct.mapL A B).completion

theorem tensor_bound (A : E →L[ℂ] H) (B : F →L[ℂ] H) :
    ‖tensor A B‖ ≤ ‖A‖ * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [tensor, ContinuousLinearMap.completion_apply_coe, Completion.norm_coe, Completion.norm_coe]
    exact (TensorProduct.mapL A B).le_of_opNorm_le (TensorProduct.norm_mapL_le A B) _

theorem tensor_comp (A B : H →L[ℂ] H) (C : E →L[ℂ] H) (D : F →L[ℂ] H) :
    tensor A B ∘L tensor C D = tensor (A ∘L C) (B ∘L D) := by
  apply ContinuousLinearMap.ext
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    simp only [tensor, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_comp]

theorem tensor_mul (A B C D : H →L[ℂ] H) :
    tensor A B * tensor C D = tensor (A * C) (B * D) := tensor_comp _ _ _ _

theorem tensor_one : tensor (1 : H →L[ℂ] H) (1 : H →L[ℂ] H) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  | ih x =>
    change (TensorProduct.mapL (.id ℂ H) (.id ℂ H)).completion _ = _
    rw [TensorProduct.mapL_id_id, ContinuousLinearMap.completion_apply_coe]
    rfl

theorem clm_smul_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (s : ℂ) (A : X →L[ℂ] Y) (x : X) :
    (s • A) x = s • A x := rfl

theorem tensor_smul (s : ℂ) (A B : H →L[ℂ] H) :
    tensor (s • A) (s • B) = s ^ 2 • tensor A B := by
  apply ContinuousLinearMap.ext
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  | ih x =>
    simp only [tensor, clm_smul_apply, ContinuousLinearMap.completion_apply_coe,
      TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right, smul_smul, sq,
      Completion.coe_smul]

/-- Rotation acts on the first factor alone. -/
def first (A : H →L[ℂ] H) := tensor A (1 : H →L[ℂ] H)

theorem pair_intertwines {U A : H →L[ℂ] H} (h : Commute U A) :
    Commute (tensor U U) (first A) := by
  change tensor U U * tensor A 1 = tensor A 1 * tensor U U
  rw [tensor_mul, tensor_mul, mul_one, one_mul, h.eq]

theorem pair_contraction {U : H →L[ℂ] H} (h : ‖U‖ ≤ 1) :
    ‖tensor U U‖ ≤ 1 := by
  apply (tensor_bound U U).trans
  simpa using mul_le_mul h h (norm_nonneg U) zero_le_one

/-- Canonical inclusion of the completed first-sector tensor product. -/
def includeSector (M : Submodule ℂ H) : Pair M H →L[ℂ] Pair H H :=
  tensor M.subtypeL (1 : H →L[ℂ] H)

theorem includeSector_isometry (M : Submodule ℂ H) (x : Pair M H) :
    ‖includeSector M x‖ = ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [includeSector, tensor, ContinuousLinearMap.completion_apply_coe,
      Completion.norm_coe, Completion.norm_coe, TensorProduct.mapL_apply]
    exact TensorProduct.norm_map M.subtypeₗᵢ (.id : H →ₗᵢ[ℂ] H) x

/-- The operator norm estimate on the entire completed first sector, not
only on pairs of simple tensors. -/
theorem pair_sector {M : Submodule ℂ H} {U : H →L[ℂ] H} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖U‖ ≤ 1) (hm : ∀ x ∈ M, ‖U x‖ ≤ r * ‖x‖) :
    ‖tensor U U ∘L includeSector M‖ ≤ r := by
  have hu : ‖U ∘L M.subtypeL‖ ≤ r :=
    ContinuousLinearMap.opNorm_le_bound _ hr (fun x => hm x.val x.property)
  rw [includeSector, tensor_comp]
  change ‖tensor (U ∘L M.subtypeL) U‖ ≤ r
  exact (tensor_bound _ _).trans (by simpa using mul_le_mul hu h (norm_nonneg _) hr)

variable [CompleteSpace H]

/-- Removing the pressure also removes the untwisted operator norm from
the relative estimate (tw:decay). -/
theorem normalized_angular {D : Traces} {R a b : ℝ} (hR : 0 < R) (hab : a < b)
    {M : Submodule ℂ H} {n : ℤ} {Kmesh : ℕ → H →L[ℂ] H}
    (hk : Tendsto Kmesh atTop (𝓝 K))
    (hs : ∀ i, ImaginaryShifts M n (b - a) R (Kmesh i))
    (hp : SchattenBound K (halfTime R / (b - a)) (D.cost R a b)) :
    ∀ x ∈ M, ‖normalized D R a b K x‖ ≤ decay n (b - a) R * ‖x‖ := by
  have hw := normalized_contraction hR hab hp
  intro x hx
  rw [normalized, clm_smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (D.weight_pos _ _ _).le]
  rw [norm_normalized] at hw
  calc
    _ ≤ D.weight R a b * (decay n (b - a) R * ‖K‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (angular_limit hk hs x hx) (D.weight_pos _ _ _).le
    _ = (D.weight R a b * ‖K‖) * (decay n (b - a) R * ‖x‖) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hw

/-- Directly from the finite-mesh imaginary shifts and the unnormalized
Schatten data to both estimates of (pr:paired), item 2. -/
theorem paired_angular {D : Traces} {R a b : ℝ} (hR : 0 < R) (hab : a < b)
    {M : Submodule ℂ H} {n : ℤ} {Kmesh : ℕ → H →L[ℂ] H}
    (hk : Tendsto Kmesh atTop (𝓝 K))
    (hs : ∀ i, ImaginaryShifts M n (b - a) R (Kmesh i))
    (hp : SchattenBound K (halfTime R / (b - a)) (D.cost R a b)) :
    let W := normalized D R a b K
    ‖tensor W W‖ ≤ 1 ∧ ‖tensor W W ∘L includeSector M‖ ≤ decay n (b - a) R := by
  have hw := normalized_contraction hR hab hp
  exact ⟨pair_contraction hw, pair_sector (Real.exp_pos _).le hw
    (normalized_angular hR hab hk hs hp)⟩

end Ordered.Pressure
