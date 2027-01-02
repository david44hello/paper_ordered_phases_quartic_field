-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PressureShift
public import Ordered.Proofs.PressureTrace
public import Ordered.Proofs.PressurePair
public import Ordered.Proofs.PressureCharacter
public import Ordered.Proofs.PressureMesh
public import Ordered.Proofs.PressureReflection
public import Ordered.Proofs.PressureHolder
public import Ordered.Proofs.PressureVolume
public import Ordered.Proofs.PressureThermal

@[expose] public section
noncomputable section

namespace Ordered.Pressure

open Filter Topology

/-! ## §23. Sewing the collars and charging the loop once

The scalar cancellation below holds for arbitrary intervening operators,
including kernels with insertions which need not commute with rotations.
The norm estimates are used only after the cancellation.

### Entry points and open physical inputs

* `pr_paired` uses (fr:all) and (pr:change) at a fixed radius. `Annulus`
  exposes the analytic transfer data and `ShiftData` the imaginary shifts.
* `pr_paired_from_inputs` proves the averaging in (pr:change), the trace
  inequalities for varying intervals, and the shifted norm estimates.
  `LoopInput` lists the underlying identities and convergence requirements.
* `Traces.thermal_of_spectra` optionally reduces (fr:all) to the thermal
  estimate at one step and the four power traces of the same spectrum.
* `Annulus.Paired.path_insertions` uses the positive path representation
  of each inserted kernel. `expectation_eq` gives exact normalization.

What remains external is the construction of the Gaussian line and loop
laws, their interaction and positive kernels, sewing, the constant-segment
spectral and collar identities, and norm convergence of the approximants.
The meridional calculation requires the Fourier identification on the
common strip, convergence of the Wick tests to the endpoint entries, and
density of the propagated positive-half tests. The one-step thermal bound
and the collar/transport/flat-chart comparison along converging parameters
are inputs from the earlier geometric and thermal analysis.
-/

open scoped InnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Ordered product, with the last interval acting on the right endpoint. -/
def chain (A : ℕ → E →L[ℂ] E) : ℕ → E →L[ℂ] E
  | 0 => 1
  | m + 1 => chain A m * A m

theorem chain_bound (A : ℕ → E →L[ℂ] E) (b : ℕ → ℝ) (m : ℕ)
    (h : ∀ i < m, ‖A i‖ ≤ b i) : ‖chain A m‖ ≤ ∏ i ∈ Finset.range m, b i := by
  induction m with
  | zero =>
    rw [chain, Finset.range_zero, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    have hm := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [chain, Finset.prod_range_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul hm (h m (Nat.lt_succ_self m))
      (norm_nonneg _) ((norm_nonneg _).trans hm))

/-- The paired scalar, used alike for both endpoint kernels and all
intervening operators. -/
def scalar (D : Traces) (R a b : ℝ) : ℂ := (D.weight R a b : ℂ) ^ 2

theorem scalar_mul (D : Traces) (R a b c : ℝ) :
    scalar D R a b * scalar D R b c = scalar D R a c := by
  unfold scalar
  rw [← mul_pow, ← Complex.ofReal_mul, D.weight_mul]

theorem scalar_real (D : Traces) (R a b : ℝ) :
    star (scalar D R a b) = scalar D R a b := by simp [scalar]

def scaled (D : Traces) (R : ℝ) (t : ℕ → ℝ) (A : ℕ → E →L[ℂ] E) (i : ℕ) :=
  scalar D R (t i) (t (i + 1)) • A i

theorem chain_scaled (D : Traces) (R : ℝ) (t : ℕ → ℝ) (A : ℕ → E →L[ℂ] E) (m : ℕ) :
    chain (scaled D R t A) m = scalar D R (t 0) (t m) • chain A m := by
  induction m with
  | zero => simp [chain, scalar]
  | succ m ih =>
    rw [chain, chain, ih, scaled, smul_mul_assoc, mul_smul_comm, smul_smul, scalar_mul]

def amplitude (x y : E) (A : ℕ → E →L[ℂ] E) (m : ℕ) : ℂ := ⟪x, chain A m y⟫_ℂ

theorem amplitude_bound {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (A : ℕ → E →L[ℂ] E) (b : ℕ → ℝ) (m : ℕ) (h : ∀ i < m, ‖A i‖ ≤ b i) :
    ‖amplitude x y A m‖ ≤ ∏ i ∈ Finset.range m, b i := by
  calc
    _ ≤ ‖x‖ * ‖chain A m y‖ := norm_inner_le_norm _ _
    _ ≤ ‖chain A m y‖ := mul_le_of_le_one_left (norm_nonneg _) hx
    _ ≤ ‖chain A m‖ * ‖y‖ := (chain A m).le_opNorm y
    _ ≤ ‖chain A m‖ := mul_le_of_le_one_right (norm_nonneg _) hy
    _ ≤ _ := chain_bound _ _ _ h

/-- The unnormalized sewn matrix element, after local pressure rescaling.
All scalar factors telescope, including the two omitted collars. -/
theorem scale_amplitude (D : Traces) (R : ℝ) (t : ℕ → ℝ) (x y : E)
    (A : ℕ → E →L[ℂ] E) (m : ℕ) :
    amplitude (scalar D R 0 (t 0) • x) (scalar D R (t m) (halfTime R) • y)
      (scaled D R t A) m = scalar D R 0 (halfTime R) * amplitude x y A m := by
  rw [amplitude, chain_scaled, clm_smul_apply, map_smul, inner_smul_left,
    inner_smul_right, inner_smul_right, amplitude]
  have hc : starRingEnd ℂ (scalar D R 0 (t 0)) = scalar D R 0 (t 0) := scalar_real _ _ _ _
  rw [hc, ← mul_assoc, ← mul_assoc, scalar_mul, scalar_mul]

theorem scalar_loop (D : Traces) (R : ℝ) :
    scalar D R 0 (halfTime R) * (D.loop : ℂ) = (D.mass R : ℂ) := by
  simp [scalar, Traces.mass]

/-- Normalization preserves the complex expectation exactly. This
identity requires no domination, positivity, or symmetry of insertions. -/
theorem expectation_eq (D : Traces) (R : ℝ) (t : ℕ → ℝ) (x y : E)
    (A : ℕ → E →L[ℂ] E) (m : ℕ) :
    amplitude (scalar D R 0 (t 0) • x) (scalar D R (t m) (halfTime R) • y)
      (scaled D R t A) m / (D.mass R : ℂ) = amplitude x y A m / (D.loop : ℂ) := by
  have hs : scalar D R 0 (halfTime R) ≠ 0 := by
    unfold scalar
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (D.weight_pos _ _ _).ne')
  rw [scale_amplitude, ← scalar_loop, mul_div_mul_left _ _ hs]

/-- If the normalized local operators satisfy bounds b_i, the full loop
expectation pays just one factor exp(C), independently of m. -/
theorem expectation_bound {D : Traces} {R C : ℝ} (hz : Real.exp (-C) ≤ D.mass R)
    (t : ℕ → ℝ) (x y : E) (A : ℕ → E →L[ℂ] E) (m : ℕ) (b : ℕ → ℝ)
    (hx : ‖scalar D R 0 (t 0) • x‖ ≤ 1)
    (hy : ‖scalar D R (t m) (halfTime R) • y‖ ≤ 1)
    (h : ∀ i < m, ‖scaled D R t A i‖ ≤ b i) :
    ‖amplitude x y A m / (D.loop : ℂ)‖ ≤ Real.exp C * ∏ i ∈ Finset.range m, b i := by
  have h0 := D.mass_pos R
  have hb := amplitude_bound hx hy _ _ m h
  rw [← expectation_eq D R t, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le,
    div_eq_inv_mul]
  apply mul_le_mul _ hb (norm_nonneg _) (Real.exp_pos _).le
  have hi := one_div_le_one_div_of_le (Real.exp_pos _) hz
  simpa [Real.exp_neg] using hi

/-- Actual observation endpoints, in the outward cylinder coordinate. -/
def leftCut (R : ℝ) := R * Real.log (19 / 10)
def rightCut (R : ℝ) := R * Real.log (31 / 10)

theorem collar_lengths {R : ℝ} (hR : 0 < R) :
    halfTime R / 4 ≤ leftCut R ∧ leftCut R < rightCut R ∧
      halfTime R / 4 ≤ halfTime R - rightCut R := by
  have h₁ := Real.log_le_log (by norm_num : (0 : ℝ) < 5)
    (show (5 : ℝ) ≤ (19 / 10 : ℝ) ^ 4 by norm_num)
  have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < (31 / 10 : ℝ) ^ 4)
    (show (31 / 10 : ℝ) ^ 4 ≤ (5 : ℝ) ^ 3 by norm_num)
  rw [Real.log_pow] at h₁
  rw [Real.log_pow, Real.log_pow] at h₂
  norm_num at h₁ h₂
  unfold halfTime leftCut rightCut
  refine ⟨?_, mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) hR, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h₁ hR.le]
  · linarith [mul_le_mul_of_nonneg_left h₂ hR.le]

open MeasureTheory

/-- Test against both endpoints under a positive path measure. The input
`hpos` is the matrix element of the positive kernel with absolute values
on the endpoint tests, while `hins` specifies the inserted path integral.
The absolute-value operation need only preserve the endpoint norm. -/
theorem insertion_norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (l r : E → Ω → ℂ) (absVec : E → E) (ha : ∀ x, ‖absVec x‖ = ‖x‖)
    (A B : E →L[ℂ] E) (F : Ω → ℂ) {b : ℝ} (hb : 0 ≤ b) (hf : ∀ᵐ w ∂μ, ‖F w‖ ≤ b)
    (hi : ∀ x y, Integrable (fun w => ‖l y w‖ * ‖r x w‖) μ)
    (hpos : ∀ x y, (∫ w, ‖l y w‖ * ‖r x w‖ ∂μ) = ‖⟪absVec y, A (absVec x)⟫_ℂ‖)
    (hins : ∀ x y, ⟪y, B x⟫_ℂ = ∫ w, F w * (star (l y w) * r x w) ∂μ) :
    ‖B‖ ≤ b * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
  intro x y hx hy
  have hxy : ‖⟪absVec y, A (absVec x)⟫_ℂ‖ ≤ ‖A‖ := by
    apply (norm_inner_le_norm _ _).trans
    rw [ha, hy, one_mul]
    simpa [ha, hx] using A.le_opNorm (absVec x)
  have hdom : ‖∫ w, F w * (star (l y w) * r x w) ∂μ‖ ≤
      ∫ w, b * (‖l y w‖ * ‖r x w‖) ∂μ := by
    apply norm_integral_le_of_norm_le ((hi x y).const_mul b)
    filter_upwards [hf] with w hw
    rw [norm_mul, norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  apply (RCLike.re_le_norm _).trans
  rw [norm_inner_symm, hins]
  rw [integral_const_mul, hpos] at hdom
  exact hdom.trans (mul_le_mul_of_nonneg_left hxy hb)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Raw physical inputs at one ring count. The transfers and endpoint
vectors are *unnormalized*. `sew` is a single identity on the whole
observation interval. No subdivision, mass or contraction bound is assumed.
`schatten` is the varying-profile trace estimate from Schatten Hölder
and approximation by constant segments. -/
structure Annulus (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : ℝ) (D : Traces) where
  U : ℝ → ℝ → H →L[ℂ] H
  diagonal : ∀ a ∈ Icc 0 (halfTime R), U a a = 1
  split : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ halfTime R → U a b * U b c = U a c
  schatten : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R →
    SchattenBound (U a b) (halfTime R / (b - a)) (D.cost R a b)
  left : Pair H H
  right : Pair H H
  left_kernel : CollarKernel (U 0 (leftCut R)) left
  right_kernel : CollarKernel (U (rightCut R) (halfTime R)) right
  sew : let K := U (leftCut R) (rightCut R)
        ⟪left, tensor K K right⟫_ℂ = (D.loop : ℂ)

namespace Annulus

variable {R : ℝ} {D : Traces} (P : Annulus H R D)

def W (a b : ℝ) := normalized D R a b (P.U a b)
def pair (a b : ℝ) := tensor (P.W a b) (P.W a b)
def initial := scalar D R 0 (leftCut R) • P.left
def terminal := scalar D R (rightCut R) (halfTime R) • P.right

theorem endpoint_bounds (hR : 0 < R) : ‖P.initial‖ ≤ 1 ∧ ‖P.terminal‖ ≤ 1 := by
  obtain ⟨hl, hmid, hr⟩ := collar_lengths hR
  have hL := halfTime_pos hR
  have hl' : 0 < leftCut R := by linarith
  have hr' : rightCut R < halfTime R := by linarith
  have hs := P.schatten 0 (leftCut R) le_rfl hl' (by linarith)
  have ht := P.schatten (rightCut R) (halfTime R) (by linarith) hr' le_rfl
  refine ⟨hs.collar (by positivity) ?_ P.left_kernel, ht.collar
    (div_pos hL (sub_pos.mpr hr')) ?_ P.right_kernel⟩
  · rw [div_le_iff₀ (by linarith : 0 < leftCut R - 0)]
    linarith
  · rw [div_le_iff₀ (sub_pos.mpr hr')]
    linarith

theorem pair_scalar (a b : ℝ) :
    P.pair a b = scalar D R a b • tensor (P.U a b) (P.U a b) := tensor_smul _ _ _

theorem pair_bound (hR : 0 < R) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ halfTime R) :
    ‖P.pair a b‖ ≤ 1 := by
  apply pair_contraction
  rcases hab.eq_or_lt with rfl | hab
  · rw [W, normalized, D.weight_same, Complex.ofReal_one, one_smul, P.diagonal _ ⟨ha, hb⟩]
    exact ContinuousLinearMap.norm_id_le
  · exact normalized_contraction hR hab (P.schatten a b ha hab hb)

theorem pair_split {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ halfTime R) : P.pair a b * P.pair b c = P.pair a c := by
  rw [pair_scalar, pair_scalar, pair_scalar, smul_mul_assoc, mul_smul_comm, smul_smul,
    scalar_mul, tensor_mul, P.split a b c ha hab hbc hc]

theorem chain_eq (t : ℕ → ℝ) (ht : Monotone t) (m : ℕ) (hl : 0 ≤ t 0)
    (hr : t m ≤ halfTime R) :
    chain (fun i => P.pair (t i) (t (i + 1))) m = P.pair (t 0) (t m) := by
  induction m with
  | zero =>
    rw [chain, pair_scalar, P.diagonal _ ⟨hl, hr⟩, tensor_one]
    simp [scalar]
  | succ m ih =>
    have hm := ht (Nat.le_succ m)
    rw [chain, ih (hm.trans hr), P.pair_split hl (ht (Nat.zero_le m)) hm hr]

theorem sewn_mass : ⟪P.initial, P.pair (leftCut R) (rightCut R) P.terminal⟫_ℂ =
    (D.mass R : ℂ) := by
  rw [initial, terminal, pair_scalar, clm_smul_apply, map_smul, inner_smul_left,
    inner_smul_right, inner_smul_right]
  have hc : starRingEnd ℂ (scalar D R 0 (leftCut R)) = scalar D R 0 (leftCut R) :=
    scalar_real _ _ _ _
  rw [hc, ← mul_assoc, ← mul_assoc, scalar_mul, scalar_mul, P.sew, scalar_loop]

theorem subdivision_mass (hR : 0 < R) (t : ℕ → ℝ) (ht : Monotone t) (m : ℕ)
    (hl : t 0 = leftCut R) (hr : t m = rightCut R) :
    amplitude P.initial P.terminal (fun i => P.pair (t i) (t (i + 1))) m =
      (D.mass R : ℂ) := by
  obtain ⟨h₁, _, h₂⟩ := collar_lengths hR
  have hL := halfTime_pos hR
  rw [amplitude, P.chain_eq t ht m (by linarith) (by linarith), hl, hr, P.sewn_mass]

include P in
theorem mass_upper (hR : 0 < R) : D.mass R ≤ 1 := by
  obtain ⟨h₁, hmid, h₂⟩ := collar_lengths hR
  have hL := halfTime_pos hR
  have hop := P.pair_bound hR (by linarith) hmid.le (by linarith)
  obtain ⟨hl, hr⟩ := P.endpoint_bounds hR
  calc
    D.mass R = ‖(D.mass R : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (D.mass_pos _).le]
    _ = ‖⟪P.initial, P.pair (leftCut R) (rightCut R) P.terminal⟫_ℂ‖ := by rw [P.sewn_mass]
    _ ≤ ‖P.initial‖ * ‖P.pair (leftCut R) (rightCut R) P.terminal‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (1 * 1 : ℝ) := mul_le_mul hl
      (((P.pair _ _).le_opNorm _).trans (mul_le_mul hop hr (norm_nonneg _) zero_le_one))
      (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

end Annulus

namespace Annulus

variable {R : ℝ} {D : Traces} (P : Annulus H R D)

/-- The conclusions for a single reflected loop. In the last field the
operators `A` are raw inserted transfers. The individual bounds follow
from `insertion_norm` for path insertions. Empty gaps have the additional
angular estimate on vectors of the specified character. -/
structure Paired (ρ : ℝ → H →L[ℂ] H) (C : ℝ) : Prop where
  endpoints : ‖P.initial‖ ≤ 1 ∧ ‖P.terminal‖ ≤ 1
  mass : D.mass R ∈ Icc (Real.exp (-C)) 1
  contraction : ∀ a b, 0 ≤ a → a ≤ b → b ≤ halfTime R → ‖P.pair a b‖ ≤ 1
  intertwines : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R → ∀ θ,
    Commute (P.pair a b) (first (ρ θ))
  angular : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R → ∀ j : ℤ,
    ∀ z ∈ sector (fun θ => first (ρ θ)) j,
      ‖P.pair a b z‖ ≤ decay j (b - a) R * ‖z‖
  subdivisions : ∀ t : ℕ → ℝ, Monotone t → ∀ m, t 0 = leftCut R → t m = rightCut R →
    amplitude P.initial P.terminal (fun i => P.pair (t i) (t (i + 1))) m = (D.mass R : ℂ)
  insertions : ∀ (t : ℕ → ℝ) (m : ℕ), t 0 = leftCut R → t m = rightCut R →
    ∀ (A : ℕ → Pair H H →L[ℂ] Pair H H) (b : ℕ → ℝ),
      (∀ i < m, ‖scaled D R t A i‖ ≤ b i) →
      ‖amplitude P.left P.right A m / (D.loop : ℂ)‖ ≤ Real.exp C * ∏ i ∈ Finset.range m, b i

variable [CompleteSpace H]

/-- Model-specific rotation and positive-half input. No norm inequality
on any nonzero angular sector is included. -/
structure ShiftData (ρ : ℝ → H →L[ℂ] H) : Prop where
  invariant : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R → ∀ θ, Commute (P.U a b) (ρ θ)
  mesh : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R →
    ∃ K : ℕ → H →L[ℂ] H, Tendsto K atTop (𝓝 (P.U a b)) ∧
      ∀ (j : ℤ) (i : ℕ), ImaginaryShifts (sector ρ j) j (b - a) R (K i)

theorem paired_of_mass {ρ : ℝ → H →L[ℂ] H} {C : ℝ} (hR : 0 < R)
    (hs : P.ShiftData ρ) (hz : Real.exp (-C) ≤ D.mass R) : P.Paired ρ C := by
  refine ⟨P.endpoint_bounds hR, ⟨hz, P.mass_upper hR⟩,
    fun _ _ => P.pair_bound hR, ?_, ?_, P.subdivision_mass hR, ?_⟩
  · intro a b ha hab hb θ
    apply pair_intertwines
    change P.W a b * ρ θ = ρ θ * P.W a b
    rw [W, normalized, smul_mul_assoc, mul_smul_comm, (hs.invariant a b ha hab hb θ).eq]
  · intro a b ha hab hb j z hz'
    obtain ⟨K, hk, hk'⟩ := hs.mesh a b ha hab hb
    exact paired_character hR hab hk (hk' j) (P.schatten a b ha hab hb) z hz'
  · intro t m hl hr A b h
    apply expectation_bound hz t P.left P.right A m b _ _ h
    · rw [hl]
      exact (P.endpoint_bounds hR).1
    · rw [hr]
      exact (P.endpoint_bounds hR).2

end Annulus

/-- (pr:paired), analytic normalization at fixed sufficiently large R.
The Hilbert space may vary with the ring count. The only large-ring
loss is the chosen positive `δ` in the geometric upper limit. For
`hchange` use `pr_change` or `upperLimit_of_limsup`. -/
theorem pr_paired {R A B δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (D : ℕ → Traces) (hthermal : ∀ᶠ n in atTop, (D n).ThermalBound (A * R ^ 2))
    (hchange : UpperLimit (fun n => (D n).change R) (B * R ^ 2))
    {G : ℕ → Type*} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℂ (G n)]
    [∀ n, CompleteSpace (G n)] (P : ∀ n, Annulus (G n) R (D n))
    (ρ : ∀ n, ℝ → G n →L[ℂ] G n) (hs : ∀ᶠ n in atTop, (P n).ShiftData (ρ n)) :
    ∀ᶠ n in atTop, (P n).Paired (ρ n) ((A + B + δ) * R ^ 2) := by
  filter_upwards [hs, eventually_mass_lower hR D hthermal hchange hδ] with n hn hz
  exact (P n).paired_of_mass hR hn hz

/-- The path representation of a raw inserted operator. The positive
measure includes the unnormalized interval weights and both endpoint
measures. The constant b bounds the insertion almost everywhere. -/
structure PathIntegral (Ω : Type*) [MeasurableSpace Ω] (A B : E →L[ℂ] E) (b : ℝ) where
  μ : Measure Ω
  l : E → Ω → ℂ
  r : E → Ω → ℂ
  absVec : E → E
  abs_norm : ∀ x, ‖absVec x‖ = ‖x‖
  F : Ω → ℂ
  nonneg : 0 ≤ b
  bounded : ∀ᵐ w ∂μ, ‖F w‖ ≤ b
  integrable : ∀ x y, Integrable (fun w => ‖l y w‖ * ‖r x w‖) μ
  positive : ∀ x y, (∫ w, ‖l y w‖ * ‖r x w‖ ∂μ) = ‖⟪absVec y, A (absVec x)⟫_ℂ‖
  inserted : ∀ x y, ⟪y, B x⟫_ℂ = ∫ w, F w * (star (l y w) * r x w) ∂μ

theorem PathIntegral.dominated {Ω : Type*} [MeasurableSpace Ω] {A B : E →L[ℂ] E}
    {b : ℝ} (p : PathIntegral Ω A B b) (s : ℂ) : ‖s • B‖ ≤ b * ‖s • A‖ := by
  rw [norm_smul, norm_smul, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left
    (insertion_norm p.μ p.l p.r p.absVec p.abs_norm A B p.F p.nonneg p.bounded
      p.integrable p.positive p.inserted) (norm_nonneg _)

/-- Pointwise kernel domination when the measure is the weighted bridge
at a fixed pair of endpoints. -/
theorem bridge_domination {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → ℂ} {b : ℝ} (hf : ∀ᵐ w ∂μ, ‖F w‖ ≤ b) :
    ‖∫ w, F w ∂μ‖ ≤ b * μ.real Set.univ := by
  have h := norm_integral_le_of_norm_le (integrable_const (μ := μ) b) hf
  rwa [integral_const, smul_eq_mul, mul_comm] at h

namespace Annulus

variable {R : ℝ} {D : Traces}

/-- Constructor taking the explicit constant-trace product control on
step approximants in place of an infinite varying-profile Schatten sum. -/
def ofSteps (hR : 0 < R) (U : ℝ → ℝ → H →L[ℂ] H)
    (diag : ∀ a ∈ Icc 0 (halfTime R), U a a = 1)
    (split : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ halfTime R → U a b * U b c = U a c)
    (steps : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R → StepTraces D R a b (U a b))
    (x y : Pair H H) (hx : CollarKernel (U 0 (leftCut R)) x)
    (hy : CollarKernel (U (rightCut R) (halfTime R)) y)
    (sew : let K := U (leftCut R) (rightCut R)
           ⟪x, tensor K K y⟫_ℂ = (D.loop : ℂ)) : Annulus H R D :=
  ⟨U, diag, split, fun a b ha hab hb => (steps a b ha hab hb).schatten hR ha hab hb,
    x, y, hx, hy, sew⟩

variable {P : Annulus H R D} {ρ : ℝ → H →L[ℂ] H}

/-- A product of arbitrary bounded insertions, with each raw positive
path representation specified separately. Only one global factor occurs.
The paths and endpoint laws may vary from one piece to the next. -/
theorem Paired.path_insertions {C : ℝ} (h : P.Paired ρ C) (hR : 0 < R)
    (t : ℕ → ℝ) (ht : Monotone t) (m : ℕ) (hl : t 0 = leftCut R) (hr : t m = rightCut R)
    (B : ℕ → Pair H H →L[ℂ] Pair H H) (b : ℕ → ℝ)
    {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (data : ∀ i < m, let A := P.U (t i) (t (i + 1))
                     PathIntegral (Ω i) (tensor A A) (B i) (b i)) :
    ‖amplitude P.left P.right B m / (D.loop : ℂ)‖ ≤
      Real.exp C * ∏ i ∈ Finset.range m, b i := by
  apply h.insertions t m hl hr B b
  intro i hi
  obtain ⟨ha, _, hb⟩ := collar_lengths hR
  have hL := halfTime_pos hR
  have hu := h.contraction (t i) (t (i + 1)) (by linarith [ht (Nat.zero_le i)])
    (ht (Nat.le_succ i)) (by linarith [ht (show i + 1 ≤ m from hi)])
  rw [P.pair_scalar] at hu
  exact ((data i hi).dominated (scalar D R (t i) (t (i + 1)))).trans
    (mul_le_of_le_one_right (data i hi).nonneg hu)

/-- Constructor for the rotation input directly from bounded factors
and the converging Wick test matrices. -/
theorem ShiftData.of_blocks [CompleteSpace H]
    (hrot : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R → ∀ θ, Commute (P.U a b) (ρ θ))
    (h : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R →
      ∃ K : ℕ → H →L[ℂ] H, Tendsto K atTop (𝓝 (P.U a b)) ∧
        ∀ i, BlockModel (sector ρ) (b - a) R (K i)) : P.ShiftData ρ := by
  refine ⟨hrot, fun a b ha hab hb => ?_⟩
  obtain ⟨K, hk, hm⟩ := h a b ha hab hb
  exact ⟨K, hk, fun j i => (hm i).shifts j⟩

end Annulus

section ConstantSegments

variable [CompleteSpace H]

/-- Multiplicative singular number inequalities for the full ordered
product, proved here from finite-dimensional volume bounds. -/
theorem chain_leading (A : ℕ → H →L[ℂ] H) (m : ℕ) (h : ∀ j < m, Approximable (A j)) :
    LeadingProducts (chain A m) A m := by
  intro n
  induction m with
  | zero =>
    rw [chain, Finset.range_zero, Finset.prod_empty]
    have hu : singular (1 : H →L[ℂ] H) 0 ≤ 1 := by
      rw [singular_zero]; exact ContinuousLinearMap.norm_id_le
    exact Finset.prod_le_one₀ (fun _ _ => singular_nonneg _ _)
      (fun k _ => (singular_antitone _ (Nat.zero_le k)).trans hu)
  | succ m ih =>
    rw [chain, Finset.prod_range_succ]
    exact (leading_mul_le _ _ (h m (Nat.lt_succ_self m)) n).trans
      (mul_le_mul_of_nonneg_right (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))
        (leading_nonneg _ _))

/-- Noncommutative Schatten Hölder for the trace powers used here.
Only the trace identities for the individual factors are inputs. -/
theorem chain_schatten (A : ℕ → H →L[ℂ] H) (m : ℕ) {p : ℝ} (hp : 0 < p) (w z : ℕ → ℝ)
    (hw : ∀ j < m, 0 < w j) (hw1 : ∑ j ∈ Finset.range m, w j = 1)
    (hz : ∀ j < m, 0 < z j)
    (ht : ∀ j < m, HasSum (fun i => singular (A j) i ^ (p / w j)) (z j)) :
    ∃ Z, HasSum (fun i => singular (chain A m) i ^ p) Z ∧
      Z ≤ ∏ j ∈ Finset.range m, z j ^ w j := by
  have hlead := chain_leading A m fun j hj =>
    approximable_of_sum (div_pos hp (hw j hj)) (ht j hj)
  have hfin := hlead.finite_holder hp w z hw hw1 hz ht
  have hnonneg : 0 ≤ (fun i => singular (chain A m) i ^ p) :=
    fun _ => Real.rpow_nonneg (singular_nonneg _ _) _
  exact ⟨_, (summable_of_sum_le hnonneg hfin).hasSum, Real.tsum_le_of_sum_le hnonneg hfin⟩

/-- Step approximation data for a rising interval. No inequality on a
variable-profile transfer or product is part of this input. -/
structure ConstantSegments (D : Traces) (R a b : ℝ) (K : H →L[ℂ] H) where
  partitions : ℕ → Mesh a b
  refines : Mesh.Refines partitions
  widths : ∀ k j, j < (partitions k).m → 0 < (partitions k).width j
  segment : ℕ → ℕ → H →L[ℂ] H
  convergence : Tendsto (fun k => chain (segment k) (partitions k).m) atTop (𝓝 K)
  trace : ∀ k j, j < (partitions k).m →
    HasSum (fun i => singular (segment k j) i ^ (halfTime R / (partitions k).width j))
      (D.short (rise R ((partitions k).t j)))

def ConstantSegments.steps {D : Traces} {R a b : ℝ} {K : H →L[ℂ] H}
    (S : ConstantSegments D R a b K) (hR : 0 < R) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ halfTime R) : StepTraces D R a b K :=
  StepTraces.of_leading hR ha hab hb S.partitions S.refines S.widths _ S.convergence
    S.segment (fun k => chain_leading _ _ fun j hj =>
      approximable_of_sum (div_pos (halfTime_pos hR) (S.widths k j hj)) (S.trace k j hj)) S.trace

/-- The varying-profile bound follows solely from individual segment
traces, mesh refinement and convergence of the ordered products. -/
theorem ConstantSegments.schatten {D : Traces} {R a b : ℝ} {K : H →L[ℂ] H}
    (S : ConstantSegments D R a b K) (hR : 0 < R) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ halfTime R) :
    SchattenBound K (halfTime R / (b - a)) (D.cost R a b) :=
  (S.steps hR ha hab hb).schatten hR ha hab hb

end ConstantSegments

/-- Lower-level entry point for one ring count. The interaction
construction supplies composition, the constant reference trace on
each segment, convergence of step and shifted-block approximations,
vacuum and endpoint Wick test identities, and the collar sewing
identities. All objects here are raw. In particular there are no
bounds on the varying transfer, collar sizes, mass or angular norms.
-/
structure LoopInput (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : ℝ) (D : Traces) (ρ : ℝ → H →L[ℂ] H) where
  U : ℝ → ℝ → H →L[ℂ] H
  diag : ∀ a ∈ Icc 0 (halfTime R), U a a = 1
  split : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ halfTime R → U a b * U b c = U a c
  segments : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R → ConstantSegments D R a b (U a b)
  invariant : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R → ∀ θ, Commute (U a b) (ρ θ)
  blocks : ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R →
    ∃ K : ℕ → H →L[ℂ] H, Tendsto K atTop (𝓝 (U a b)) ∧
      ∀ i, BlockModel (sector ρ) (b - a) R (K i)
  left : Pair H H
  right : Pair H H
  left_kernel : CollarKernel (U 0 (leftCut R)) left
  right_kernel : CollarKernel (U (rightCut R) (halfTime R)) right
  sew : let K := U (leftCut R) (rightCut R)
        ⟪left, tensor K K right⟫_ℂ = (D.loop : ℂ)

namespace LoopInput

variable [CompleteSpace H] {R : ℝ} {D : Traces} {ρ : ℝ → H →L[ℂ] H}
    (P : LoopInput H R D ρ)

def annulus (hR : 0 < R) : Annulus H R D :=
  Annulus.ofSteps hR P.U P.diag P.split
    (fun a b ha hab hb => (P.segments a b ha hab hb).steps hR ha hab hb)
    P.left P.right P.left_kernel P.right_kernel P.sew

theorem shifts (hR : 0 < R) : (P.annulus hR).ShiftData ρ :=
  Annulus.ShiftData.of_blocks P.invariant P.blocks

end LoopInput

/-- Full analytic implication, with the geometric comparison supplied
only along converging constant tests. The ring count is chosen before any
subdivision, inserted operators, or angular indices are chosen. -/
theorem pr_paired_from_inputs {R A B δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (D : ℕ → Traces) (hthermal : ∀ᶠ n in atTop, (D n).ThermalBound (A * R ^ 2))
    {row : ℕ → ℝ → ℝ} {bulk : ℝ → ℝ} (hr : ∀ n, ContinuousOn (row n) (Icc 1 5))
    (hb : ContinuousOn bulk (Icc 1 5))
    (hgeom : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : ℕ → ℝ,
      (∀ i, a i ∈ Icc (1 : ℝ) 5) → ∀ x ∈ Icc (1 : ℝ) 5, Tendsto a atTop (𝓝 x) →
      UpperLimit (fun i => error R (D (φ i)) (row (φ i)) bulk (a i)) (B * R ^ 2))
    {G : ℕ → Type*} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℂ (G n)]
    [∀ n, CompleteSpace (G n)] (ρ : ∀ n, ℝ → G n →L[ℂ] G n)
    (P : ∀ n, LoopInput (G n) R (D n) (ρ n)) :
    ∀ᶠ n in atTop, ((P n).annulus hR).Paired (ρ n) ((A + B + δ) * R ^ 2) :=
  pr_paired hR hδ D hthermal (pr_change hR D hr hb hgeom)
    (fun n => (P n).annulus hR) ρ (Eventually.of_forall fun n => (P n).shifts hR)

/-- Outward time coordinate for a Euclidean radius. -/
def cylinderTime (R r : ℝ) := R * Real.log (r / R)

theorem cylinder_gap {R r s : ℝ} (hR : 0 < R) (hr : 0 < r) (hs : 0 < s) :
    cylinderTime R s - cylinderTime R r = R * Real.log (s / r) := by
  unfold cylinderTime
  rw [← mul_sub, ← Real.log_div (div_pos hs hR).ne' (div_pos hr hR).ne',
    div_div_div_cancel_right₀ hR.ne']

theorem decay_radii {R r s : ℝ} (hR : 0 < R) (hr : 0 < r) (hs : 0 < s) (j : ℤ) :
    decay j (cylinderTime R s - cylinderTime R r) R = (r / s) ^ j.natAbs := by
  rw [decay, cylinder_gap hR hr hs,
    show -|(j : ℝ)| * (R * Real.log (s / r)) / R =
      (j.natAbs : ℝ) * Real.log (r / s) by
      rw [Nat.cast_natAbs, Int.cast_abs, Real.log_div hs.ne' hr.ne',
        Real.log_div hr.ne' hs.ne']
      field_simp
      ring, Real.exp_natCast_mul, Real.exp_log (div_pos hr hs)]

/-- The estimate on the physical observation annulus, expressed as the
radius ratio to the absolute angular index. -/
theorem Annulus.Paired.radii {R C r s : ℝ} {D : Traces} {P : Annulus H R D}
    {ρ : ℝ → H →L[ℂ] H} (h : P.Paired ρ C) (hR : 0 < R) (hr : 19 / 10 * R ≤ r)
    (hrs : r < s) (hs : s ≤ 31 / 10 * R) (j : ℤ)
    (z : Pair H H) (hz : z ∈ sector (fun θ => first (ρ θ)) j) :
    ‖P.pair (cylinderTime R r) (cylinderTime R s) z‖ ≤ (r / s) ^ j.natAbs * ‖z‖ := by
  have hr' : 0 < r := by linarith
  have ha : 0 ≤ cylinderTime R r :=
    mul_nonneg hR.le (Real.log_nonneg ((le_div_iff₀ hR).mpr (by linarith)))
  have hab : cylinderTime R r < cylinderTime R s :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hr' hR)
      (div_lt_div_of_pos_right hrs hR)) hR
  have hb : cylinderTime R s ≤ halfTime R :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hr'.trans hrs) hR)
      ((div_le_iff₀ hR).mpr (by linarith))) hR.le
  rw [← decay_radii hR hr' (hr'.trans hrs)]
  exact h.angular _ _ ha hab hb j z hz

end Ordered.Pressure
