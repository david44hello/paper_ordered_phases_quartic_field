-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityHolomorphic
public import Ordered.Proofs.MeridianDensitySummation

/-!
# Section 22. Propagated meridional tests and the reflection inputs

## Density

* `Rings` takes the finite ring operators B and D in orthonormal coordinates
  with their two lower form bounds. `Rings.propagated` uses the spectral
  multiplier exp(-b Ωₖ) / sqrt(2 Ωₖ) separately on each mode.
* `Propagator.dense` is the first-chaos statement. Smooth real smears
  have compact support strictly in (0,π). The orthogonality relation tests
  the actual Fourier series. Exponential decay, the identity theorem in a
  strip and Fourier inversion on the circle force every mode to vanish.
* `Chaos` is the closed symmetric subspace in square-summable mode tuples.
  `Fock` is their Hilbert direct sum, including the vacuum. The normalization
  in `wick` is the permutation sum divided by sqrt(m!).
* `Rings.propagate` identifies the propagated Wick polynomial with the action
  of the free gap on the unpropagated smear polynomial. The resulting
  `Rings.propagated_dense` supplies the density in `ShiftBlock.TestLimits`.

## Twists and cross covariance

* `Rings.block` supplies the Gaussian gap as a ShiftBlock. `Rings.gap_analytic`,
  `Rings.gap_real` and `Rings.gap_imaginary` give the operator-norm holomorphic
  family and both specializations. `Rings.wick_continue` continues a finite
  sum of Gaussian pairings from rotations for bounded insertions.
* `Rings.TimeSpectrum.matrix_identity` and `inverse_time` identify the angular
  coefficients of the two-image integral. The normalized angular coefficients
  include 1/(2π). The time convention uses angular frequency 2πξ and measure
  dξ. `spectral_meas` in the same namespace avoids any Borel basis selection.
* `Rings.TimeSpectrum.shifted` gives the pointwise formula on the common
  strip. `Rings.truncation_limit` gives symmetric Fourier convergence on the
  open reflected interval, including equal times. `Rings.crossMatrix_pos`
  applies the two-image positivity result in PressureReflection.

## Physical inputs still required

Use `Rings.testLimits` with exact finite Wick samples or
`Rings.testLimits_of_cutoffs` with finite Fourier sums. Supply the Gaussian
chaos realization J, the zero-mode identification of its vacuum, and the
approximation of the four endpoint entries for each propagated polynomial.
The companion vector is chosen once before all repetition counts. These
are model identifications and approximation hypotheses. Neither Gaussian
polynomial density in finite L^q nor continuity through unbounded interaction
multipliers follows from the Hilbert density proved here.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

theorem band_identity {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (band 1)) (hg : AnalyticOnNhd ℂ g (band 1))
    (h : ∀ s : ℝ, f (s * Complex.I) = g (s * Complex.I)) :
    EqOn f g (band 1) := by
  have ht : Tendsto (fun s : ℝ => (s:ℂ) * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using! ((Complex.continuous_ofReal.mul (continuous_const (y := Complex.I))).tendsto
        (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs)) Complex.I_ne_zero
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (band_connected _)
    (show (0:ℂ) ∈ band 1 by simp [band]) (ht.frequently (Eventually.of_forall h).frequently)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- One Wick pairing. At equal times there is no shift, so a fixed
covariance (for example, of smooth smears on that slice) suffices. -/
inductive Pairing (P : Rings E) where
  | fixed (u : ℂ)
  | separated (x y : E) (t θ speed : ℝ) (ht : t ≠ 0)
      (hs : |speed| ≤ |t| / P.radius)

namespace Pairing

variable {P : Rings E}

def complexValue (p : Pairing P) (z : ℂ) : ℂ :=
  match p with
  | .fixed c => c
  | .separated x y t θ v _ _ =>
    series (P.coeff x y t) (θ + z * v * Complex.I)

def rotated (p : Pairing P) (s : ℝ) : ℂ :=
  match p with
  | .fixed c => c
  | .separated x y t θ v _ _ =>
    series (P.coeff x y t) (↑(θ - s * v) : ℂ)

theorem imaginary (p : Pairing P) (s : ℝ) :
    p.complexValue (s * Complex.I) = p.rotated s := by
  cases p with
  | fixed _ => rfl
  | separated x y t θ v _ _ =>
    apply congrArg (series (P.coeff x y t))
    push_cast
    rw [show (s:ℂ)*Complex.I*v*Complex.I = s*v*Complex.I^2 by ring,Complex.I_sq]
    ring

theorem analytic (p : Pairing P) : AnalyticOnNhd ℂ p.complexValue (band 1) := by
  cases p with
  | fixed _ => exact analyticOnNhd_const
  | separated x y t θ v ht hv =>
    intro z hz
    let f := fun z : ℂ => (θ:ℂ) + z * v * Complex.I
    have h : |(f z).im| < |t| / P.radius := by
      simp only [f,Complex.add_im,Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_im,
        Complex.ofReal_re,Complex.mul_re,zero_add,mul_one,mul_zero,add_zero,sub_zero,abs_mul]
      exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left (div_pos (abs_pos.mpr ht) P.positive) hz)
    obtain ⟨r,hr,hr'⟩ := exists_between h
    have hf : Differentiable ℂ f := by unfold f; fun_prop
    exact ((P.coeff_decay x y ht).analytic hr' (f z) hr).comp (hf.analyticAt z)

end Pairing

namespace Rings
variable (P : Rings E)

abbrev Space (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Fock (Index E)

/-- A fixed bounded insertion, after a positive free interval. For
polynomial matrix tests one uses the bounded finite-chaos compressions. -/
structure Step (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  d : ℝ
  pos : 0 < d
  insert : Space E →L[ℂ] Space E

def evaluate (gap : ∀ d : ℝ, 0 < d → Space E →L[ℂ] Space E) (v : Space E) :
    List (Step E) → Space E
  | [] => v
  | B :: L => B.insert (gap B.d B.pos (evaluate gap v L))

def curve (z : ℂ) (v : Space E) (L : List (Step E)) :=
  evaluate (fun _ hd => P.holomorphicGap hd.le z) v L

def alongReal {κ : ℝ} (hk : |κ| < 1) (v : Space E) (L : List (Step E)) :=
  evaluate (fun _ hd => (P.twisted hd.le hk.le).second) v L

def ordinary (s : ℝ) (v : Space E) (L : List (Step E)) :=
  evaluate (fun d hd => (P.free hd.le).second.comp
    (rotation (Index E) (s*d/P.radius)).second) v L

theorem curve_real {κ : ℝ} (hk : |κ| < 1) (v : Space E) (L : List (Step E)) :
    P.curve κ v L = P.alongReal hk v L := by
  unfold curve alongReal
  congr 1
  exact funext fun _ => funext fun hd => P.gap_real hd hk

theorem curve_imaginary (s : ℝ) (v : Space E) (L : List (Step E)) :
    P.curve (s * Complex.I) v L = P.ordinary s v L := by
  unfold curve ordinary
  congr 1
  exact funext fun _ => funext fun hd => P.gap_imaginary hd s

theorem curve_diff (v : Space E) (L : List (Step E)) :
    DifferentiableOn ℂ (fun z => P.curve z v L) (band 1) := by
  induction L with
  | nil => exact differentiableOn_const _
  | cons B L ih =>
    have h := (P.gap_analytic B.pos).differentiableOn.clm_apply ih
    exact B.insert.differentiable.comp_differentiableOn h

theorem matrix_analytic (u v : Space E) (L : List (Step E)) :
    AnalyticOnNhd ℂ (fun z => ⟪u,P.curve z v L⟫_ℂ) (band 1) :=
  ((innerSL ℂ u).differentiable.comp_differentiableOn
    (P.curve_diff v L)).analyticOnNhd (band_open _)

variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

/-- Continue a finite sum of Wick pairings from ordinary rotations. The
Gaussian computation is required only for real angular displacements. -/
theorem wick_continue (u v : Space E) (L : List (Step E))
    (a : I → ℂ) (p : ∀ i, J i → Pairing P)
    (h : ∀ s, ⟪u,P.ordinary s v L⟫_ℂ =
      ∑ i, a i * ∏ j, (p i j).rotated s) {κ : ℝ} (hk : |κ| < 1) :
    ⟪u,P.alongReal hk v L⟫_ℂ = ∑ i, a i * ∏ j, (p i j).complexValue κ := by
  let f := fun z : ℂ => ∑ i, a i * ∏ j, (p i j).complexValue z
  have hf : AnalyticOnNhd ℂ f (band 1) := by
    refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
    exact (analyticOnNhd_const (v := a i)).mul
      (Finset.analyticOnNhd_fun_prod _ fun j _ => (p i j).analytic)
  rw [← P.curve_real hk]
  refine band_identity (P.matrix_analytic u v L) hf ?_ (show (κ:ℂ) ∈ band 1 by simpa [band] using hk)
  intro s
  rw [P.curve_imaginary,h]
  simp only [f,Pairing.imaginary]

end Rings

section Endpoint
open scoped Matrix.Norms.L2Operator

namespace Rings

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E}

/-- Approximate using only finite Fourier and Wick sums. The sample is
fixed before sending its Fourier cutoff to infinity. -/
theorem Sample.limit_of_cutoffs {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ S : P.Sample, ∀ᶠ N in atTop, dist (S.gramAt N) A ≤ ε) :
    ∃ W : ℕ → P.Sample, Tendsto (fun l => (W l).gram) atTop (𝓝 A) := by
  choose W hW using fun n : ℕ => h (1 / ((n:ℝ)+1)) (by positivity)
  refine ⟨W,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
    with n hn
  exact lt_of_le_of_lt (le_of_tendsto ((W n).gramAt_limit.dist tendsto_const_nhds)
    (hW n)) hn

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : ℤ → Submodule ℂ H} {R κ b : ℝ}

/-- Section 22 interface. A finite covariance model at every accuracy
suffices. The second endpoint y must be independent of k. -/
theorem testLimits_of_cutoffs (P : Rings E) (e : OrthonormalBasis (Index E) ℂ E)
    (hb : 0 < b) (J : Fock (Index E) ≃ₗᵢ[ℂ] H) (L : List (ShiftBlock M R κ))
    (h0 : J (vacuum _) ∈ M 0)
    (h : ∀ p : Polynomial E, ∃ y : H, ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      ∃ S : P.Sample, ∀ᶠ N in atTop, dist (S.gramAt N)
        (endpointGram (ShiftBlock.twist L) k (J (vacuum _))
          (J ((P.free hb.le).second (P.rawPolynomial e p))) y) ≤ ε) :
    ShiftBlock.TestLimits L := by
  apply P.testLimits e hb J L h0
  intro p
  obtain ⟨y,hy⟩ := h p
  exact ⟨y,fun k hk => Sample.limit_of_cutoffs (hy k hk)⟩

end Rings
end Endpoint

end Ordered.MeridianDensity
end
