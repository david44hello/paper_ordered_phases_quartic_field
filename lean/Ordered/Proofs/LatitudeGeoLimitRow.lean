-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoLimitTaylor

/-! The full six neighbour row of a separated test in one copy, with a radial cutoff on the edges. It converges uniformly to the metric Laplacian of the test. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace Ordered.Charts.Physical

/-- A function with two explicit derivatives. -/
structure Twice where
  f : ℝ → ℝ
  f₁ : ℝ → ℝ
  f₂ : ℝ → ℝ
  first : ∀ t, HasDerivAt f (f₁ t) t
  second : ∀ t, HasDerivAt f₁ (f₂ t) t
  cont : Continuous f₂

namespace Twice
variable (U V : Twice)

theorem cont₁ : Continuous U.f₁ := continuous_iff_continuousAt.mpr fun t => (U.second t).continuousAt
theorem cont₀ : Continuous U.f := continuous_iff_continuousAt.mpr fun t => (U.first t).continuousAt

theorem smooth : ContDiff ℝ 2 U.f := by
  have e1 : deriv U.f = U.f₁ := funext fun t => (U.first t).deriv
  have e2 : deriv U.f₁ = U.f₂ := funext fun t => (U.second t).deriv
  have h1 : ContDiff ℝ 1 U.f₁ :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (U.second t).differentiableAt, by rw [e2]; exact U.cont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun t => (U.first t).differentiableAt, by simp, by rwa [e1]⟩

def mul : Twice where
  f t := U.f t * V.f t
  f₁ t := U.f₁ t * V.f t + U.f t * V.f₁ t
  f₂ t := U.f₂ t * V.f t + 2 * (U.f₁ t * V.f₁ t) + U.f t * V.f₂ t
  first t := (U.first t).mul (V.first t)
  second t := (((U.second t).mul (V.first t)).add ((U.first t).mul (V.second t))).congr_deriv
    (by ring)
  cont := by
    have := U.cont; have := V.cont; have := U.cont₁; have := V.cont₁
    have := U.cont₀; have := V.cont₀
    fun_prop

def affine (c d : ℝ) : Twice where
  f t := U.f (c + d*t)
  f₁ t := d * U.f₁ (c + d*t)
  f₂ t := d^2 * U.f₂ (c + d*t)
  first t := ((U.first _).comp t (((hasDerivAt_id' t).const_mul d).const_add c)).congr_deriv (by ring)
  second t := (((U.second _).comp t (((hasDerivAt_id' t).const_mul d).const_add c)).const_mul
    d).congr_deriv (by ring)
  cont := by have := U.cont; fun_prop

/-- The half density in the variable log |z|². -/
def decay (c : ℝ) : Twice where
  f t := c * exp (-t/4)
  f₁ t := -(c * exp (-t/4))/4
  f₂ t := (c * exp (-t/4))/16
  first t := (((hasDerivAt_neg t).div_const 4).exp.const_mul c).congr_deriv (by ring)
  second t := ((((hasDerivAt_neg t).div_const 4).exp.const_mul c).neg.div_const 4).congr_deriv
    (by ring)
  cont := by fun_prop

def const (c : ℝ) : Twice := ⟨fun _ => c, 0, 0, fun t => hasDerivAt_const t c,
  fun t => hasDerivAt_const t 0, continuous_const⟩

end Twice

def _root_.Ordered.Charts.Factor.twice {P : Physical} (F : Factor P) : Twice :=
  ⟨F.u,F.v,F.w,F.first,F.second,F.cont⟩

def round : Angular where
  H _ := 1
  κ := 0
  nonneg := le_rfl
  smooth := contDiffOn_const
  scale _ _ _ := rfl
  eigen x _ := by simp [InnerProductSpace.laplacian_const]

variable (P : Physical)

def amp (b : Bool) (U : ℝ → ℝ) (Y : Angular) (z : E) :=
  √(P.R/‖z‖) * U (P.heightTime b ‖z‖) * Y.H z

theorem laplace_amp (b : Bool) (U : Twice) (Y : Angular) :
    ContDiffOn ℝ 2 (P.amp b U.f Y) {0}ᶜ ∧ ∀ z ≠ 0, Laplacian.laplacian (P.amp b U.f Y) z =
      √(P.R/‖z‖) * (P.R^2 * U.f₂ (P.heightTime b ‖z‖) -
        (1/4 + Y.κ) * U.f (P.heightTime b ‖z‖)) * Y.H z / ‖z‖^2 := by
  have hR := P.radius_pos
  let c := if b then P.period + P.R * log P.R else -(P.R * log P.R)
  let d := if b then -(P.R/2) else P.R/2
  have hd : d^2 = P.R^2/4 := by unfold d; split_ifs <;> ring
  let B := (Twice.decay √P.R).mul (U.affine c d)
  have ht {z : E} (hz : z ≠ 0) : c + d * log (‖z‖^2) = P.heightTime b ‖z‖ := by
    have := norm_pos_iff.mpr hz
    unfold c d heightTime
    rw [log_pow, log_div this.ne' hR.ne']
    split_ifs <;> push_cast <;> ring
  have hs {z : E} (hz : z ≠ 0) : √P.R * exp (-log (‖z‖^2)/4) = √(P.R/‖z‖) := by
    have hn := norm_pos_iff.mpr hz
    have e : -log (‖z‖^2)/4 = -(log ‖z‖/2) := by rw [log_pow]; push_cast; ring
    rw [e, exp_neg, exp_half, exp_log hn, sqrt_div hR.le, div_eq_mul_inv]
  have he {z : E} (hz : z ≠ 0) : P.amp b U.f Y z = B.f (log (‖z‖^2)) * Y.H z := by
    simp only [B, Twice.mul, Twice.decay, Twice.affine]
    rw [ht hz, hs hz]
    rfl
  have hY : ContDiffOn ℝ 2 Y.H {0}ᶜ := by exact_mod_cast contDiffOn_infty.mp Y.smooth 2
  have hφ : ContDiffOn ℝ 2 (fun z : E => B.f (log (‖z‖^2)) * Y.H z) {0}ᶜ := by
    refine ContDiffOn.mul ?_ hY
    apply B.smooth.comp_contDiffOn
    exact (contDiff_norm_sq ℝ).contDiffOn.log fun z hz =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  refine ⟨hφ.congr fun z hz => he hz, fun z hz => ?_⟩
  have hg : P.amp b U.f Y =ᶠ[𝓝 z] fun z : E => B.f (log (‖z‖^2)) * Y.H z := by
    filter_upwards [punctured.mem_nhds hz] with y hy
    exact he hy
  rw [(InnerProductSpace.laplacian_congr_nhds hg).eq_of_nhds,
    laplace_ray B.first B.second Y hφ hz]
  congr 2
  simp only [B, Twice.mul, Twice.decay, Twice.affine]
  rw [ht hz, hs hz, hd]
  ring

/-- A test in one copy. -/
def wave (b : Bool) (χ : ℝ → ℝ) (Y : Angular) (z : E) := χ (P.heightTime b ‖z‖) * Y.H z

/-- The metric Laplacian of a test in one copy. -/
def source (F : Factor P) (b : Bool) (χ : Twice) (Y : Angular) (z : E) :=
  let t := P.heightTime b ‖z‖
  Y.H z * (-(2 * (F.u t * F.v t) * χ.f₁ t + F.f t * χ.f₂ t) / F.f t^3 +
    Y.κ * χ.f t / (P.R^2 * F.f t^2))

def edge (F : Factor P) (b : Bool) (ξ χ : ℝ → ℝ) (Y : Angular) (z y : E) :=
  √(P.conformal F b z * P.conformal F b y) *
    ((ξ (P.heightTime b ‖z‖) + ξ (P.heightTime b ‖y‖))/2) * (P.wave b χ Y z - P.wave b χ Y y)

variable {P}

theorem root_conformal (F : Factor P) (b : Bool) {z y : E} (hz : z ≠ 0) (hy : y ≠ 0) :
    √(P.conformal F b z * P.conformal F b y) = P.amp b F.u round z * P.amp b F.u round y := by
  have hR := P.radius_pos
  have hn := norm_pos_iff.mpr hz
  have hm := norm_pos_iff.mpr hy
  have hs {z : E} (hn : 0 < ‖z‖) : P.conformal F b z = (P.amp b F.u round z)^2 := by
    simp only [conformal, amp, round, mul_one, mul_pow, Factor.f]
    rw [sq_sqrt (by positivity)]
    ring
  have h0 (z : E) : 0 ≤ P.amp b F.u round z := by
    simp only [amp, round, mul_one]
    exact mul_nonneg (sqrt_nonneg _) (F.pos _).le
  rw [hs hn, hs hm, ← mul_pow, sqrt_sq (mul_nonneg (h0 _) (h0 _))]

theorem amp_cont (b : Bool) (U : Twice) (Y : Angular) : ContinuousOn (P.amp b U.f Y) {0}ᶜ :=
  (P.laplace_amp b U Y).1.continuousOn

theorem time_cont (b : Bool) : ContinuousOn (fun z : E => P.heightTime b ‖z‖) {0}ᶜ := by
  have hR := P.radius_pos
  have h : ContinuousOn (fun z : E => log (‖z‖/P.R)) {0}ᶜ :=
    (continuous_norm.div_const _).continuousOn.log fun z hz =>
      (div_pos (norm_pos_iff.mpr hz) hR).ne'
  unfold heightTime
  cases b
  · exact ((continuousOn_const (c := P.R)).mul h).congr fun z _ => by simp
  · exact ((continuousOn_const (c := P.period)).sub ((continuousOn_const (c := P.R)).mul h)).congr
      fun z _ => by simp

theorem wave_cont (b : Bool) {χ : ℝ → ℝ} (hχ : Continuous χ) (Y : Angular) :
    ContinuousOn (P.wave b χ Y) {0}ᶜ :=
  (hχ.comp_continuousOn (time_cont b)).mul Y.smooth.continuousOn

/-- The pointwise identity between the four amplitude Laplacians and the metric Laplacian. -/
theorem flux_identity (F : Factor P) (b : Bool) (ξ χ : Twice) (Y : Angular)
    (hξ : ∀ t, ξ.f₁ t * χ.f₁ t = 0) {z : E} (hz : z ≠ 0) :
    ξ.f (P.heightTime b ‖z‖) * P.conformal F b z^3 * P.source F b χ Y z =
      P.amp b F.u round z / 2 * (ξ.f (P.heightTime b ‖z‖) * P.wave b χ.f Y z *
          Laplacian.laplacian (P.amp b F.twice.f round) z -
        ξ.f (P.heightTime b ‖z‖) * Laplacian.laplacian (P.amp b (F.twice.mul χ).f Y) z +
        P.wave b χ.f Y z * Laplacian.laplacian (P.amp b (F.twice.mul ξ).f round) z -
        Laplacian.laplacian (P.amp b ((F.twice.mul ξ).mul χ).f Y) z) := by
  have hR := P.radius_pos
  have hn := norm_pos_iff.mpr hz
  rw [(P.laplace_amp b F.twice round).2 z hz, (P.laplace_amp b (F.twice.mul χ) Y).2 z hz,
    (P.laplace_amp b (F.twice.mul ξ) round).2 z hz,
    (P.laplace_amp b ((F.twice.mul ξ).mul χ) Y).2 z hz]
  simp only [Twice.mul, Factor.twice, round, wave, source, conformal, Factor.f, amp]
  generalize P.heightTime b ‖z‖ = t
  have hu := F.pos t
  have hsq : √(P.R/‖z‖)^2 = P.R/‖z‖ := sq_sqrt (by positivity)
  generalize √(P.R/‖z‖) = s at hsq ⊢
  have hx := hξ t
  have hc : (F.u t^2 * P.R/‖z‖)^3 * (Y.H z * (-(2 * (F.u t * F.v t) * χ.f₁ t +
      F.u t^2 * χ.f₂ t)/(F.u t^2)^3 + Y.κ * χ.f t/(P.R^2 * (F.u t^2)^2))) =
      s^2 * (Y.H z * (-(P.R^2 * (2 * (F.u t * F.v t) * χ.f₁ t + F.u t^2 * χ.f₂ t)) +
        Y.κ * F.u t^2 * χ.f t))/‖z‖^2 := by
    rw [hsq]; field_simp
  rw [mul_assoc (ξ.f t), hc]
  field_simp
  linear_combination (8 * P.R^2 * Y.H z * F.u t * s^2) * hx

/-- Consistency of the full row. The cutoff only varies where the test is constant in time. -/
theorem row_copy (F : Factor P) (b : Bool) (ξ χ : Twice) (Y : Angular)
    (hξ : ∀ t, ξ.f₁ t * χ.f₁ t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ z ∈ collar P.R (5*P.R),
      |(∑ k, (P.edge F b ξ.f χ.f Y z (z + h • axis k) + P.edge F b ξ.f χ.f Y z (z - h • axis k))) -
        h^2 * (ξ.f (P.heightTime b ‖z‖) * P.conformal F b z^3 * P.source F b χ Y z)| ≤ ε*h^2 := by
  have hR := P.radius_pos
  have hK : collar P.R (5*P.R) ⊆ {0}ᶜ := collar_ne hR
  let p := P.amp b F.twice.f round
  let φ₁ := P.amp b (F.twice.mul χ).f Y
  let φ₂ := P.amp b (F.twice.mul ξ).f round
  let φ₃ := P.amp b ((F.twice.mul ξ).mul χ).f Y
  obtain ⟨M₁,h1⟩ := (collar_compact P.R (5*P.R)).exists_bound_of_continuousOn
    ((amp_cont b F.twice round).mono hK)
  obtain ⟨M₂,h2⟩ := (collar_compact P.R (5*P.R)).exists_bound_of_continuousOn
    ((ξ.cont₀.comp_continuousOn (time_cont b)).mono hK)
  obtain ⟨M₃,h3⟩ := (collar_compact P.R (5*P.R)).exists_bound_of_continuousOn
    ((wave_cont b χ.cont₀ Y).mono hK)
  let M := 1 + |M₁| + |M₂| + |M₃|
  have hM : 1 ≤ M := by unfold M; linarith [abs_nonneg M₁, abs_nonneg M₂, abs_nonneg M₃]
  have hM0 : 0 < M := by linarith
  let η := ε/(2*M^3)
  have hη : 0 < η := by positivity
  obtain ⟨d0,hd0,l0⟩ := laplace_uniform (P.laplace_amp b F.twice round).1
    (r := P.R) (s := 5*P.R) hR hη
  obtain ⟨d1,hd1,l1⟩ := laplace_uniform (P.laplace_amp b (F.twice.mul χ) Y).1
    (r := P.R) (s := 5*P.R) hR hη
  obtain ⟨d2,hd2,l2⟩ := laplace_uniform (P.laplace_amp b (F.twice.mul ξ) round).1
    (r := P.R) (s := 5*P.R) hR hη
  obtain ⟨d3,hd3,l3⟩ := laplace_uniform (P.laplace_amp b ((F.twice.mul ξ).mul χ) Y).1
    (r := P.R) (s := 5*P.R) hR hη
  refine ⟨min (min (min d0 d1) (min d2 d3)) (P.R/2),
    lt_min (lt_min (lt_min hd0 hd1) (lt_min hd2 hd3)) (half_pos hR), fun h hh z hz => ?_⟩
  have h01 := hh.2
  simp only [lt_min_iff] at h01
  obtain ⟨⟨⟨k0,k1⟩,k2,k3⟩,kR⟩ := h01
  have hz0 : z ≠ 0 := hK hz
  have hp1 (k) : z + h • axis k ≠ 0 := collar_ne (half_pos hR)
    (collar_step hz (axis_norm k) (by rw [abs_of_pos hh.1]; exact kR.le))
  have hp2 (k) : z - h • axis k ≠ 0 := by
    have := collar_ne (half_pos hR) (collar_step (t := -h) hz (axis_norm k)
      (by rw [abs_neg, abs_of_pos hh.1]; exact kR.le))
    rwa [neg_smul, ← sub_eq_add_neg] at this
  let t := P.heightTime b ‖z‖
  let Ψ := P.wave b χ.f Y z
  have he {y : E} (hy : y ≠ 0) : P.edge F b ξ.f χ.f Y z y =
      p z / 2 * (ξ.f t * Ψ * p y - ξ.f t * φ₁ y + Ψ * φ₂ y - φ₃ y) := by
    rw [edge, root_conformal F b hz0 hy]
    simp only [p, φ₁, φ₂, φ₃, amp, Twice.mul, Factor.twice, wave, round, Ψ, t]
    ring
  have hz1 : ξ.f t * Ψ * p z - ξ.f t * φ₁ z + Ψ * φ₂ z - φ₃ z = 0 := by
    simp only [p, φ₁, φ₂, φ₃, amp, Twice.mul, Factor.twice, wave, round, Ψ, t]
    ring
  let S (φ : E → ℝ) := ∑ k, (φ (z + h • axis k) + φ (z - h • axis k) - 2 * φ z)
  have hsum : (∑ k, (P.edge F b ξ.f χ.f Y z (z + h • axis k) +
      P.edge F b ξ.f χ.f Y z (z - h • axis k))) =
      p z / 2 * (ξ.f t * Ψ * S p - ξ.f t * S φ₁ + Ψ * S φ₂ - S φ₃) := by
    simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he (hp1 k), he (hp2 k)]
    linear_combination (p z) * hz1
  have a0 := l0 h ⟨hh.1,k0⟩ z hz
  have a1 := l1 h ⟨hh.1,k1⟩ z hz
  have a2 := l2 h ⟨hh.1,k2⟩ z hz
  have a3 := l3 h ⟨hh.1,k3⟩ z hz
  have hflux : ξ.f t * P.conformal F b z^3 * P.source F b χ Y z =
      p z / 2 * (ξ.f t * Ψ * Laplacian.laplacian p z - ξ.f t * Laplacian.laplacian φ₁ z +
        Ψ * Laplacian.laplacian φ₂ z - Laplacian.laplacian φ₃ z) :=
    flux_identity F b ξ χ Y hξ hz0
  rw [hsum, hflux]
  have m1 : |p z| ≤ M := (h1 z hz).trans (by
    unfold M; linarith [le_abs_self M₁, abs_nonneg M₂, abs_nonneg M₃])
  have m2 : |ξ.f t| ≤ M := (h2 z hz).trans (by
    unfold M; linarith [le_abs_self M₂, abs_nonneg M₁, abs_nonneg M₃])
  have m3 : |Ψ| ≤ M := (h3 z hz).trans (by
    unfold M; linarith [le_abs_self M₃, abs_nonneg M₂, abs_nonneg M₁])
  have hsplit : p z / 2 * (ξ.f t * Ψ * S p - ξ.f t * S φ₁ + Ψ * S φ₂ - S φ₃) -
      h^2 * (p z / 2 * (ξ.f t * Ψ * Laplacian.laplacian p z - ξ.f t * Laplacian.laplacian φ₁ z +
        Ψ * Laplacian.laplacian φ₂ z - Laplacian.laplacian φ₃ z)) =
      p z / 2 * (ξ.f t * Ψ * (S p - h^2 * Laplacian.laplacian p z) -
        ξ.f t * (S φ₁ - h^2 * Laplacian.laplacian φ₁ z) +
        Ψ * (S φ₂ - h^2 * Laplacian.laplacian φ₂ z) -
        (S φ₃ - h^2 * Laplacian.laplacian φ₃ z)) := by ring
  rw [hsplit, abs_mul]
  have he0 : 0 ≤ η*h^2 := by positivity
  have t0 : |ξ.f t * Ψ * (S p - h^2 * Laplacian.laplacian p z)| ≤ M^2 * (η*h^2) := by
    rw [abs_mul, abs_mul, pow_two M]
    exact mul_le_mul (mul_le_mul m2 m3 (abs_nonneg _) hM0.le) a0 (abs_nonneg _) (by positivity)
  have t1 : |ξ.f t * (S φ₁ - h^2 * Laplacian.laplacian φ₁ z)| ≤ M^2 * (η*h^2) := by
    rw [abs_mul]
    refine (mul_le_mul m2 a1 (abs_nonneg _) hM0.le).trans (mul_le_mul_of_nonneg_right ?_ he0)
    nlinarith
  have t2 : |Ψ * (S φ₂ - h^2 * Laplacian.laplacian φ₂ z)| ≤ M^2 * (η*h^2) := by
    rw [abs_mul]
    refine (mul_le_mul m3 a2 (abs_nonneg _) hM0.le).trans (mul_le_mul_of_nonneg_right ?_ he0)
    nlinarith
  have t3 : |S φ₃ - h^2 * Laplacian.laplacian φ₃ z| ≤ M^2 * (η*h^2) :=
    a3.trans (le_mul_of_one_le_left he0 (one_le_pow₀ hM))
  have hhalf : |p z / 2| ≤ M/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have hall : |ξ.f t * Ψ * (S p - h^2 * Laplacian.laplacian p z) -
        ξ.f t * (S φ₁ - h^2 * Laplacian.laplacian φ₁ z) +
        Ψ * (S φ₂ - h^2 * Laplacian.laplacian φ₂ z) -
        (S φ₃ - h^2 * Laplacian.laplacian φ₃ z)| ≤ 4*(M^2 * (η*h^2)) := by
    rw [abs_le] at t0 t1 t2 t3 ⊢
    constructor <;> linarith [t0.1,t0.2,t1.1,t1.2,t2.1,t2.2,t3.1,t3.2]
  refine (mul_le_mul hhalf hall (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  unfold η
  field_simp
  ring

theorem row_uniform (F : Factor P) (ξ χ : Twice) (Y : Angular)
    (hξ : ∀ t, ξ.f₁ t * χ.f₁ t = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ b, ∀ z ∈ collar P.R (5*P.R),
      |(∑ k, (P.edge F b ξ.f χ.f Y z (z + h • axis k) + P.edge F b ξ.f χ.f Y z (z - h • axis k))) -
        h^2 * (ξ.f (P.heightTime b ‖z‖) * P.conformal F b z^3 * P.source F b χ Y z)| ≤ ε*h^2 := by
  obtain ⟨d,hd,h1⟩ := row_copy F false ξ χ Y hξ hε
  obtain ⟨d',hd',h2⟩ := row_copy F true ξ χ Y hξ hε
  refine ⟨min d d', lt_min hd hd', fun h hh b => ?_⟩
  cases b
  · exact h1 h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  · exact h2 h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩

end Ordered.Charts.Physical
end
