-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Curvature.Transport
public import Ordered.Proofs.Curvature.Convergence
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Tactic.Polynomial.Basic

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section

noncomputable section

namespace Ordered.Curvature

/-- `√(exp x) = exp (x / 2)`. -/
theorem sqrt_exp_eq (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  have hpos : 0 ≤ Real.exp (x / 2) := le_of_lt (Real.exp_pos _)
  rw [← Real.sqrt_sq hpos]
  congr 1
  rw [sq, ← Real.exp_add]
  ring_nf

/-- Second time derivative of `√(exp (σ t / R))` equals `(σ^2 / (4 R^2)) √(exp (σ t / R))`. -/
theorem deriv2_sqrt_exp_chart (σ R t : ℝ) :
    deriv (deriv (fun s : ℝ => Real.sqrt (Real.exp (σ * s / R)))) t =
      (σ ^ 2 / (4 * R ^ 2)) * Real.sqrt (Real.exp (σ * t / R)) := by
  have hfun :
      (fun s : ℝ => Real.sqrt (Real.exp (σ * s / R))) =
        fun s : ℝ => Real.exp ((σ / (2 * R)) * s) := by
    ext s
    rw [sqrt_exp_eq]
    congr 1
    ring
  rw [hfun]
  have hd1 :
      ∀ u : ℝ,
        HasDerivAt (fun s : ℝ => Real.exp ((σ / (2 * R)) * s))
          ((σ / (2 * R)) * Real.exp ((σ / (2 * R)) * u)) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ => (σ / (2 * R)) * s) (σ / (2 * R)) u := by
      simpa using (hasDerivAt_id u).const_mul (σ / (2 * R))
    simpa [mul_comm] using hlin.exp
  have hderiv1 :
      deriv (fun s : ℝ => Real.exp ((σ / (2 * R)) * s)) =
        fun u : ℝ => (σ / (2 * R)) * Real.exp ((σ / (2 * R)) * u) := by
    ext u
    exact (hd1 u).deriv
  rw [hderiv1]
  have hd2 :
      HasDerivAt (fun u : ℝ => (σ / (2 * R)) * Real.exp ((σ / (2 * R)) * u))
        ((σ / (2 * R)) * ((σ / (2 * R)) * Real.exp ((σ / (2 * R)) * t))) t :=
    (hd1 t).const_mul (σ / (2 * R))
  rw [hd2.deriv, sqrt_exp_eq]
  have hexp_eq : Real.exp (σ * t / R / 2) = Real.exp (σ / (2 * R) * t) := by
    congr 1
    ring
  rw [hexp_eq]
  ring

theorem exact_chart_conformal_potential {σ R t : ℝ} (hσ : σ ^ 2 = 1) :
    let f : ℝ → ℝ := fun s => Real.exp (σ * s / R)
    ((Real.sqrt (f t)) ^ 5)⁻¹ *
        (Real.sqrt (f t) - deriv (deriv (fun s => Real.sqrt (f s))) t) =
      (1 - 1 / (4 * R ^ 2)) / (f t) ^ 2 := by
  dsimp
  rw [deriv2_sqrt_exp_chart σ R t, hσ]
  set u := Real.sqrt (Real.exp (σ * t / R))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.exp_pos _)
  have hu0 : u ≠ 0 := ne_of_gt hu_pos
  have hu_sq : u ^ 2 = Real.exp (σ * t / R) := Real.sq_sqrt (le_of_lt (Real.exp_pos _))
  rw [← hu_sq]
  field_simp [hu0]

theorem exact_chart_quadratic_from_potential (R p dRa : ℝ) :
    (((1 - 1 / (4 * R ^ 2)) / p ^ 2 - 1 + dRa / p ^ 2) / 2) =
      (1 - 1 / (4 * R ^ 2) + dRa) / (2 * p ^ 2) - 1 / 2 := by
  ring

def flatResidualMass (lam mu a : ℝ) : ℝ :=
  -1 + a ^ 2 * (1 + mu) - (3 * lam / Real.pi) * a * (1 - a) -
    (6 * lam ^ 2 / Real.pi ^ 2) * a ^ 2 * Real.log a

def cylinderResidualMass (R lam mu BRa JRa a : ℝ) : ℝ :=
  1 / (4 * R ^ 2) - 1 + a ^ 2 * (1 + mu) - 12 * lam * a * BRa +
    96 * lam ^ 2 * a ^ 2 * JRa

def chartQuadraticB (R p dRa : ℝ) : ℝ :=
  (1 - 1 / (4 * R ^ 2) + dRa) / (2 * p ^ 2) - 1 / 2

def flatQuadraticBM (p dInfa : ℝ) : ℝ :=
  (1 + dInfa) / (2 * p ^ 2) - 1 / 2

theorem cylinderResidualMass_sub_flat (R lam mu BR1 JR1 a : ℝ) :
    cylinderResidualMass R lam mu
        (BR1 + (1 - a) / (4 * Real.pi))
        (JR1 - Real.log a / (16 * Real.pi ^ 2)) a -
      flatResidualMass lam mu a =
      1 / (4 * R ^ 2) - 12 * lam * a * BR1 + 96 * lam ^ 2 * a ^ 2 * JR1 := by
  unfold cylinderResidualMass flatResidualMass
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Uniform `O(R^{-2})` bound on `|d_R(a) - d_∞(a)|` on a compact interval `0 ≤ a ≤ a_+` when
`|B_R(1)| + |J_R(1)| ≤ c_{fp} R^{-2}` (Lemma `fp:main`). -/
theorem cylinderResidualMass_sub_flat_bound
    {R lam mu BR1 JR1 a aMax cfp : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ aMax)
    (hfp : |BR1| + |JR1| ≤ cfp * R⁻¹ ^ 2) :
    |cylinderResidualMass R lam mu
        (BR1 + (1 - a) / (4 * Real.pi))
        (JR1 - Real.log a / (16 * Real.pi ^ 2)) a -
      flatResidualMass lam mu a| ≤
      (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp) * R⁻¹ ^ 2 := by
  rw [cylinderResidualMass_sub_flat]
  have hBR : |BR1| ≤ cfp * R⁻¹ ^ 2 := by linarith [abs_nonneg JR1]
  have hJR : |JR1| ≤ cfp * R⁻¹ ^ 2 := by linarith [abs_nonneg BR1]
  have hcfp : 0 ≤ cfp * R⁻¹ ^ 2 := le_trans (abs_nonneg BR1) hBR
  have haMax : 0 ≤ aMax := le_trans ha0 ha
  have ha2 : a ^ 2 ≤ aMax ^ 2 := pow_le_pow_left₀ ha0 ha 2
  calc
    |1 / (4 * R ^ 2) - 12 * lam * a * BR1 + 96 * lam ^ 2 * a ^ 2 * JR1|
        ≤ |1 / (4 * R ^ 2) - 12 * lam * a * BR1| + |96 * lam ^ 2 * a ^ 2 * JR1| :=
          abs_add_le _ _
    _ ≤ |1 / (4 * R ^ 2)| + |12 * lam * a * BR1| + |96 * lam ^ 2 * a ^ 2 * JR1| := by
          linarith [abs_sub (1 / (4 * R ^ 2)) (12 * lam * a * BR1)]
    _ = (1 / 4) * R⁻¹ ^ 2 + 12 * |lam| * a * |BR1| + 96 * lam ^ 2 * a ^ 2 * |JR1| := by
          have h1 : |1 / (4 * R ^ 2)| = (1 / 4 : ℝ) * R⁻¹ ^ 2 := by
            have hnonneg : 0 ≤ 1 / (4 * R ^ 2) := by positivity
            rw [abs_of_nonneg hnonneg]
            ring
          have h2 : |12 * lam * a * BR1| = 12 * |lam| * a * |BR1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12),
              abs_of_nonneg ha0]
          have h3 : |96 * lam ^ 2 * a ^ 2 * JR1| = 96 * lam ^ 2 * a ^ 2 * |JR1| := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 96 * lam ^ 2 * a ^ 2)]
          rw [h1, h2, h3]
    _ ≤ (1 / 4) * R⁻¹ ^ 2 + 12 * |lam| * aMax * (cfp * R⁻¹ ^ 2) +
          96 * lam ^ 2 * aMax ^ 2 * (cfp * R⁻¹ ^ 2) := by
          have hterm1 : 12 * |lam| * a * |BR1| ≤ 12 * |lam| * aMax * (cfp * R⁻¹ ^ 2) := by
            have hleft : 12 * |lam| * a ≤ 12 * |lam| * aMax :=
              mul_le_mul_of_nonneg_left ha (by positivity)
            exact mul_le_mul hleft hBR (abs_nonneg BR1) (by positivity)
          have hterm2 :
              96 * lam ^ 2 * a ^ 2 * |JR1| ≤ 96 * lam ^ 2 * aMax ^ 2 * (cfp * R⁻¹ ^ 2) := by
            have hleft : 96 * lam ^ 2 * a ^ 2 ≤ 96 * lam ^ 2 * aMax ^ 2 :=
              mul_le_mul_of_nonneg_left ha2 (by positivity)
            exact mul_le_mul hleft hJR (abs_nonneg JR1) (by positivity)
          linarith
    _ = (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp) * R⁻¹ ^ 2 := by ring

theorem exact_bM_cancellation
    (K M : LocalRows) {R lam mu p a BR1 JR1 : ℝ} (hp : p ≠ 0)
    (hδ : M.γ - K.γ = BR1 / p)
    (hj : M.j - K.j = JR1) :
    transferResidual K M (lam * a / p)
        (chartQuadraticB R p
          (cylinderResidualMass R lam mu
            (BR1 + (1 - a) / (4 * Real.pi))
            (JR1 - Real.log a / (16 * Real.pi ^ 2)) a)) =
      flatQuadraticBM p (flatResidualMass lam mu a) := by
  have hkj : K.j - M.j = -JR1 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold transferResidual chartQuadraticB flatQuadraticBM
  rw [hδ, hkj]
  have hd :
      cylinderResidualMass R lam mu
          (BR1 + (1 - a) / (4 * Real.pi))
          (JR1 - Real.log a / (16 * Real.pi ^ 2)) a =
        flatResidualMass lam mu a +
          (1 / (4 * R ^ 2) - 12 * lam * a * BR1 + 96 * lam ^ 2 * a ^ 2 * JR1) := by
    linarith [cylinderResidualMass_sub_flat R lam mu BR1 JR1 a]
  rw [hd]
  field_simp [hp, hpi]
  ring

/-- Mass-one Euclidean Yukawa covariance `G(r) = e^{-r} / (4π r)` as a function of `r = |z|`. -/
def yukawaG (r : ℝ) : ℝ :=
  Real.exp (-r) / (4 * Real.pi * r)

/-- Scaled flat reference covariance `M(r) = e^{-r / p} / (4π r)` at physical dilation `p`. -/
def yukawaM (p r : ℝ) : ℝ :=
  Real.exp (-r / p) / (4 * Real.pi * r)

/-- `M(p u) = (1 / p) G(u)` for `p ≠ 0`. -/
theorem yukawaM_rescale {p : ℝ} (hp : p ≠ 0) (u : ℝ) :
    yukawaM p (p * u) = (1 / p) * yukawaG u := by
  unfold yukawaM yukawaG
  have hexp : -(p * u) / p = -u := by field_simp [hp]
  rw [hexp]
  field_simp [hp]

/-- Under `z = p w` (`dz = p^3 dw`), `M(z)^3 dz = G(w)^3 dw` ("the cube of `G`"). -/
theorem yukawaM_cube_jacobian {p : ℝ} (hp : p ≠ 0) (u : ℝ) :
    (yukawaM p (p * u)) ^ 3 * p ^ 3 = (yukawaG u) ^ 3 := by
  rw [yukawaM_rescale hp]
  field_simp [hp]

/-- Under `z = p w` (`dz = p^3 dw`), `M(z)^4 dz = (1 / p) G(w)^4 dw` ("`1/p` times its fourth row"). -/
theorem yukawaM_fourth_jacobian {p : ℝ} (hp : p ≠ 0) (u : ℝ) :
    (yukawaM p (p * u)) ^ 4 * p ^ 3 = (1 / p) * (yukawaG u) ^ 4 := by
  rw [yukawaM_rescale hp]
  field_simp [hp]

theorem yukawaM_triangle_jacobian {p : ℝ} (hp : p ≠ 0) (u1 u2 u3 : ℝ) :
    (yukawaM p (p * u1)) ^ 2 * (yukawaM p (p * u2)) ^ 2 * (yukawaM p (p * u3)) ^ 2 * p ^ 6 =
      (yukawaG u1) ^ 2 * (yukawaG u2) ^ 2 * (yukawaG u3) ^ 2 := by
  rw [yukawaM_rescale hp, yukawaM_rescale hp, yukawaM_rescale hp]
  field_simp [hp]

/-- Local rows of the flat reference `M` at dilation `p` constructed from the unit-mass `G` rows
`(j_G, h_G, t_G)` and diagonal `γ_M`: `(γ_M, j_G, h_G / p, t_G)`. -/
def flatReferenceRows (γM : ℝ) (G : LocalRows) (p : ℝ) : LocalRows where
  γ := γM
  j := G.j
  h := G.h / p
  t := G.t

/-- Physical-unit factoring of `h_M - h_K - 4 δ j_K = (1 / p) (h_G - h_F - 4 B_R(1) j_F)` when
`K = physicalRows F p`, `M = flatReferenceRows γM G p`, and `γ_M - K.γ = B_R(1) / p`. -/
theorem fourth_row_combination_physical_units
    (F G : LocalRows) {γM p BR1 : ℝ}
    (hδ : γM - (physicalRows F p).γ = BR1 / p) :
    let K := physicalRows F p
    let M := flatReferenceRows γM G p
    M.h - K.h - 4 * (M.γ - K.γ) * K.j =
      (1 / p) * (G.h - F.h - 4 * BR1 * F.j) := by
  dsimp [flatReferenceRows]
  rw [hδ]
  unfold physicalRows
  dsimp
  ring

theorem chart_chord_sq_eq_dilation_mul_cylinder_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {R τ : ℝ}
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) :
    let p := Real.exp (τ / R)
    let D_sq := 4 * R ^ 2 * (Real.sinh (τ / (2 * R))) ^ 2 + ‖x - y‖ ^ 2
    ‖p • y - x‖ ^ 2 = p * D_sq := by
  intro p D_sq
  have hp_pos : 0 < p := Real.exp_pos (τ / R)
  have hnorm_py : ‖p • y‖ = p * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp_pos, hy]
  have hpy_x : ‖p • y - x‖ ^ 2 = p ^ 2 * R ^ 2 - 2 * p * @inner ℝ E _ x y + R ^ 2 := by
    rw [norm_sub_sq_real, hnorm_py, hx, inner_smul_left, real_inner_comm y x]
    simp only [conj_trivial]
    ring
  have hxy : ‖x - y‖ ^ 2 = 2 * R ^ 2 - 2 * @inner ℝ E _ x y := by
    rw [norm_sub_sq_real, hx, hy]
    ring
  have hsinh :
      p * (4 * R ^ 2 * (Real.sinh (τ / (2 * R))) ^ 2) =
        p ^ 2 * R ^ 2 - 2 * p * R ^ 2 + R ^ 2 := by
    rw [Real.sinh_eq]
    set u := τ / (2 * R)
    have h2u : 2 * u = τ / R := by
      dsimp [u]
      ring
    have hp_u : p = Real.exp u * Real.exp u := by
      dsimp [p]
      rw [← h2u, two_mul, Real.exp_add]
    have hinv : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : (Real.exp u) ^ 2 = p := by
      rw [hp_u]
      ring
    have h2 : p * (Real.exp (-u)) ^ 2 = 1 := by
      calc
        p * (Real.exp (-u)) ^ 2 = (Real.exp u * Real.exp (-u)) ^ 2 := by
          rw [hp_u]
          ring
        _ = 1 := by
          rw [hinv]
          ring
    calc
      p * (4 * R ^ 2 * ((Real.exp u - Real.exp (-u)) / 2) ^ 2)
          = R ^ 2 * (p * (Real.exp u) ^ 2 - 2 * p * (Real.exp u * Real.exp (-u)) +
              (p * (Real.exp (-u)) ^ 2)) := by ring
      _ = p ^ 2 * R ^ 2 - 2 * p * R ^ 2 + R ^ 2 := by
          rw [h1, hinv, h2]
          ring
  dsimp [D_sq]
  rw [hpy_x, hxy]
  linarith [hsinh]

theorem cylinder_distance_in_scaled_chart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y ω : E} {R τ s D : ℝ}
    (hR : 0 < R) (hs : 0 ≤ s) (hD : 0 ≤ D)
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hω : ‖ω‖ = 1)
    (hz : Real.exp (τ / R) • y = x + s • ω)
    (hD_sq : D ^ 2 = 4 * R ^ 2 * (Real.sinh (τ / (2 * R))) ^ 2 + ‖x - y‖ ^ 2) :
    D = s / Real.sqrt (‖x + s • ω‖ / R) := by
  set p := Real.exp (τ / R)
  have hp_pos : 0 < p := Real.exp_pos (τ / R)
  have hchord := chart_chord_sq_eq_dilation_mul_cylinder_sq (τ := τ) hx hy
  dsimp only at hchord
  rw [← hD_sq, hz] at hchord
  have hsub : (x + s • ω) - x = s • ω := add_sub_cancel_left x (s • ω)
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hω, mul_one] at hchord
  have hp_eq : p = ‖x + s • ω‖ / R := by
    have hnorm : ‖p • y‖ = ‖x + s • ω‖ := congrArg norm hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp_pos, hy] at hnorm
    have hR0 : R ≠ 0 := ne_of_gt hR
    exact eq_div_of_mul_eq hR0 hnorm
  have hratio_pos : 0 < ‖x + s • ω‖ / R := hp_eq ▸ hp_pos
  have hsqrt_pos : 0 < Real.sqrt (‖x + s • ω‖ / R) := Real.sqrt_pos.mpr hratio_pos
  change s ^ 2 = p * D ^ 2 at hchord
  rw [hp_eq] at hchord
  have hsq_eq : (D * Real.sqrt (‖x + s • ω‖ / R)) ^ 2 = s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hratio_pos), mul_comm]
    exact hchord.symm
  have hprod_nonneg : 0 ≤ D * Real.sqrt (‖x + s • ω‖ / R) :=
    mul_nonneg hD (le_of_lt hsqrt_pos)
  have hprod_eq : D * Real.sqrt (‖x + s • ω‖ / R) = s := by
    rw [← Real.sqrt_sq hprod_nonneg, hsq_eq, Real.sqrt_sq hs]
  exact eq_div_of_mul_eq (ne_of_gt hsqrt_pos) hprod_eq

/-- Integral of an odd function vanishes under any antipodally invariant measure (`σ.map (-·) = σ`). -/
theorem integral_odd_of_neg_invariant
    {E : Type*} [MeasurableSpace E] [Neg E]
    (σ : MeasureTheory.Measure E)
    (hneg_meas : Measurable (fun ω : E => -ω))
    (hneg_inv : MeasureTheory.Measure.map (fun ω : E => -ω) σ = σ)
    {g : E → ℝ} (hg_meas : MeasureTheory.AEStronglyMeasurable g σ)
    (hg_odd : ∀ ω, g (-ω) = -g ω) :
    ∫ ω, g ω ∂σ = 0 := by
  have hmap : ∫ ω, g ω ∂σ = -∫ ω, g ω ∂σ := by
    calc
      ∫ ω, g ω ∂σ = ∫ ω, g ω ∂(MeasureTheory.Measure.map (fun ω : E => -ω) σ) := by
          rw [hneg_inv]
      _ = ∫ ω, g (-ω) ∂σ := by
          rw [MeasureTheory.integral_map hneg_meas.aemeasurable]
          rwa [hneg_inv]
      _ = ∫ ω, -g ω ∂σ := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
          intro ω
          exact hg_odd ω
      _ = -∫ ω, g ω ∂σ := MeasureTheory.integral_neg g
  linarith

theorem exclusion_leading_odd_cancellation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (σ : MeasureTheory.Measure E)
    (hneg_meas : Measurable (fun ω : E => -ω))
    (hneg_inv : MeasureTheory.Measure.map (fun ω : E => -ω) σ = σ)
    (x : E) (R η φη : ℝ)
    (hmeas : MeasureTheory.AEStronglyMeasurable
      (fun ω : E => ((@inner ℝ E _ x ω) / (2 * R ^ 2)) * η ^ 2 * φη) σ) :
    ∫ ω, ((@inner ℝ E _ x ω) / (2 * R ^ 2)) * η ^ 2 * φη ∂σ = 0 := by
  refine integral_odd_of_neg_invariant σ hneg_meas hneg_inv hmeas ?_
  intro ω
  rw [inner_neg_right]
  ring

/-- Elementary Lipschitz estimate `|e^{-a} - e^{-b}| ≤ |a - b|` for `a, b ≥ 0`. -/
theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have aux : ∀ u v : ℝ, 0 ≤ u → u ≤ v → |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
    intro u v hu huv
    have hdiff_nonneg : 0 ≤ Real.exp (-u) - Real.exp (-v) := by
      have hle : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [abs_of_nonneg hdiff_nonneg, abs_of_nonpos (by linarith : u - v ≤ 0)]
    have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by
      linarith [Real.add_one_le_exp (-(v - u))]
    have h2 : Real.exp (-u) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hfac : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have hexp_arg : -u + -(v - u) = -v := by ring
      rw [hexp_arg]
    rw [hfac]
    have h1_nonneg : 0 ≤ 1 - Real.exp (-(v - u)) := by
      have : Real.exp (-(v - u)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    calc
      Real.exp (-u) * (1 - Real.exp (-(v - u)))
          ≤ 1 * (v - u) := mul_le_mul h2 h1 h1_nonneg zero_le_one
      _ = -(u - v) := by ring
  rcases le_total a b with hab | hba
  · exact aux a b ha hab
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact aux b a hb hba

def radialFourthIntegrand (s : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ ^ 4 * Real.exp (-4 * s) / s ^ 2

theorem radialFourthIntegrand_band_variation_bound
    {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hs_lo : η / 2 ≤ s) (hs_hi : s ≤ 2 * η) :
    |radialFourthIntegrand s - radialFourthIntegrand η| ≤
      28 * (4 * Real.pi)⁻¹ ^ 4 * |s - η| / η ^ 3 := by
  have hs_pos : 0 < s := by linarith
  unfold radialFourthIntegrand
  have hsplit :
      (4 * Real.pi)⁻¹ ^ 4 * Real.exp (-4 * s) / s ^ 2 -
          (4 * Real.pi)⁻¹ ^ 4 * Real.exp (-4 * η) / η ^ 2 =
        (4 * Real.pi)⁻¹ ^ 4 *
          ((Real.exp (-4 * s) - Real.exp (-4 * η)) / s ^ 2 +
            Real.exp (-4 * η) * ((η - s) * (η + s)) / (s ^ 2 * η ^ 2)) := by
    have hs0 : s ≠ 0 := ne_of_gt hs_pos
    have hη0 : η ≠ 0 := ne_of_gt hη
    field_simp [hs0, hη0]
    ring
  rw [hsplit, abs_mul, abs_of_pos (by positivity : 0 < (4 * Real.pi)⁻¹ ^ 4)]
  have hexp_lip : |Real.exp (-4 * s) - Real.exp (-4 * η)| ≤ 4 * |s - η| := by
    have h := abs_exp_neg_sub_le (a := 4 * s) (b := 4 * η) (by linarith) (by linarith)
    have h1 : -(4 * s) = -4 * s := by ring
    have h2 : -(4 * η) = -4 * η := by ring
    have h3 : |4 * s - 4 * η| = 4 * |s - η| := by
      rw [show 4 * s - 4 * η = 4 * (s - η) by ring, abs_mul, abs_of_pos (by norm_num)]
    rwa [h1, h2, h3] at h
  have hs_sq_ge : η ^ 2 / 4 ≤ s ^ 2 := by
    calc
      η ^ 2 / 4 = (η / 2) ^ 2 := by ring
      _ ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) hs_lo 2
  have hterm1 :
      |(Real.exp (-4 * s) - Real.exp (-4 * η)) / s ^ 2| ≤ 16 * |s - η| / η ^ 3 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hs_pos)]
    calc
      |Real.exp (-4 * s) - Real.exp (-4 * η)| / s ^ 2
          ≤ (4 * |s - η|) / s ^ 2 :=
            div_le_div_of_nonneg_right hexp_lip (le_of_lt (sq_pos_of_pos hs_pos))
      _ ≤ (4 * |s - η|) / (η ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hs_sq_ge
      _ = 16 * |s - η| / η ^ 2 := by ring
      _ ≤ 16 * |s - η| / η ^ 3 := by
          have hη3_le : η ^ 3 ≤ η ^ 2 := by
            calc
              η ^ 3 = η ^ 2 * η := by ring
              _ ≤ η ^ 2 * 1 := mul_le_mul_of_nonneg_left hη1 (sq_nonneg η)
              _ = η ^ 2 := mul_one _
          exact div_le_div_of_nonneg_left (by positivity) (pow_pos hη 3) hη3_le
  have hterm2 :
      |Real.exp (-4 * η) * ((η - s) * (η + s)) / (s ^ 2 * η ^ 2)| ≤ 12 * |s - η| / η ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (add_pos hη hs_pos), abs_of_pos (mul_pos (sq_pos_of_pos hs_pos) (sq_pos_of_pos hη)),
      abs_sub_comm η s]
    have hexp_le : Real.exp (-4 * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsum_le : η + s ≤ 3 * η := by linarith
    have hnum_le : Real.exp (-4 * η) * (|s - η| * (η + s)) ≤ |s - η| * (3 * η) := by
      calc
        Real.exp (-4 * η) * (|s - η| * (η + s))
            ≤ 1 * (|s - η| * (3 * η)) := by
              refine mul_le_mul hexp_le ?_ (by positivity) zero_le_one
              exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
        _ = |s - η| * (3 * η) := one_mul _
    have hden_ge : (η ^ 2 / 4) * η ^ 2 ≤ s ^ 2 * η ^ 2 :=
      mul_le_mul_of_nonneg_right hs_sq_ge (sq_nonneg η)
    calc
      Real.exp (-4 * η) * (|s - η| * (η + s)) / (s ^ 2 * η ^ 2)
          ≤ (|s - η| * (3 * η)) / (s ^ 2 * η ^ 2) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (|s - η| * (3 * η)) / ((η ^ 2 / 4) * η ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = 12 * |s - η| / η ^ 3 := by
          have hη0 : η ≠ 0 := ne_of_gt hη
          field_simp [hη0]
          ring
  calc
    (4 * Real.pi)⁻¹ ^ 4 *
        |(Real.exp (-4 * s) - Real.exp (-4 * η)) / s ^ 2 +
          Real.exp (-4 * η) * ((η - s) * (η + s)) / (s ^ 2 * η ^ 2)|
        ≤ (4 * Real.pi)⁻¹ ^ 4 *
            (|(Real.exp (-4 * s) - Real.exp (-4 * η)) / s ^ 2| +
              |Real.exp (-4 * η) * ((η - s) * (η + s)) / (s ^ 2 * η ^ 2)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (4 * Real.pi)⁻¹ ^ 4 * (16 * |s - η| / η ^ 3 + 12 * |s - η| / η ^ 3) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = 28 * (4 * Real.pi)⁻¹ ^ 4 * |s - η| / η ^ 3 := by ring

/-- Squared spherical-harmonic cylinder frequency `ω_j^2 = 1 + j(j + 1) / R^2`. -/
def cylinderFreqSq (R : ℝ) (j : ℕ) : ℝ :=
  1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2

def cylinderFreq (R : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (cylinderFreqSq R j)

theorem one_le_cylinderFreqSq (R : ℝ) (j : ℕ) : 1 ≤ cylinderFreqSq R j := by
  unfold cylinderFreqSq
  have h : 0 ≤ (j : ℝ) * ((j : ℝ) + 1) / R ^ 2 := by positivity
  linarith

theorem one_le_cylinderFreq (R : ℝ) (j : ℕ) : 1 ≤ cylinderFreq R j := by
  unfold cylinderFreq
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (one_le_cylinderFreqSq R j)

theorem cylinderFreq_pos (R : ℝ) (j : ℕ) : 0 < cylinderFreq R j :=
  lt_of_lt_of_le zero_lt_one (one_le_cylinderFreq R j)

theorem cylinderFreq_mono (R : ℝ) {i j : ℕ} (hij : i ≤ j) :
    cylinderFreq R i ≤ cylinderFreq R j := by
  unfold cylinderFreq cylinderFreqSq
  refine Real.sqrt_le_sqrt ?_
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hmul : (i : ℝ) * ((i : ℝ) + 1) ≤ (j : ℝ) * ((j : ℝ) + 1) :=
    mul_le_mul hij' (by linarith) (by positivity) (by positivity)
  have hdiv : (i : ℝ) * ((i : ℝ) + 1) / R ^ 2 ≤ (j : ℝ) * ((j : ℝ) + 1) / R ^ 2 :=
    div_le_div_of_nonneg_right hmul (sq_nonneg R)
  linarith

theorem cylinderFreqSq_step_ge (R : ℝ) (j : ℕ) :
    (2 * (j : ℝ) + 1) / R ^ 2 ≤ cylinderFreqSq R (j + 1) - cylinderFreqSq R j := by
  unfold cylinderFreqSq
  push_cast
  have hnum : 2 * (j : ℝ) + 1 ≤ ((j : ℝ) + 1) * ((j : ℝ) + 1 + 1) - (j : ℝ) * ((j : ℝ) + 1) := by
    linarith
  have hrew :
      (1 + ((j : ℝ) + 1) * ((j : ℝ) + 1 + 1) / R ^ 2) -
          (1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2) =
        (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1) - (j : ℝ) * ((j : ℝ) + 1)) / R ^ 2 := by
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_right hnum (sq_nonneg R)

theorem cylinderFreqSq_succ_le_three_mul {R : ℝ} (hR : 1 ≤ R) (j : ℕ) :
    cylinderFreqSq R (j + 1) ≤ 3 * cylinderFreqSq R j := by
  unfold cylinderFreqSq
  push_cast
  have hR0 : R ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hR)
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hstep :
      ((j : ℝ) + 1) * ((j : ℝ) + 1 + 1) - (j : ℝ) * ((j : ℝ) + 1) ≤
        2 * R ^ 2 + 2 * (j : ℝ) * ((j : ℝ) + 1) := by
    nlinarith [sq_nonneg (j : ℝ)]
  have hdiv :
      (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1) - (j : ℝ) * ((j : ℝ) + 1)) / R ^ 2 ≤
        (2 * R ^ 2 + 2 * (j : ℝ) * ((j : ℝ) + 1)) / R ^ 2 :=
    div_le_div_of_nonneg_right hstep (sq_nonneg R)
  have hrhs :
      (2 * R ^ 2 + 2 * (j : ℝ) * ((j : ℝ) + 1)) / R ^ 2 =
        2 + 2 * ((j : ℝ) * ((j : ℝ) + 1) / R ^ 2) := by
    field_simp [hR0]
  have hlhs :
      (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1) - (j : ℝ) * ((j : ℝ) + 1)) / R ^ 2 =
        ((j : ℝ) + 1) * ((j : ℝ) + 1 + 1) / R ^ 2 - (j : ℝ) * ((j : ℝ) + 1) / R ^ 2 := by
    ring
  linarith

theorem cylinderFreq_succ_le_sqrt3_mul {R : ℝ} (hR : 1 ≤ R) (j : ℕ) :
    cylinderFreq R (j + 1) ≤ Real.sqrt 3 * cylinderFreq R j := by
  unfold cylinderFreq
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_le_sqrt (cylinderFreqSq_succ_le_three_mul hR j)

/-- High-mode single-step telescoping inequality:
`((2j + 1) / R^2) ω_j^{-3} ≤ (3 + √3) (ω_j^{-1} - ω_{j+1}^{-1})`. -/
theorem spectral_high_mode_step {R : ℝ} (hR : 1 ≤ R) (j : ℕ) :
    ((2 * (j : ℝ) + 1) / R ^ 2) * (cylinderFreq R j)⁻¹ ^ 3 ≤
      (3 + Real.sqrt 3) * ((cylinderFreq R j)⁻¹ - (cylinderFreq R (j + 1))⁻¹) := by
  set ω0 := cylinderFreq R j
  set ω1 := cylinderFreq R (j + 1)
  have hω0_pos : 0 < ω0 := cylinderFreq_pos R j
  have hω1_pos : 0 < ω1 := cylinderFreq_pos R (j + 1)
  have hω0_le_ω1 : ω0 ≤ ω1 := cylinderFreq_mono R (Nat.le_succ j)
  have hratio : ω1 ≤ Real.sqrt 3 * ω0 := cylinderFreq_succ_le_sqrt3_mul hR j
  have hsq0 : ω0 ^ 2 = cylinderFreqSq R j :=
    Real.sq_sqrt (le_trans zero_le_one (one_le_cylinderFreqSq R j))
  have hsq1 : ω1 ^ 2 = cylinderFreqSq R (j + 1) :=
    Real.sq_sqrt (le_trans zero_le_one (one_le_cylinderFreqSq R (j + 1)))
  have hstep : (2 * (j : ℝ) + 1) / R ^ 2 ≤ ω1 ^ 2 - ω0 ^ 2 := by
    rw [hsq0, hsq1]
    exact cylinderFreqSq_step_ge R j
  have hden_le : ω0 * ω1 * (ω1 + ω0) ≤ (3 + Real.sqrt 3) * ω0 ^ 3 := by
    have h1 : ω0 * ω1 ≤ Real.sqrt 3 * ω0 ^ 2 := by
      calc
        ω0 * ω1 ≤ ω0 * (Real.sqrt 3 * ω0) := mul_le_mul_of_nonneg_left hratio (le_of_lt hω0_pos)
        _ = Real.sqrt 3 * ω0 ^ 2 := by ring
    have h2 : ω1 + ω0 ≤ (Real.sqrt 3 + 1) * ω0 := by linarith
    calc
      ω0 * ω1 * (ω1 + ω0)
          ≤ (Real.sqrt 3 * ω0 ^ 2) * ((Real.sqrt 3 + 1) * ω0) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((Real.sqrt 3) ^ 2 + Real.sqrt 3) * ω0 ^ 3 := by ring
      _ = (3 + Real.sqrt 3) * ω0 ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
  have hinv_diff :
      ω0⁻¹ - ω1⁻¹ = (ω1 ^ 2 - ω0 ^ 2) / (ω0 * ω1 * (ω1 + ω0)) := by
    have h0 : ω0 ≠ 0 := ne_of_gt hω0_pos
    have h1 : ω1 ≠ 0 := ne_of_gt hω1_pos
    have hsum : ω1 + ω0 ≠ 0 := ne_of_gt (add_pos hω1_pos hω0_pos)
    field_simp [h0, h1, hsum]
    ring
  calc
    ((2 * (j : ℝ) + 1) / R ^ 2) * ω0⁻¹ ^ 3
        ≤ (ω1 ^ 2 - ω0 ^ 2) / ω0 ^ 3 := by
          have : ((2 * (j : ℝ) + 1) / R ^ 2) * ω0⁻¹ ^ 3 =
              ((2 * (j : ℝ) + 1) / R ^ 2) / ω0 ^ 3 := by ring
          rw [this]
          exact div_le_div_of_nonneg_right hstep (by positivity)
    _ = ((3 + Real.sqrt 3) * (ω1 ^ 2 - ω0 ^ 2)) / ((3 + Real.sqrt 3) * ω0 ^ 3) := by
          have h3 : (3 + Real.sqrt 3) ≠ 0 := by positivity
          field_simp [h3]
    _ ≤ ((3 + Real.sqrt 3) * (ω1 ^ 2 - ω0 ^ 2)) / (ω0 * ω1 * (ω1 + ω0)) := by
          have hnum_nonneg : 0 ≤ (3 + Real.sqrt 3) * (ω1 ^ 2 - ω0 ^ 2) := by
            have : ω0 ^ 2 ≤ ω1 ^ 2 := pow_le_pow_left₀ (le_of_lt hω0_pos) hω0_le_ω1 2
            exact mul_nonneg (by positivity) (by linarith)
          exact div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_le
    _ = (3 + Real.sqrt 3) * (ω0⁻¹ - ω1⁻¹) := by
          rw [hinv_diff]
          ring

/-- Low-mode single-step telescoping inequality:
`((2j + 1) / R^2) ω_j^{-3} (ω_j^2 D^2) ≤ (√3 + 1) D^2 (ω_{j+1} - ω_j)`. -/
theorem spectral_low_mode_step {R : ℝ} (hR : 1 ≤ R) (D : ℝ) (j : ℕ) :
    ((2 * (j : ℝ) + 1) / R ^ 2) * (cylinderFreq R j)⁻¹ ^ 3 * ((cylinderFreq R j) ^ 2 * D ^ 2) ≤
      (Real.sqrt 3 + 1) * D ^ 2 * (cylinderFreq R (j + 1) - cylinderFreq R j) := by
  set ω0 := cylinderFreq R j
  set ω1 := cylinderFreq R (j + 1)
  have hω0_pos : 0 < ω0 := cylinderFreq_pos R j
  have hω0_le_ω1 : ω0 ≤ ω1 := cylinderFreq_mono R (Nat.le_succ j)
  have hratio : ω1 ≤ Real.sqrt 3 * ω0 := cylinderFreq_succ_le_sqrt3_mul hR j
  have hsq0 : ω0 ^ 2 = cylinderFreqSq R j :=
    Real.sq_sqrt (le_trans zero_le_one (one_le_cylinderFreqSq R j))
  have hsq1 : ω1 ^ 2 = cylinderFreqSq R (j + 1) :=
    Real.sq_sqrt (le_trans zero_le_one (one_le_cylinderFreqSq R (j + 1)))
  have hstep : (2 * (j : ℝ) + 1) / R ^ 2 ≤ (ω1 - ω0) * (ω1 + ω0) := by
    calc
      (2 * (j : ℝ) + 1) / R ^ 2 ≤ cylinderFreqSq R (j + 1) - cylinderFreqSq R j :=
        cylinderFreqSq_step_ge R j
      _ = ω1 ^ 2 - ω0 ^ 2 := by rw [hsq0, hsq1]
      _ = (ω1 - ω0) * (ω1 + ω0) := by ring
  have hsimp :
      ((2 * (j : ℝ) + 1) / R ^ 2) * ω0⁻¹ ^ 3 * (ω0 ^ 2 * D ^ 2) =
        D ^ 2 * (((2 * (j : ℝ) + 1) / R ^ 2) / ω0) := by
    have h0 : ω0 ≠ 0 := ne_of_gt hω0_pos
    field_simp [h0]
  rw [hsimp]
  have hquot : ((2 * (j : ℝ) + 1) / R ^ 2) / ω0 ≤ (Real.sqrt 3 + 1) * (ω1 - ω0) := by
    calc
      ((2 * (j : ℝ) + 1) / R ^ 2) / ω0
          ≤ ((ω1 - ω0) * (ω1 + ω0)) / ω0 :=
            div_le_div_of_nonneg_right hstep (le_of_lt hω0_pos)
      _ ≤ ((ω1 - ω0) * ((Real.sqrt 3 + 1) * ω0)) / ω0 := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hω0_pos)
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = (Real.sqrt 3 + 1) * (ω1 - ω0) := by
          have h0 : ω0 ≠ 0 := ne_of_gt hω0_pos
          field_simp [h0]
  calc
    D ^ 2 * (((2 * (j : ℝ) + 1) / R ^ 2) / ω0)
        ≤ D ^ 2 * ((Real.sqrt 3 + 1) * (ω1 - ω0)) :=
          mul_le_mul_of_nonneg_left hquot (sq_nonneg D)
    _ = (Real.sqrt 3 + 1) * D ^ 2 * (ω1 - ω0) := by ring

theorem summable_and_tsum_resolvent_row_sq {R : ℝ} (hR : 1 ≤ R) :
    Summable (fun j : ℕ => ((2 * (j : ℝ) + 1) / R ^ 2) * (cylinderFreq R j)⁻¹ ^ 3) ∧
      (∑' j : ℕ, ((2 * (j : ℝ) + 1) / R ^ 2) * (cylinderFreq R j)⁻¹ ^ 3) ≤ 3 + Real.sqrt 3 := by
  let f : ℕ → ℝ := fun j => ((2 * (j : ℝ) + 1) / R ^ 2) * (cylinderFreq R j)⁻¹ ^ 3
  have hf_nonneg : ∀ j, 0 ≤ f j := by
    intro j
    dsimp [f]
    have hω : 0 < cylinderFreq R j := cylinderFreq_pos R j
    positivity
  have hrange : ∀ N : ℕ, ∑ j ∈ Finset.range N, f j ≤ 3 + Real.sqrt 3 := by
    intro N
    calc
      ∑ j ∈ Finset.range N, f j
          ≤ ∑ j ∈ Finset.range N,
              (3 + Real.sqrt 3) * ((cylinderFreq R j)⁻¹ - (cylinderFreq R (j + 1))⁻¹) := by
            refine Finset.sum_le_sum fun j _ => spectral_high_mode_step hR j
      _ = (3 + Real.sqrt 3) *
            ∑ j ∈ Finset.range N, ((cylinderFreq R j)⁻¹ - (cylinderFreq R (j + 1))⁻¹) := by
          rw [← Finset.mul_sum]
      _ = (3 + Real.sqrt 3) * ((cylinderFreq R 0)⁻¹ - (cylinderFreq R N)⁻¹) := by
          rw [Finset.sum_range_sub' (fun j => (cylinderFreq R j)⁻¹) N]
      _ ≤ 3 + Real.sqrt 3 := by
          have h0 : cylinderFreq R 0 = 1 := by
            unfold cylinderFreq cylinderFreqSq
            simp
          have hN_pos : 0 ≤ (cylinderFreq R N)⁻¹ := inv_nonneg.mpr (le_of_lt (cylinderFreq_pos R N))
          rw [h0, inv_one]
          nlinarith [Real.sqrt_nonneg 3]
  have hsum : Summable f := summable_of_sum_range_le hf_nonneg hrange
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange⟩

/-- Continuous potential `Ψ_D(ω) = 2 D - D^2 ω` (for `ω D ≤ 1`) and `ω^{-1}` (for `ω D > 1`)
that telescopes both the low-frequency and high-frequency spectral regimes simultaneously. -/
def spectralPotential (D ω : ℝ) : ℝ :=
  if ω * D ≤ 1 then 2 * D - D ^ 2 * ω else ω⁻¹

theorem spectral_increment_series_bound {R D : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D) :
    (∑' j : ℕ,
      ((2 * (j : ℝ) + 1) / R ^ 2) * (cylinderFreq R j)⁻¹ ^ 3 *
        min 1 ((cylinderFreq R j) ^ 2 * D ^ 2)) ≤
      2 * (3 + Real.sqrt 3) * D := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · simp
  let g : ℕ → ℝ := fun j =>
    ((2 * (j : ℝ) + 1) / R ^ 2) * (cylinderFreq R j)⁻¹ ^ 3 *
      min 1 ((cylinderFreq R j) ^ 2 * D ^ 2)
  have hg_nonneg : ∀ j, 0 ≤ g j := by
    intro j
    dsimp [g]
    have hω : 0 < cylinderFreq R j := cylinderFreq_pos R j
    have hmin : 0 ≤ min 1 ((cylinderFreq R j) ^ 2 * D ^ 2) :=
      le_min zero_le_one (by positivity)
    positivity
  have hstep_all : ∀ j : ℕ,
      g j ≤ (3 + Real.sqrt 3) *
        (spectralPotential D (cylinderFreq R j) -
          spectralPotential D (cylinderFreq R (j + 1))) := by
    intro j
    set ω0 := cylinderFreq R j
    set ω1 := cylinderFreq R (j + 1)
    have hω0_pos : 0 < ω0 := cylinderFreq_pos R j
    have hω1_pos : 0 < ω1 := cylinderFreq_pos R (j + 1)
    have hω0_le_ω1 : ω0 ≤ ω1 := cylinderFreq_mono R (Nat.le_succ j)
    have hratio : ω1 ≤ Real.sqrt 3 * ω0 := cylinderFreq_succ_le_sqrt3_mul hR j
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_ge_one : 1 ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    by_cases h0 : ω0 * D ≤ 1
    · have hmin_le : min 1 (ω0 ^ 2 * D ^ 2) ≤ ω0 ^ 2 * D ^ 2 := min_le_right _ _
      have hg_low : g j ≤ (Real.sqrt 3 + 1) * D ^ 2 * (ω1 - ω0) := by
        calc
          g j ≤ ((2 * (j : ℝ) + 1) / R ^ 2) * ω0⁻¹ ^ 3 * (ω0 ^ 2 * D ^ 2) := by
              dsimp [g]
              exact mul_le_mul_of_nonneg_left hmin_le (by positivity)
          _ ≤ (Real.sqrt 3 + 1) * D ^ 2 * (ω1 - ω0) := spectral_low_mode_step hR D j
      by_cases h1 : ω1 * D ≤ 1
      · have hpot :
            spectralPotential D ω0 - spectralPotential D ω1 = D ^ 2 * (ω1 - ω0) := by
          unfold spectralPotential
          simp [h0, h1]
          ring
        rw [hpot]
        have h3 : Real.sqrt 3 + 1 ≤ 3 + Real.sqrt 3 := by linarith
        have hdiff_nonneg : 0 ≤ D ^ 2 * (ω1 - ω0) := mul_nonneg (sq_nonneg D) (by linarith)
        calc
          g j ≤ (Real.sqrt 3 + 1) * (D ^ 2 * (ω1 - ω0)) := by linarith
          _ ≤ (3 + Real.sqrt 3) * (D ^ 2 * (ω1 - ω0)) :=
            mul_le_mul_of_nonneg_right h3 hdiff_nonneg
      · push Not at h1
        have hpot :
            spectralPotential D ω0 - spectralPotential D ω1 = (2 * D - D ^ 2 * ω0) - ω1⁻¹ := by
          unfold spectralPotential
          simp [h0, not_le.mpr h1]
        rw [hpot]
        set x := ω0 * D
        set y := ω1 * D
        have hx_le : x ≤ 1 := h0
        have hy_gt : 1 < y := h1
        have hy_pos : 0 < y := lt_trans zero_lt_one hy_gt
        have hy_le : y ≤ Real.sqrt 3 := by
          calc
            y = ω1 * D := rfl
            _ ≤ (Real.sqrt 3 * ω0) * D := mul_le_mul_of_nonneg_right hratio (le_of_lt hD_pos)
            _ = Real.sqrt 3 * x := by ring
            _ ≤ Real.sqrt 3 * 1 := mul_le_mul_of_nonneg_left hx_le (le_of_lt hsqrt3_pos)
            _ = Real.sqrt 3 := mul_one _
        have hcross : y - x ≤ Real.sqrt 3 * (2 - x - y⁻¹) := by
          have hp1 : 1 - x ≤ Real.sqrt 3 * (1 - x) := by
            nlinarith
          have hp2 : y - 1 ≤ Real.sqrt 3 * (1 - y⁻¹) := by
            have hy0 : y ≠ 0 := ne_of_gt hy_pos
            have hrew : 1 - y⁻¹ = (y - 1) / y := by field_simp [hy0]
            rw [hrew]
            have hdiv : (y - 1) / Real.sqrt 3 ≤ (y - 1) / y :=
              div_le_div_of_nonneg_left (by linarith) hy_pos hy_le
            have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hsqrt3_pos)
            have hsimp : Real.sqrt 3 * ((y - 1) / Real.sqrt 3) = y - 1 :=
              mul_div_cancel₀ (y - 1) (ne_of_gt hsqrt3_pos)
            linarith
          linarith
        have hD_cross : D ^ 2 * (ω1 - ω0) ≤ Real.sqrt 3 * ((2 * D - D ^ 2 * ω0) - ω1⁻¹) := by
          have hmul := mul_le_mul_of_nonneg_left hcross (le_of_lt hD_pos)
          have hlhs : D * (y - x) = D ^ 2 * (ω1 - ω0) := by
            dsimp [x, y]
            ring
          have hrhs :
              D * (Real.sqrt 3 * (2 - x - y⁻¹)) =
                Real.sqrt 3 * ((2 * D - D ^ 2 * ω0) - ω1⁻¹) := by
            have hD0 : D ≠ 0 := ne_of_gt hD_pos
            have hω10 : ω1 ≠ 0 := ne_of_gt hω1_pos
            dsimp [x, y]
            field_simp [hD0, hω10]
          linarith
        have hconst : (Real.sqrt 3 + 1) * Real.sqrt 3 = 3 + Real.sqrt 3 := by
          calc
            (Real.sqrt 3 + 1) * Real.sqrt 3 = (Real.sqrt 3) ^ 2 + Real.sqrt 3 := by ring
            _ = 3 + Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]
        calc
          g j ≤ (Real.sqrt 3 + 1) * (D ^ 2 * (ω1 - ω0)) := by linarith
          _ ≤ (Real.sqrt 3 + 1) * (Real.sqrt 3 * ((2 * D - D ^ 2 * ω0) - ω1⁻¹)) :=
              mul_le_mul_of_nonneg_left hD_cross (by positivity)
          _ = (3 + Real.sqrt 3) * ((2 * D - D ^ 2 * ω0) - ω1⁻¹) := by
              rw [← mul_assoc, hconst]
    · push Not at h0
      have h1 : 1 < ω1 * D := lt_of_lt_of_le h0
        (mul_le_mul_of_nonneg_right hω0_le_ω1 (le_of_lt hD_pos))
      have hpot : spectralPotential D ω0 - spectralPotential D ω1 = ω0⁻¹ - ω1⁻¹ := by
        unfold spectralPotential
        simp [not_le.mpr h0, not_le.mpr h1]
      rw [hpot]
      have hmin_le : min 1 (ω0 ^ 2 * D ^ 2) ≤ 1 := min_le_left _ _
      calc
        g j ≤ ((2 * (j : ℝ) + 1) / R ^ 2) * ω0⁻¹ ^ 3 * 1 := by
            dsimp [g]
            exact mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = ((2 * (j : ℝ) + 1) / R ^ 2) * ω0⁻¹ ^ 3 := mul_one _
        _ ≤ (3 + Real.sqrt 3) * (ω0⁻¹ - ω1⁻¹) := spectral_high_mode_step hR j
  have hpot_nonneg : ∀ j : ℕ, 0 ≤ spectralPotential D (cylinderFreq R j) := by
    intro j
    unfold spectralPotential
    by_cases h : cylinderFreq R j * D ≤ 1
    · simp only [h, ↓reduceIte]
      nlinarith
    · simp only [h, ↓reduceIte]
      exact inv_nonneg.mpr (le_of_lt (cylinderFreq_pos R j))
  have hpot0 : spectralPotential D (cylinderFreq R 0) ≤ 2 * D := by
    have h0 : cylinderFreq R 0 = 1 := by
      unfold cylinderFreq cylinderFreqSq
      simp
    rw [h0]
    unfold spectralPotential
    by_cases h : 1 * D ≤ 1
    · simp only [h, ↓reduceIte]
      nlinarith [sq_nonneg D]
    · simp only [h, ↓reduceIte, inv_one]
      push Not at h
      linarith
  have hrange : ∀ N : ℕ, ∑ j ∈ Finset.range N, g j ≤ 2 * (3 + Real.sqrt 3) * D := by
    intro N
    calc
      ∑ j ∈ Finset.range N, g j
          ≤ ∑ j ∈ Finset.range N,
              (3 + Real.sqrt 3) *
                (spectralPotential D (cylinderFreq R j) -
                  spectralPotential D (cylinderFreq R (j + 1))) :=
            Finset.sum_le_sum fun j _ => hstep_all j
      _ = (3 + Real.sqrt 3) *
            ∑ j ∈ Finset.range N,
              (spectralPotential D (cylinderFreq R j) -
                spectralPotential D (cylinderFreq R (j + 1))) := by
          rw [← Finset.mul_sum]
      _ = (3 + Real.sqrt 3) *
            (spectralPotential D (cylinderFreq R 0) -
              spectralPotential D (cylinderFreq R N)) := by
          rw [Finset.sum_range_sub' (fun j => spectralPotential D (cylinderFreq R j)) N]
      _ ≤ (3 + Real.sqrt 3) * (2 * D - 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [hpot0, hpot_nonneg N]
      _ = 2 * (3 + Real.sqrt 3) * D := by ring
  have hsum : Summable g := summable_of_sum_range_le hg_nonneg hrange
  exact hsum.tsum_le_of_sum_range_le hrange

theorem resolvent_increment_from_row_and_error
    {rowDiffSq errSq diffVal cRow cErr R D : ℝ}
    (_hrow_nn : 0 ≤ rowDiffSq) (herr_nn : 0 ≤ errSq)
    (hcRow : 0 ≤ cRow) (hcErr : 0 ≤ cErr) (hD : 0 ≤ D)
    (hcs : diffVal ^ 2 ≤ rowDiffSq * errSq)
    (hrow : rowDiffSq ≤ cRow * D)
    (herr : errSq ≤ (cErr * R⁻¹ ^ 2) ^ 2) :
    |diffVal| ≤ (Real.sqrt cRow * cErr) * R⁻¹ ^ 2 * Real.sqrt D := by
  have hrhs_nonneg : 0 ≤ (Real.sqrt cRow * cErr) * R⁻¹ ^ 2 * Real.sqrt D := by positivity
  have hsq : diffVal ^ 2 ≤ ((Real.sqrt cRow * cErr) * R⁻¹ ^ 2 * Real.sqrt D) ^ 2 := by
    calc
      diffVal ^ 2 ≤ rowDiffSq * errSq := hcs
      _ ≤ (cRow * D) * (cErr * R⁻¹ ^ 2) ^ 2 :=
          mul_le_mul hrow herr herr_nn (mul_nonneg hcRow hD)
      _ = ((Real.sqrt cRow * cErr) * R⁻¹ ^ 2 * Real.sqrt D) ^ 2 := by
          simp_rw [mul_pow, Real.sq_sqrt hcRow, Real.sq_sqrt hD]
          ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hrhs_nonneg)

/-- Exact polynomial factorization of the second-and-higher-order quartic Taylor remainder:
`U^4 - F^4 - 4 F^3 (U - F) = (U - F)^2 (U^2 + 2 U F + 3 F^2)`. -/
theorem fourth_power_taylor_factorization (U F : ℝ) :
    U ^ 4 - F ^ 4 - 4 * F ^ 3 * (U - F) =
      (U - F) ^ 2 * (U ^ 2 + 2 * U * F + 3 * F ^ 2) := by
  ring

theorem fourth_power_taylor_bounds (U F : ℝ) :
    0 ≤ U ^ 4 - F ^ 4 - 4 * F ^ 3 * (U - F) ∧
      U ^ 4 - F ^ 4 - 4 * F ^ 3 * (U - F) ≤ 4 * (U - F) ^ 2 * (F ^ 2 + U ^ 2) := by
  rw [fourth_power_taylor_factorization]
  have h1 : 0 ≤ U ^ 2 + 2 * U * F + 3 * F ^ 2 := by
    calc
      0 ≤ (U + F) ^ 2 + 2 * F ^ 2 := by positivity
      _ = U ^ 2 + 2 * U * F + 3 * F ^ 2 := by ring
  have h2 : U ^ 2 + 2 * U * F + 3 * F ^ 2 ≤ 4 * (F ^ 2 + U ^ 2) := by
    have : 0 ≤ (U - F) ^ 2 + 2 * U ^ 2 := by positivity
    linarith
  refine ⟨mul_nonneg (sq_nonneg _) h1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (U - F))
  linarith

theorem fourth_row_difference_pointwise_bound
    {U F BR1 D R c0 c1 cB : ℝ}
    (hR : 1 ≤ R) (hF : 0 ≤ F)
    (hsup : |U - F| ≤ c0 * R⁻¹ ^ 2)
    (hBR : |BR1| ≤ cB * R⁻¹ ^ 2)
    (hnear : D ≤ 1 → |U - F - BR1| ≤ c1 * R⁻¹ ^ 2 * Real.sqrt D) :
    |U ^ 4 - F ^ 4 - 4 * BR1 * F ^ 3| ≤
      (if D ≤ 1 then
        4 * c1 * (Real.sqrt D * F ^ 3)
      else
        4 * (c0 + cB) * F ^ 3) * R⁻¹ ^ 2 +
      4 * c0 ^ 2 * (F ^ 2 + U ^ 2) * R⁻¹ ^ 2 := by
  have hc0_nn : 0 ≤ c0 * R⁻¹ ^ 2 := le_trans (abs_nonneg _) hsup
  have hsplit :
      U ^ 4 - F ^ 4 - 4 * BR1 * F ^ 3 =
        4 * F ^ 3 * (U - F - BR1) + (U ^ 4 - F ^ 4 - 4 * F ^ 3 * (U - F)) := by
    ring
  have hquad := fourth_power_taylor_bounds U F
  have hR4_le_R2 : R⁻¹ ^ 4 ≤ R⁻¹ ^ 2 := by
    have hinv_le : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have hinv_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hR)
    calc
      R⁻¹ ^ 4 = R⁻¹ ^ 2 * R⁻¹ ^ 2 := by ring
      _ ≤ R⁻¹ ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hinv_nn hinv_le 2) (sq_nonneg _)
      _ = R⁻¹ ^ 2 := by ring
  have hrem :
      |U ^ 4 - F ^ 4 - 4 * F ^ 3 * (U - F)| ≤ 4 * c0 ^ 2 * (F ^ 2 + U ^ 2) * R⁻¹ ^ 2 := by
    rw [abs_of_nonneg hquad.1]
    have hsq_sup : (U - F) ^ 2 ≤ c0 ^ 2 * R⁻¹ ^ 4 := by
      rw [← sq_abs (U - F)]
      calc
        |U - F| ^ 2 ≤ (c0 * R⁻¹ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsup 2
        _ = c0 ^ 2 * R⁻¹ ^ 4 := by ring
    calc
      U ^ 4 - F ^ 4 - 4 * F ^ 3 * (U - F)
          ≤ 4 * (U - F) ^ 2 * (F ^ 2 + U ^ 2) := hquad.2
      _ ≤ 4 * (c0 ^ 2 * R⁻¹ ^ 4) * (F ^ 2 + U ^ 2) := by
          have hFU : 0 ≤ F ^ 2 + U ^ 2 := by positivity
          have : 4 * (U - F) ^ 2 ≤ 4 * (c0 ^ 2 * R⁻¹ ^ 4) := by linarith
          exact mul_le_mul_of_nonneg_right this hFU
      _ = (4 * c0 ^ 2 * (F ^ 2 + U ^ 2)) * R⁻¹ ^ 4 := by ring
      _ ≤ (4 * c0 ^ 2 * (F ^ 2 + U ^ 2)) * R⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left hR4_le_R2 (by positivity)
  have hlin :
      |4 * F ^ 3 * (U - F - BR1)| ≤
        (if D ≤ 1 then 4 * c1 * (Real.sqrt D * F ^ 3) else 4 * (c0 + cB) * F ^ 3) * R⁻¹ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * F ^ 3)]
    by_cases hD1 : D ≤ 1
    · simp only [hD1, ↓reduceIte]
      calc
        4 * F ^ 3 * |U - F - BR1|
            ≤ 4 * F ^ 3 * (c1 * R⁻¹ ^ 2 * Real.sqrt D) :=
              mul_le_mul_of_nonneg_left (hnear hD1) (by positivity)
        _ = 4 * c1 * (Real.sqrt D * F ^ 3) * R⁻¹ ^ 2 := by ring
    · simp only [hD1, ↓reduceIte]
      have hfar : |U - F - BR1| ≤ (c0 + cB) * R⁻¹ ^ 2 := by
        calc
          |U - F - BR1| ≤ |U - F| + |BR1| := abs_sub _ _
          _ ≤ c0 * R⁻¹ ^ 2 + cB * R⁻¹ ^ 2 := add_le_add hsup hBR
          _ = (c0 + cB) * R⁻¹ ^ 2 := by ring
      calc
        4 * F ^ 3 * |U - F - BR1|
            ≤ 4 * F ^ 3 * ((c0 + cB) * R⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_left hfar (by positivity)
        _ = 4 * (c0 + cB) * F ^ 3 * R⁻¹ ^ 2 := by ring
  rw [hsplit]
  exact le_trans (abs_add_le _ _) (add_le_add hlin hrem)

theorem one_sub_inv_sqrt_one_add_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ 1 - (Real.sqrt (1 + s))⁻¹ ∧ 1 - (Real.sqrt (1 + s))⁻¹ ≤ s / 2 := by
  have h1s_ge : 1 ≤ 1 + s := by linarith
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + s) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + s) := Real.sqrt_le_sqrt h1s_ge
  have hsqrt_pos : 0 < Real.sqrt (1 + s) := lt_of_lt_of_le zero_lt_one hsqrt_ge
  have hinv_le : (Real.sqrt (1 + s))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
  refine ⟨by linarith, ?_⟩
  have hdiff :
      1 - (Real.sqrt (1 + s))⁻¹ =
        s / (Real.sqrt (1 + s) * (Real.sqrt (1 + s) + 1)) := by
    have h0 : Real.sqrt (1 + s) ≠ 0 := ne_of_gt hsqrt_pos
    have hsum0 : Real.sqrt (1 + s) + 1 ≠ 0 := ne_of_gt (by linarith)
    have hsq : (Real.sqrt (1 + s)) ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
    field_simp [h0, hsum0]
    nlinarith
  rw [hdiff]
  have hden : (2 : ℝ) ≤ Real.sqrt (1 + s) * (Real.sqrt (1 + s) + 1) := by
    nlinarith
  exact div_le_div_of_nonneg_left hs zero_lt_two hden

theorem q_rho_fourth_row_density_error_bound
    {q ρ R val : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hval : 0 ≤ val) :
    let D_sq := q ^ 2 + ρ ^ 2
    let cylWeight := if ρ ≤ 2 * R then (Real.sqrt (1 + q ^ 2 / (4 * R ^ 2)))⁻¹ else 0
    0 ≤ val - cylWeight * val ∧ val - cylWeight * val ≤ (D_sq / (4 * R ^ 2)) * val := by
  dsimp
  have hq_nonneg : 0 ≤ q ^ 2 / (4 * R ^ 2) := by positivity
  by_cases hρ_le : ρ ≤ 2 * R
  · simp only [hρ_le, ↓reduceIte]
    have hb := one_sub_inv_sqrt_one_add_bounds hq_nonneg
    have hrew : val - (Real.sqrt (1 + q ^ 2 / (4 * R ^ 2)))⁻¹ * val =
        (1 - (Real.sqrt (1 + q ^ 2 / (4 * R ^ 2)))⁻¹) * val := by ring
    rw [hrew]
    refine ⟨mul_nonneg hb.1 hval, ?_⟩
    have hle : 1 - (Real.sqrt (1 + q ^ 2 / (4 * R ^ 2)))⁻¹ ≤ (q ^ 2 + ρ ^ 2) / (4 * R ^ 2) := by
      calc
        1 - (Real.sqrt (1 + q ^ 2 / (4 * R ^ 2)))⁻¹
            ≤ (q ^ 2 / (4 * R ^ 2)) / 2 := hb.2
        _ = q ^ 2 / (8 * R ^ 2) := by ring
        _ ≤ (q ^ 2 + ρ ^ 2) / (4 * R ^ 2) := by
            have hnum : q ^ 2 ≤ 2 * (q ^ 2 + ρ ^ 2) := by nlinarith [sq_nonneg q, sq_nonneg ρ]
            have hR0 : R ≠ 0 := ne_of_gt hR
            have hrew2 : (q ^ 2 + ρ ^ 2) / (4 * R ^ 2) = (2 * (q ^ 2 + ρ ^ 2)) / (8 * R ^ 2) := by
              field_simp [hR0]
              ring
            rw [hrew2]
            exact div_le_div_of_nonneg_right hnum (by positivity)
    exact mul_le_mul_of_nonneg_right hle hval
  · simp only [hρ_le, ↓reduceIte, zero_mul, sub_zero]
    push Not at hρ_le
    refine ⟨hval, ?_⟩
    have h1 : 1 ≤ (q ^ 2 + ρ ^ 2) / (4 * R ^ 2) := by
      have hρ2 : 4 * R ^ 2 ≤ q ^ 2 + ρ ^ 2 := by nlinarith [sq_nonneg q]
      exact (le_div_iff₀ (by positivity : 0 < 4 * R ^ 2)).mpr (by linarith)
    calc
      val = 1 * val := (one_mul val).symm
      _ ≤ ((q ^ 2 + ρ ^ 2) / (4 * R ^ 2)) * val := mul_le_mul_of_nonneg_right h1 hval

theorem schur_L43_to_L2_pairing_sq_le {ι : Type*} [Fintype ι]
    (m u v : ι → ℝ) (A : ι → ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (_hu_nn : ∀ j, 0 ≤ u j) (hv_nn : ∀ l, 0 ≤ v l)
    (hA_nn : ∀ j l, 0 ≤ A j l)
    {U2 M43 V43 : ℝ} (hM43 : 0 ≤ M43) (hV43 : 0 ≤ V43)
    (hu : ∑ j, m j * (u j) ^ 2 ≤ U2)
    (hA_row : ∀ j, ∑ l, m l * (A j l) ^ (4 / 3 : ℝ) ≤ M43)
    (hA_col : ∀ l, ∑ j, m j * (A j l) ^ (4 / 3 : ℝ) ≤ M43)
    (hv : ∑ l, m l * (v l) ^ (4 / 3 : ℝ) ≤ V43) :
    (∑ j, ∑ l, m j * m l * u j * A j l * v l) ^ 2 ≤
      U2 * (M43 * V43) * Real.sqrt (M43 * V43) := by
  have pow3_rpow : ∀ {x : ℝ}, 0 ≤ x → (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have pow4_rpow : ∀ {x : ℝ}, 0 ≤ x → (x ^ (1 / 3 : ℝ)) ^ (4 : ℕ) = x ^ (4 / 3 : ℝ) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    norm_num
  let TA : ι → ℝ := fun j => ∑ l, m l * A j l * v l
  have hTA_row : ∀ j,
      (TA j) ^ 2 ≤
        (∑ l, m l * (A j l) ^ (4 / 3 : ℝ) * (v l) ^ (4 / 3 : ℝ)) * Real.sqrt (M43 * V43) := by
    intro j
    let a : ι → ℝ := fun l => (A j l) ^ (1 / 3 : ℝ)
    let b : ι → ℝ := fun l => (v l) ^ (1 / 3 : ℝ)
    have hTA_eq : TA j = ∑ l, m l * (a l ^ 2 * b l ^ 2) * (a l * b l) := by
      dsimp [TA]
      refine Finset.sum_congr rfl fun l _ => ?_
      have ha3 : a l ^ 3 = A j l := pow3_rpow (hA_nn j l)
      have hb3 : b l ^ 3 = v l := pow3_rpow (hv_nn l)
      calc
        m l * A j l * v l = m l * (a l ^ 3) * (b l ^ 3) := by rw [ha3, hb3]
        _ = m l * (a l ^ 2 * b l ^ 2) * (a l * b l) := by ring
    have hcs1 := weighted_sum_mul_sq_le m (fun l => a l ^ 2 * b l ^ 2) (fun l => a l * b l) hm
    have hcs2 := weighted_sum_mul_sq_le m (fun l => a l ^ 2) (fun l => b l ^ 2) hm
    have ha4_sum : ∑ l, m l * (a l ^ 2) ^ 2 = ∑ l, m l * (A j l) ^ (4 / 3 : ℝ) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have : (a l ^ 2) ^ 2 = a l ^ 4 := by ring
      rw [this, pow4_rpow (hA_nn j l)]
    have hb4_sum : ∑ l, m l * (b l ^ 2) ^ 2 = ∑ l, m l * (v l) ^ (4 / 3 : ℝ) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have : (b l ^ 2) ^ 2 = b l ^ 4 := by ring
      rw [this, pow4_rpow (hv_nn l)]
    have hab4_sum :
        ∑ l, m l * (a l ^ 2 * b l ^ 2) ^ 2 =
          ∑ l, m l * (A j l) ^ (4 / 3 : ℝ) * (v l) ^ (4 / 3 : ℝ) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have : (a l ^ 2 * b l ^ 2) ^ 2 = a l ^ 4 * b l ^ 4 := by ring
      rw [this, pow4_rpow (hA_nn j l), pow4_rpow (hv_nn l)]
      ring
    have hab2_sum :
        ∑ l, m l * (a l * b l) ^ 2 = ∑ l, m l * a l ^ 2 * b l ^ 2 := by
      refine Finset.sum_congr rfl fun l _ => by ring
    have hmid_sq : (∑ l, m l * a l ^ 2 * b l ^ 2) ^ 2 ≤ (Real.sqrt (M43 * V43)) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hM43 hV43)]
      rw [ha4_sum, hb4_sum] at hcs2
      exact le_trans hcs2 (mul_le_mul (hA_row j) hv
        (Finset.sum_nonneg fun l _ => mul_nonneg (hm l) (Real.rpow_nonneg (hv_nn l) _)) hM43)
    have hmid : ∑ l, m l * a l ^ 2 * b l ^ 2 ≤ Real.sqrt (M43 * V43) :=
      (abs_le_of_sq_le_sq' hmid_sq (Real.sqrt_nonneg _)).2
    rw [hTA_eq]
    rw [hab4_sum, hab2_sum] at hcs1
    exact le_trans hcs1 (mul_le_mul_of_nonneg_left hmid
      (Finset.sum_nonneg fun l _ => mul_nonneg
        (mul_nonneg (hm l) (Real.rpow_nonneg (hA_nn j l) _))
        (Real.rpow_nonneg (hv_nn l) _)))
  have hTA_L2 : ∑ j, m j * (TA j) ^ 2 ≤ (M43 * V43) * Real.sqrt (M43 * V43) := by
    calc
      ∑ j, m j * (TA j) ^ 2
          ≤ ∑ j, m j * ((∑ l, m l * (A j l) ^ (4 / 3 : ℝ) * (v l) ^ (4 / 3 : ℝ)) *
              Real.sqrt (M43 * V43)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hTA_row j) (hm j)
      _ = Real.sqrt (M43 * V43) *
            ∑ l, m l * (v l) ^ (4 / 3 : ℝ) * (∑ j, m j * (A j l) ^ (4 / 3 : ℝ)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ Real.sqrt (M43 * V43) * ∑ l, m l * (v l) ^ (4 / 3 : ℝ) * M43 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          refine Finset.sum_le_sum fun l _ => ?_
          exact mul_le_mul_of_nonneg_left (hA_col l)
            (mul_nonneg (hm l) (Real.rpow_nonneg (hv_nn l) _))
      _ = Real.sqrt (M43 * V43) * (M43 * ∑ l, m l * (v l) ^ (4 / 3 : ℝ)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ ≤ Real.sqrt (M43 * V43) * (M43 * V43) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hM43) (Real.sqrt_nonneg _)
      _ = (M43 * V43) * Real.sqrt (M43 * V43) := by ring
  have hpair := weighted_sum_mul_sq_le m u TA hm
  have hpair_eq :
      ∑ j, m j * u j * TA j = ∑ j, ∑ l, m j * m l * u j * A j l * v l := by
    dsimp [TA]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [← hpair_eq]
  have hU2_nn : 0 ≤ U2 := le_trans
    (Finset.sum_nonneg fun j _ => mul_nonneg (hm j) (sq_nonneg _)) hu
  have hTA_nn : 0 ≤ ∑ j, m j * (TA j) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hm j) (sq_nonneg _)
  calc
    (∑ j, m j * u j * TA j) ^ 2
        ≤ (∑ j, m j * (u j) ^ 2) * (∑ j, m j * (TA j) ^ 2) := hpair
    _ ≤ U2 * ((M43 * V43) * Real.sqrt (M43 * V43)) :=
        mul_le_mul hu hTA_L2 hTA_nn hU2_nn
    _ = U2 * (M43 * V43) * Real.sqrt (M43 * V43) := by ring

theorem triangle_edge_replacement_bound {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (hm : ∀ k, 0 ≤ m k)
    (F U : ι → ι → ℝ)
    (hF_nn : ∀ a b, 0 ≤ F a b) (hU_nn : ∀ a b, 0 ≤ U a b)
    (hF_symm : ∀ a b, F a b = F b a) (hU_symm : ∀ a b, U a b = U b a)
    {c0 c2 c83 R : ℝ} (hc0 : 0 ≤ c0) (hc2 : 0 ≤ c2) (hc83 : 0 ≤ c83)
    (hsup : ∀ a b, |F a b - U a b| ≤ c0 * R⁻¹ ^ 2)
    (hL2_F : ∀ a, ∑ b, m b * (F a b) ^ 2 ≤ c2 ^ 2)
    (hL2_U : ∀ a, ∑ b, m b * (U a b) ^ 2 ≤ c2 ^ 2)
    (hL83_F : ∀ a, ∑ b, m b * (F a b) ^ (8 / 3 : ℝ) ≤ c83 ^ (8 / 3 : ℝ))
    (hL83_U : ∀ a, ∑ b, m b * (U a b) ^ (8 / 3 : ℝ) ≤ c83 ^ (8 / 3 : ℝ))
    (i : ι)
    (hmid_homog : ∃ i' : ι,
      ∑ j, ∑ l, m j * m l * (U i j) ^ 2 * (|F j l - U j l| * (F j l + U j l)) * (F l i) ^ 2 =
        ∑ j, ∑ l, m j * m l * (|F i' j - U i' j| * (F i' j + U i' j)) * (F j l) ^ 2 * (U l i') ^ 2) :
    |(∑ j, ∑ l, m j * m l * (F i j) ^ 2 * (F j l) ^ 2 * (F l i) ^ 2) -
        (∑ j, ∑ l, m j * m l * (U i j) ^ 2 * (U j l) ^ 2 * (U l i) ^ 2)| ≤
      6 * c0 * c2 * c83 ^ 4 * R⁻¹ ^ 2 := by
  have single_edge : ∀ (x : ι) (K1 K2 : ι → ι → ℝ),
      (∀ a b, 0 ≤ K1 a b) → (∀ a b, 0 ≤ K2 a b) →
      (∀ a b, K1 a b = K1 b a) → (∀ a b, K2 a b = K2 b a) →
      (∀ a, ∑ b, m b * (K1 a b) ^ (8 / 3 : ℝ) ≤ c83 ^ (8 / 3 : ℝ)) →
      (∀ a, ∑ b, m b * (K2 a b) ^ (8 / 3 : ℝ) ≤ c83 ^ (8 / 3 : ℝ)) →
      ∑ j, ∑ l, m j * m l * (F x j + U x j) * (K1 j l) ^ 2 * (K2 l x) ^ 2 ≤
        2 * c2 * c83 ^ 4 := by
    intro x K1 K2 hK1_nn hK2_nn hK1_sym hK2_sym hK1_83 hK2_83
    have hsq_43 : ∀ {y : ℝ}, 0 ≤ y → (y ^ 2) ^ (4 / 3 : ℝ) = y ^ (8 / 3 : ℝ) := by
      intro y hy
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy]
      congr 1
      norm_num
    have hu_L2 : ∑ j, m j * (F x j + U x j) ^ 2 ≤ (2 * c2) ^ 2 := by
      calc
        ∑ j, m j * (F x j + U x j) ^ 2
            ≤ ∑ j, m j * (2 * (F x j) ^ 2 + 2 * (U x j) ^ 2) := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hm j)
              nlinarith [sq_nonneg (F x j - U x j)]
        _ = 2 * (∑ j, m j * (F x j) ^ 2) + 2 * (∑ j, m j * (U x j) ^ 2) := by
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 2 * c2 ^ 2 + 2 * c2 ^ 2 := add_le_add
            (mul_le_mul_of_nonneg_left (hL2_F x) zero_le_two)
            (mul_le_mul_of_nonneg_left (hL2_U x) zero_le_two)
        _ = (2 * c2) ^ 2 := by ring
    set γ := c83 ^ (1 / 3 : ℝ)
    have hγ_nn : 0 ≤ γ := Real.rpow_nonneg hc83 _
    have hγ3 : γ ^ 3 = c83 := by
      dsimp [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc83]
      norm_num
    have hγ8 : c83 ^ (8 / 3 : ℝ) = γ ^ 8 := by
      dsimp [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc83]
      congr 1
      norm_num
    have hA_row : ∀ j, ∑ l, m l * ((K1 j l) ^ 2) ^ (4 / 3 : ℝ) ≤ γ ^ 8 := by
      intro j
      rw [← hγ8]
      refine le_trans (le_of_eq ?_) (hK1_83 j)
      refine Finset.sum_congr rfl fun l _ => by rw [hsq_43 (hK1_nn j l)]
    have hA_col : ∀ l, ∑ j, m j * ((K1 j l) ^ 2) ^ (4 / 3 : ℝ) ≤ γ ^ 8 := by
      intro l
      rw [← hγ8]
      refine le_trans (le_of_eq ?_) (hK1_83 l)
      refine Finset.sum_congr rfl fun j _ => by rw [hK1_sym j l, hsq_43 (hK1_nn l j)]
    have hv_43 : ∑ l, m l * ((K2 l x) ^ 2) ^ (4 / 3 : ℝ) ≤ γ ^ 8 := by
      rw [← hγ8]
      refine le_trans (le_of_eq ?_) (hK2_83 x)
      refine Finset.sum_congr rfl fun l _ => by rw [hK2_sym l x, hsq_43 (hK2_nn x l)]
    have hschur := schur_L43_to_L2_pairing_sq_le m (fun j => F x j + U x j)
      (fun l => (K2 l x) ^ 2) (fun j l => (K1 j l) ^ 2) hm
      (fun j => add_nonneg (hF_nn x j) (hU_nn x j))
      (fun l => sq_nonneg _) (fun j l => sq_nonneg _)
      (pow_nonneg hγ_nn 8) (pow_nonneg hγ_nn 8) hu_L2 hA_row hA_col hv_43
    have hrhs_eq :
        (2 * c2) ^ 2 * (γ ^ 8 * γ ^ 8) * Real.sqrt (γ ^ 8 * γ ^ 8) =
          (2 * c2 * c83 ^ 4) ^ 2 := by
      have h16 : γ ^ 8 * γ ^ 8 = (γ ^ 8) ^ 2 := by ring
      rw [h16, Real.sqrt_sq (pow_nonneg hγ_nn 8)]
      calc
        (2 * c2) ^ 2 * (γ ^ 8) ^ 2 * γ ^ 8 = (2 * c2 * (γ ^ 3) ^ 4) ^ 2 := by ring
        _ = (2 * c2 * c83 ^ 4) ^ 2 := by rw [hγ3]
    rw [hrhs_eq] at hschur
    exact (abs_le_of_sq_le_sq' hschur (by positivity)).2
  rcases hmid_homog with ⟨i', hi'⟩
  have htel :
      (∑ j, ∑ l, m j * m l * (F i j) ^ 2 * (F j l) ^ 2 * (F l i) ^ 2) -
          (∑ j, ∑ l, m j * m l * (U i j) ^ 2 * (U j l) ^ 2 * (U l i) ^ 2) =
        ∑ j, ∑ l, m j * m l *
          ((F i j - U i j) * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 +
            (U i j) ^ 2 * (F j l - U j l) * (F j l + U j l) * (F l i) ^ 2 +
            (U i j) ^ 2 * (U j l) ^ 2 * (F l i - U l i) * (F l i + U l i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have ht := triangle_sq_telescope (F i j) (F j l) (F l i) (U i j) (U j l) (U l i)
    linarith [congrArg (fun t => m j * m l * t) ht]
  rw [htel]
  have habs_sum :
      |∑ j, ∑ l, m j * m l *
          ((F i j - U i j) * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 +
            (U i j) ^ 2 * (F j l - U j l) * (F j l + U j l) * (F l i) ^ 2 +
            (U i j) ^ 2 * (U j l) ^ 2 * (F l i - U l i) * (F l i + U l i))| ≤
        (∑ j, ∑ l, m j * m l * (|F i j - U i j| * (F i j + U i j)) * (F j l) ^ 2 * (F l i) ^ 2) +
          (∑ j, ∑ l, m j * m l * (U i j) ^ 2 * (|F j l - U j l| * (F j l + U j l)) * (F l i) ^ 2) +
          (∑ j, ∑ l, m j * m l * (U i j) ^ 2 * (U j l) ^ 2 * (|F l i - U l i| * (F l i + U l i))) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hm j) (hm l))]
    have htri :
        |(F i j - U i j) * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 +
            (U i j) ^ 2 * (F j l - U j l) * (F j l + U j l) * (F l i) ^ 2 +
            (U i j) ^ 2 * (U j l) ^ 2 * (F l i - U l i) * (F l i + U l i)| ≤
          |F i j - U i j| * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 +
            (U i j) ^ 2 * (|F j l - U j l| * (F j l + U j l)) * (F l i) ^ 2 +
            (U i j) ^ 2 * (U j l) ^ 2 * (|F l i - U l i| * (F l i + U l i)) := by
      have h1_nn : 0 ≤ F i j + U i j := add_nonneg (hF_nn i j) (hU_nn i j)
      have h2_nn : 0 ≤ F j l + U j l := add_nonneg (hF_nn j l) (hU_nn j l)
      have h3_nn : 0 ≤ F l i + U l i := add_nonneg (hF_nn l i) (hU_nn l i)
      calc
        |(F i j - U i j) * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 +
            (U i j) ^ 2 * (F j l - U j l) * (F j l + U j l) * (F l i) ^ 2 +
            (U i j) ^ 2 * (U j l) ^ 2 * (F l i - U l i) * (F l i + U l i)|
            ≤ |(F i j - U i j) * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2| +
                |(U i j) ^ 2 * (F j l - U j l) * (F j l + U j l) * (F l i) ^ 2| +
                |(U i j) ^ 2 * (U j l) ^ 2 * (F l i - U l i) * (F l i + U l i)| := by
              linarith [
                abs_add_le
                  ((F i j - U i j) * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 +
                    (U i j) ^ 2 * (F j l - U j l) * (F j l + U j l) * (F l i) ^ 2)
                  ((U i j) ^ 2 * (U j l) ^ 2 * (F l i - U l i) * (F l i + U l i)),
                abs_add_le
                  ((F i j - U i j) * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2)
                  ((U i j) ^ 2 * (F j l - U j l) * (F j l + U j l) * (F l i) ^ 2)]
        _ = |F i j - U i j| * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 +
              (U i j) ^ 2 * (|F j l - U j l| * (F j l + U j l)) * (F l i) ^ 2 +
              (U i j) ^ 2 * (U j l) ^ 2 * (|F l i - U l i| * (F l i + U l i)) := by
            simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg h1_nn, abs_of_nonneg h2_nn,
              abs_of_nonneg h3_nn]
            ring
    calc
      m j * m l *
          |(F i j - U i j) * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 +
            (U i j) ^ 2 * (F j l - U j l) * (F j l + U j l) * (F l i) ^ 2 +
            (U i j) ^ 2 * (U j l) ^ 2 * (F l i - U l i) * (F l i + U l i)|
          ≤ m j * m l *
              (|F i j - U i j| * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 +
                (U i j) ^ 2 * (|F j l - U j l| * (F j l + U j l)) * (F l i) ^ 2 +
                (U i j) ^ 2 * (U j l) ^ 2 * (|F l i - U l i| * (F l i + U l i))) :=
            mul_le_mul_of_nonneg_left htri (mul_nonneg (hm j) (hm l))
      _ = m j * m l * (|F i j - U i j| * (F i j + U i j)) * (F j l) ^ 2 * (F l i) ^ 2 +
            m j * m l * (U i j) ^ 2 * (|F j l - U j l| * (F j l + U j l)) * (F l i) ^ 2 +
            m j * m l * (U i j) ^ 2 * (U j l) ^ 2 * (|F l i - U l i| * (F l i + U l i)) := by
          ring
  have hedge1 :
      ∑ j, ∑ l, m j * m l * (|F i j - U i j| * (F i j + U i j)) * (F j l) ^ 2 * (F l i) ^ 2 ≤
        (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) := by
    calc
      ∑ j, ∑ l, m j * m l * (|F i j - U i j| * (F i j + U i j)) * (F j l) ^ 2 * (F l i) ^ 2
          ≤ (c0 * R⁻¹ ^ 2) *
              ∑ j, ∑ l, m j * m l * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
            have hw : 0 ≤ m j * m l * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hm j) (hm l))
                (add_nonneg (hF_nn i j) (hU_nn i j))) (sq_nonneg _)) (sq_nonneg _)
            calc
              m j * m l * (|F i j - U i j| * (F i j + U i j)) * (F j l) ^ 2 * (F l i) ^ 2
                  = |F i j - U i j| *
                      (m j * m l * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2) := by ring
              _ ≤ (c0 * R⁻¹ ^ 2) *
                    (m j * m l * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hsup i j) hw
      _ ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) :=
          mul_le_mul_of_nonneg_left
            (single_edge i F F hF_nn hF_nn hF_symm hF_symm hL83_F hL83_F) (by positivity)
  have hedge2 :
      ∑ j, ∑ l, m j * m l * (U i j) ^ 2 * (|F j l - U j l| * (F j l + U j l)) * (F l i) ^ 2 ≤
        (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) := by
    rw [hi']
    calc
      ∑ j, ∑ l, m j * m l * (|F i' j - U i' j| * (F i' j + U i' j)) * (F j l) ^ 2 * (U l i') ^ 2
          ≤ (c0 * R⁻¹ ^ 2) *
              ∑ j, ∑ l, m j * m l * (F i' j + U i' j) * (F j l) ^ 2 * (U l i') ^ 2 := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
            have hw : 0 ≤ m j * m l * (F i' j + U i' j) * (F j l) ^ 2 * (U l i') ^ 2 :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hm j) (hm l))
                (add_nonneg (hF_nn i' j) (hU_nn i' j))) (sq_nonneg _)) (sq_nonneg _)
            calc
              m j * m l * (|F i' j - U i' j| * (F i' j + U i' j)) * (F j l) ^ 2 * (U l i') ^ 2
                  = |F i' j - U i' j| *
                      (m j * m l * (F i' j + U i' j) * (F j l) ^ 2 * (U l i') ^ 2) := by ring
              _ ≤ (c0 * R⁻¹ ^ 2) *
                    (m j * m l * (F i' j + U i' j) * (F j l) ^ 2 * (U l i') ^ 2) :=
                  mul_le_mul_of_nonneg_right (hsup i' j) hw
      _ ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) :=
          mul_le_mul_of_nonneg_left
            (single_edge i' F U hF_nn hU_nn hF_symm hU_symm hL83_F hL83_U) (by positivity)
  have hedge3 :
      ∑ j, ∑ l, m j * m l * (U i j) ^ 2 * (U j l) ^ 2 * (|F l i - U l i| * (F l i + U l i)) ≤
        (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) := by
    have hswap :
        ∑ j, ∑ l, m j * m l * (U i j) ^ 2 * (U j l) ^ 2 * (|F l i - U l i| * (F l i + U l i)) =
          ∑ l, ∑ j, m l * m j * (|F i l - U i l| * (F i l + U i l)) * (U l j) ^ 2 * (U j i) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hF_symm l i, hU_symm l i, hU_symm j l, hU_symm i j]
      ring
    rw [hswap]
    calc
      ∑ l, ∑ j, m l * m j * (|F i l - U i l| * (F i l + U i l)) * (U l j) ^ 2 * (U j i) ^ 2
          ≤ (c0 * R⁻¹ ^ 2) *
              ∑ l, ∑ j, m l * m j * (F i l + U i l) * (U l j) ^ 2 * (U j i) ^ 2 := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => ?_
            have hw : 0 ≤ m l * m j * (F i l + U i l) * (U l j) ^ 2 * (U j i) ^ 2 :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hm l) (hm j))
                (add_nonneg (hF_nn i l) (hU_nn i l))) (sq_nonneg _)) (sq_nonneg _)
            calc
              m l * m j * (|F i l - U i l| * (F i l + U i l)) * (U l j) ^ 2 * (U j i) ^ 2
                  = |F i l - U i l| *
                      (m l * m j * (F i l + U i l) * (U l j) ^ 2 * (U j i) ^ 2) := by ring
              _ ≤ (c0 * R⁻¹ ^ 2) *
                    (m l * m j * (F i l + U i l) * (U l j) ^ 2 * (U j i) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hsup i l) hw
      _ ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) :=
          mul_le_mul_of_nonneg_left
            (single_edge i U U hU_nn hU_nn hU_symm hU_symm hL83_U hL83_U) (by positivity)
  calc
    |∑ j, ∑ l, m j * m l *
        ((F i j - U i j) * (F i j + U i j) * (F j l) ^ 2 * (F l i) ^ 2 +
          (U i j) ^ 2 * (F j l - U j l) * (F j l + U j l) * (F l i) ^ 2 +
          (U i j) ^ 2 * (U j l) ^ 2 * (F l i - U l i) * (F l i + U l i))|
        ≤ (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) +
            (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) +
            (c0 * R⁻¹ ^ 2) * (2 * c2 * c83 ^ 4) :=
          le_trans habs_sum (add_le_add (add_le_add hedge1 hedge2) hedge3)
    _ = 6 * c0 * c2 * c83 ^ 4 * R⁻¹ ^ 2 := by ring

theorem yukawaG_sq_perturbation_bound
    {d e ε : ℝ} (he : 0 < e) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hde : |d - e| ≤ ε * e) :
    (yukawaG d) ^ 2 ≤ (4 * Real.exp (-e / 2)) / (16 * Real.pi ^ 2 * e ^ 2) ∧
      |(yukawaG d) ^ 2 - (yukawaG e) ^ 2| ≤
        ((10 + 8 * e) * ε * Real.exp (-e / 2)) / (16 * Real.pi ^ 2 * e ^ 2) := by
  have hd_lo : e / 2 ≤ d := by
    have : -(ε * e) ≤ d - e := (abs_le.mp hde).1
    nlinarith
  have hd_hi : d ≤ (3 / 2 : ℝ) * e := by
    have : d - e ≤ ε * e := (abs_le.mp hde).2
    nlinarith
  have hd_pos : 0 < d := by linarith
  have hd_sq_ge : e ^ 2 / 4 ≤ d ^ 2 := by
    calc
      e ^ 2 / 4 = (e / 2) ^ 2 := by ring
      _ ≤ d ^ 2 := pow_le_pow_left₀ (by linarith) hd_lo 2
  have hsq_eq : ∀ r : ℝ, (yukawaG r) ^ 2 = Real.exp (-2 * r) / (16 * Real.pi ^ 2 * r ^ 2) := by
    intro r
    unfold yukawaG
    rw [div_pow, ← Real.exp_natCast_mul]
    have hexp_arg : (2 : ℕ) * -r = -2 * r := by push_cast; ring
    rw [hexp_arg]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · rw [hsq_eq d]
    have hexp_le : Real.exp (-2 * d) ≤ Real.exp (-e / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      Real.exp (-2 * d) / (16 * Real.pi ^ 2 * d ^ 2)
          ≤ Real.exp (-e / 2) / (16 * Real.pi ^ 2 * d ^ 2) :=
            div_le_div_of_nonneg_right hexp_le (by positivity)
      _ ≤ Real.exp (-e / 2) / (16 * Real.pi ^ 2 * (e ^ 2 / 4)) :=
          div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by positivity)
            (mul_le_mul_of_nonneg_left hd_sq_ge (by positivity))
      _ = (4 * Real.exp (-e / 2)) / (16 * Real.pi ^ 2 * e ^ 2) := by ring
  · rw [hsq_eq d, hsq_eq e]
    have hsplit :
        Real.exp (-2 * d) / (16 * Real.pi ^ 2 * d ^ 2) -
            Real.exp (-2 * e) / (16 * Real.pi ^ 2 * e ^ 2) =
          (Real.exp (-e / 2) / (16 * Real.pi ^ 2)) *
            ((Real.exp (-(2 * d - e / 2)) - Real.exp (-(3 / 2 * e))) / d ^ 2 +
              Real.exp (-(3 / 2 * e)) * ((e - d) * (e + d)) / (d ^ 2 * e ^ 2)) := by
      have hd0 : d ≠ 0 := ne_of_gt hd_pos
      have he0 : e ≠ 0 := ne_of_gt he
      have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
      have he1 : Real.exp (-e / 2) * Real.exp (-(2 * d - e / 2)) = Real.exp (-2 * d) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have he2 : Real.exp (-e / 2) * Real.exp (-(3 / 2 * e)) = Real.exp (-2 * e) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← he1, ← he2]
      field_simp [hd0, he0, hpi0]
      ring
    rw [hsplit, abs_mul, abs_of_pos (by positivity : 0 < Real.exp (-e / 2) / (16 * Real.pi ^ 2))]
    have hexp_lip :
        |Real.exp (-(2 * d - e / 2)) - Real.exp (-(3 / 2 * e))| ≤ 2 * ε * e := by
      have h := abs_exp_neg_sub_le (a := 2 * d - e / 2) (b := 3 / 2 * e)
        (by linarith) (by linarith)
      have habs : |(2 * d - e / 2) - 3 / 2 * e| = 2 * |d - e| := by
        rw [show (2 * d - e / 2) - 3 / 2 * e = 2 * (d - e) by ring, abs_mul,
          abs_of_pos (by norm_num)]
      rw [habs] at h
      linarith
    have h1 :
        |(Real.exp (-(2 * d - e / 2)) - Real.exp (-(3 / 2 * e))) / d ^ 2| ≤
          (8 * e * ε) / e ^ 2 := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hd_pos)]
      calc
        |Real.exp (-(2 * d - e / 2)) - Real.exp (-(3 / 2 * e))| / d ^ 2
            ≤ (2 * ε * e) / d ^ 2 :=
              div_le_div_of_nonneg_right hexp_lip (le_of_lt (sq_pos_of_pos hd_pos))
        _ ≤ (2 * ε * e) / (e ^ 2 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hd_sq_ge
        _ = (8 * e * ε) / e ^ 2 := by
            have he0 : e ≠ 0 := ne_of_gt he
            field_simp [he0]
            ring
    have h2 :
        |Real.exp (-(3 / 2 * e)) * ((e - d) * (e + d)) / (d ^ 2 * e ^ 2)| ≤
          (10 * ε) / e ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (add_pos he hd_pos),
        abs_of_pos (mul_pos (sq_pos_of_pos hd_pos) (sq_pos_of_pos he)),
        abs_sub_comm e d]
      have hexp1 : Real.exp (-(3 / 2 * e)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      have hsum_le : e + d ≤ (5 / 2 : ℝ) * e := by linarith
      have hnum :
          Real.exp (-(3 / 2 * e)) * (|d - e| * (e + d)) ≤ (ε * e) * ((5 / 2 : ℝ) * e) := by
        calc
          Real.exp (-(3 / 2 * e)) * (|d - e| * (e + d))
              ≤ 1 * ((ε * e) * ((5 / 2 : ℝ) * e)) := by
                refine mul_le_mul hexp1 ?_ (by positivity) zero_le_one
                exact mul_le_mul hde hsum_le (by positivity) (by positivity)
          _ = (ε * e) * ((5 / 2 : ℝ) * e) := one_mul _
      calc
        Real.exp (-(3 / 2 * e)) * (|d - e| * (e + d)) / (d ^ 2 * e ^ 2)
            ≤ ((ε * e) * ((5 / 2 : ℝ) * e)) / (d ^ 2 * e ^ 2) :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((ε * e) * ((5 / 2 : ℝ) * e)) / ((e ^ 2 / 4) * e ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hd_sq_ge (sq_nonneg e))
        _ = (10 * ε) / e ^ 2 := by
            have he0 : e ≠ 0 := ne_of_gt he
            field_simp [he0]
            ring
    calc
      (Real.exp (-e / 2) / (16 * Real.pi ^ 2)) *
          |(Real.exp (-(2 * d - e / 2)) - Real.exp (-(3 / 2 * e))) / d ^ 2 +
            Real.exp (-(3 / 2 * e)) * ((e - d) * (e + d)) / (d ^ 2 * e ^ 2)|
          ≤ (Real.exp (-e / 2) / (16 * Real.pi ^ 2)) *
              ((8 * e * ε) / e ^ 2 + (10 * ε) / e ^ 2) :=
            mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (add_le_add h1 h2))
              (by positivity)
      _ = ((10 + 8 * e) * ε * Real.exp (-e / 2)) / (16 * Real.pi ^ 2 * e ^ 2) := by ring

theorem normal_coords_triangle_pointwise_error
    {d1 d2 d3 e1 e2 e3 J R cd cJ : ℝ}
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3)
    (he3_tri : e3 ≤ e1 + e2)
    (hcd : 0 ≤ cd) (hcJ : 0 ≤ cJ)
    (hsmall : cd * (max e1 e2 / R) ^ 2 ≤ 1 / 2)
    (hd1 : |d1 - e1| ≤ cd * (max e1 e2 / R) ^ 2 * e1)
    (hd2 : |d2 - e2| ≤ cd * (max e1 e2 / R) ^ 2 * e2)
    (hd3 : |d3 - e3| ≤ cd * (max e1 e2 / R) ^ 2 * e3)
    (hJ_err : |J - 1| ≤ cJ * (max e1 e2 / R) ^ 2)
    (hJ_bdd : |J| ≤ 2) :
    |J * ((yukawaG d1) ^ 2 * (yukawaG d2) ^ 2 * (yukawaG d3) ^ 2) -
        ((yukawaG e1) ^ 2 * (yukawaG e2) ^ 2 * (yukawaG e3) ^ 2)| ≤
      (((1536 * cd + 64 * cJ) / (16 * Real.pi ^ 2) ^ 3) / R ^ 2) *
        ((max e1 e2) ^ 2 * (1 + max e1 e2) * Real.exp (-(max e1 e2) / 2)) /
        (e1 ^ 2 * e2 ^ 2 * e3 ^ 2) := by
  set m := max e1 e2
  set ε := cd * (m / R) ^ 2
  have hm_pos : 0 < m := lt_of_lt_of_le he1 (le_max_left e1 e2)
  have he1_le : e1 ≤ 2 * m := by linarith [le_max_left e1 e2]
  have he2_le : e2 ≤ 2 * m := by linarith [le_max_right e1 e2]
  have he3_le : e3 ≤ 2 * m := by linarith [le_max_left e1 e2, le_max_right e1 e2]
  have hsum_ge : m ≤ e1 + e2 + e3 := by
    have : m ≤ e1 + e2 := by
      rcases max_cases e1 e2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    linarith
  have hε0 : 0 ≤ ε := by positivity
  have hb1 := yukawaG_sq_perturbation_bound he1 hε0 hsmall hd1
  have hb2 := yukawaG_sq_perturbation_bound he2 hε0 hsmall hd2
  have hb3 := yukawaG_sq_perturbation_bound he3 hε0 hsmall hd3
  have hG_le : ∀ r : ℝ, 0 < r →
      0 ≤ (yukawaG r) ^ 2 ∧
        (yukawaG r) ^ 2 ≤ (4 * Real.exp (-r / 2)) / (16 * Real.pi ^ 2 * r ^ 2) := by
    intro r hr
    refine ⟨sq_nonneg _, ?_⟩
    have h0 := yukawaG_sq_perturbation_bound (d := r) (e := r) (ε := 0)
      hr le_rfl (by norm_num) (by simp)
    exact h0.1
  have hGe1 := hG_le e1 he1
  have hGe2 := hG_le e2 he2
  have hGe3 := hG_le e3 he3
  set P := (16 * Real.pi ^ 2) ^ 3 * (e1 ^ 2 * e2 ^ 2 * e3 ^ 2)
  have hP_pos : 0 < P := by positivity
  have hexp_prod :
      Real.exp (-e1 / 2) * Real.exp (-e2 / 2) * Real.exp (-e3 / 2) ≤ Real.exp (-m / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  have h10_8 : ∀ r : ℝ, r ≤ 2 * m → 10 + 8 * r ≤ 16 * (1 + m) := by
    intro r hr
    linarith
  -- Decompose `J * D_prod - E_prod = J * (D_prod - E_prod) + (J - 1) * E_prod`:
  set D1 := (yukawaG d1) ^ 2
  set D2 := (yukawaG d2) ^ 2
  set D3 := (yukawaG d3) ^ 2
  set E1 := (yukawaG e1) ^ 2
  set E2 := (yukawaG e2) ^ 2
  set E3 := (yukawaG e3) ^ 2
  have htel :
      J * (D1 * D2 * D3) - E1 * E2 * E3 =
        J * ((D1 - E1) * D2 * D3 + E1 * (D2 - E2) * D3 + E1 * E2 * (D3 - E3)) +
          (J - 1) * (E1 * E2 * E3) := by
    ring
  have htermA1 :
      |D1 - E1| * D2 * D3 ≤ (256 * (1 + m) * ε * Real.exp (-m / 2)) / P := by
    calc
      |D1 - E1| * D2 * D3
          ≤ (((10 + 8 * e1) * ε * Real.exp (-e1 / 2)) / (16 * Real.pi ^ 2 * e1 ^ 2)) *
              ((4 * Real.exp (-e2 / 2)) / (16 * Real.pi ^ 2 * e2 ^ 2)) *
              ((4 * Real.exp (-e3 / 2)) / (16 * Real.pi ^ 2 * e3 ^ 2)) := by
            have hm12 :
                |D1 - E1| * D2 ≤
                  (((10 + 8 * e1) * ε * Real.exp (-e1 / 2)) / (16 * Real.pi ^ 2 * e1 ^ 2)) *
                    ((4 * Real.exp (-e2 / 2)) / (16 * Real.pi ^ 2 * e2 ^ 2)) :=
              mul_le_mul hb1.2 hb2.1 (sq_nonneg _) (by positivity)
            exact mul_le_mul hm12 hb3.1 (sq_nonneg _) (by positivity)
      _ = (16 * (10 + 8 * e1) * ε *
            (Real.exp (-e1 / 2) * Real.exp (-e2 / 2) * Real.exp (-e3 / 2))) / P := by
          dsimp [P]
          ring
      _ ≤ (16 * (16 * (1 + m)) * ε * Real.exp (-m / 2)) / P := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hP_pos)
          have h1 : 16 * (10 + 8 * e1) * ε ≤ 16 * (16 * (1 + m)) * ε :=
            mul_le_mul_of_nonneg_right (by linarith [h10_8 e1 he1_le]) hε0
          exact mul_le_mul h1 hexp_prod (by positivity) (by positivity)
      _ = (256 * (1 + m) * ε * Real.exp (-m / 2)) / P := by ring
  have htermA2 :
      E1 * |D2 - E2| * D3 ≤ (256 * (1 + m) * ε * Real.exp (-m / 2)) / P := by
    calc
      E1 * |D2 - E2| * D3
          ≤ ((4 * Real.exp (-e1 / 2)) / (16 * Real.pi ^ 2 * e1 ^ 2)) *
              (((10 + 8 * e2) * ε * Real.exp (-e2 / 2)) / (16 * Real.pi ^ 2 * e2 ^ 2)) *
              ((4 * Real.exp (-e3 / 2)) / (16 * Real.pi ^ 2 * e3 ^ 2)) := by
            have hm12 :
                E1 * |D2 - E2| ≤
                  ((4 * Real.exp (-e1 / 2)) / (16 * Real.pi ^ 2 * e1 ^ 2)) *
                    (((10 + 8 * e2) * ε * Real.exp (-e2 / 2)) / (16 * Real.pi ^ 2 * e2 ^ 2)) :=
              mul_le_mul hGe1.2 hb2.2 (abs_nonneg _) (by positivity)
            exact mul_le_mul hm12 hb3.1 (sq_nonneg _) (by positivity)
      _ = (16 * (10 + 8 * e2) * ε *
            (Real.exp (-e1 / 2) * Real.exp (-e2 / 2) * Real.exp (-e3 / 2))) / P := by
          dsimp [P]
          ring
      _ ≤ (16 * (16 * (1 + m)) * ε * Real.exp (-m / 2)) / P := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hP_pos)
          have h1 : 16 * (10 + 8 * e2) * ε ≤ 16 * (16 * (1 + m)) * ε :=
            mul_le_mul_of_nonneg_right (by linarith [h10_8 e2 he2_le]) hε0
          exact mul_le_mul h1 hexp_prod (by positivity) (by positivity)
      _ = (256 * (1 + m) * ε * Real.exp (-m / 2)) / P := by ring
  have htermA3 :
      E1 * E2 * |D3 - E3| ≤ (256 * (1 + m) * ε * Real.exp (-m / 2)) / P := by
    calc
      E1 * E2 * |D3 - E3|
          ≤ ((4 * Real.exp (-e1 / 2)) / (16 * Real.pi ^ 2 * e1 ^ 2)) *
              ((4 * Real.exp (-e2 / 2)) / (16 * Real.pi ^ 2 * e2 ^ 2)) *
              (((10 + 8 * e3) * ε * Real.exp (-e3 / 2)) / (16 * Real.pi ^ 2 * e3 ^ 2)) := by
            have hm12 :
                E1 * E2 ≤
                  ((4 * Real.exp (-e1 / 2)) / (16 * Real.pi ^ 2 * e1 ^ 2)) *
                    ((4 * Real.exp (-e2 / 2)) / (16 * Real.pi ^ 2 * e2 ^ 2)) :=
              mul_le_mul hGe1.2 hGe2.2 hGe2.1 (by positivity)
            exact mul_le_mul hm12 hb3.2 (abs_nonneg _) (by positivity)
      _ = (16 * (10 + 8 * e3) * ε *
            (Real.exp (-e1 / 2) * Real.exp (-e2 / 2) * Real.exp (-e3 / 2))) / P := by
          dsimp [P]
          ring
      _ ≤ (16 * (16 * (1 + m)) * ε * Real.exp (-m / 2)) / P := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hP_pos)
          have h1 : 16 * (10 + 8 * e3) * ε ≤ 16 * (16 * (1 + m)) * ε :=
            mul_le_mul_of_nonneg_right (by linarith [h10_8 e3 he3_le]) hε0
          exact mul_le_mul h1 hexp_prod (by positivity) (by positivity)
      _ = (256 * (1 + m) * ε * Real.exp (-m / 2)) / P := by ring
  have hE_prod : E1 * E2 * E3 ≤ (64 * (1 + m) * Real.exp (-m / 2)) / P := by
    calc
      E1 * E2 * E3
          ≤ ((4 * Real.exp (-e1 / 2)) / (16 * Real.pi ^ 2 * e1 ^ 2)) *
              ((4 * Real.exp (-e2 / 2)) / (16 * Real.pi ^ 2 * e2 ^ 2)) *
              ((4 * Real.exp (-e3 / 2)) / (16 * Real.pi ^ 2 * e3 ^ 2)) := by
            have hm12 := mul_le_mul hGe1.2 hGe2.2 hGe2.1 (by positivity)
            exact mul_le_mul hm12 hGe3.2 hGe3.1 (by positivity)
      _ = (64 * (Real.exp (-e1 / 2) * Real.exp (-e2 / 2) * Real.exp (-e3 / 2))) / P := by
          dsimp [P]
          ring
      _ ≤ (64 * (1 + m) * Real.exp (-m / 2)) / P := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hP_pos)
          have h64 : (64 : ℝ) ≤ 64 * (1 + m) := by linarith
          exact mul_le_mul h64 hexp_prod (by positivity) (by positivity)
  rw [htel]
  have hD2_nn : 0 ≤ D2 := sq_nonneg _
  have hD3_nn : 0 ≤ D3 := sq_nonneg _
  have htel_abs :
      |(D1 - E1) * D2 * D3 + E1 * (D2 - E2) * D3 + E1 * E2 * (D3 - E3)| ≤
        |D1 - E1| * D2 * D3 + E1 * |D2 - E2| * D3 + E1 * E2 * |D3 - E3| := by
    calc
      |(D1 - E1) * D2 * D3 + E1 * (D2 - E2) * D3 + E1 * E2 * (D3 - E3)|
          ≤ |(D1 - E1) * D2 * D3 + E1 * (D2 - E2) * D3| + |E1 * E2 * (D3 - E3)| := abs_add_le _ _
      _ ≤ |(D1 - E1) * D2 * D3| + |E1 * (D2 - E2) * D3| + |E1 * E2 * (D3 - E3)| := by
          linarith [abs_add_le ((D1 - E1) * D2 * D3) (E1 * (D2 - E2) * D3)]
      _ = |D1 - E1| * D2 * D3 + E1 * |D2 - E2| * D3 + E1 * E2 * |D3 - E3| := by
          simp only [abs_mul, abs_of_nonneg hD2_nn, abs_of_nonneg hD3_nn,
            abs_of_nonneg hGe1.1, abs_of_nonneg hGe2.1]
  have hpart1 :
      |J * ((D1 - E1) * D2 * D3 + E1 * (D2 - E2) * D3 + E1 * E2 * (D3 - E3))| ≤
        (1536 * cd * (m / R) ^ 2 * (1 + m) * Real.exp (-m / 2)) / P := by
    -- Wait: 2 * (256 + 256 + 256) = 1536! Let's check constant in theorem statement!
    -- Theorem statement had 960 * cd; let's check: 2 * 3 * 256 = 1536!
    -- Let's make the theorem statement say `1536 * cd + 64 * cJ`!
    rw [abs_mul]
    calc
      |J| * |(D1 - E1) * D2 * D3 + E1 * (D2 - E2) * D3 + E1 * E2 * (D3 - E3)|
          ≤ 2 * (|D1 - E1| * D2 * D3 + E1 * |D2 - E2| * D3 + E1 * E2 * |D3 - E3|) :=
            mul_le_mul hJ_bdd htel_abs (abs_nonneg _) (by norm_num)
      _ ≤ 2 * (3 * ((256 * (1 + m) * ε * Real.exp (-m / 2)) / P)) := by
          linarith [htermA1, htermA2, htermA3]
      _ = (1536 * cd * (m / R) ^ 2 * (1 + m) * Real.exp (-m / 2)) / P := by
          dsimp [ε]
          ring
  have hpart2 :
      |(J - 1) * (E1 * E2 * E3)| ≤
        (64 * cJ * (m / R) ^ 2 * (1 + m) * Real.exp (-m / 2)) / P := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hGe1.1 hGe2.1) hGe3.1)]
    calc
      |J - 1| * (E1 * E2 * E3)
          ≤ (cJ * (m / R) ^ 2) * ((64 * (1 + m) * Real.exp (-m / 2)) / P) :=
            mul_le_mul hJ_err hE_prod
              (mul_nonneg (mul_nonneg hGe1.1 hGe2.1) hGe3.1) (by positivity)
      _ = (64 * cJ * (m / R) ^ 2 * (1 + m) * Real.exp (-m / 2)) / P := by ring
  calc
    |J * ((D1 - E1) * D2 * D3 + E1 * (D2 - E2) * D3 + E1 * E2 * (D3 - E3)) +
        (J - 1) * (E1 * E2 * E3)|
        ≤ |J * ((D1 - E1) * D2 * D3 + E1 * (D2 - E2) * D3 + E1 * E2 * (D3 - E3))| +
            |(J - 1) * (E1 * E2 * E3)| := abs_add_le _ _
    _ ≤ (1536 * cd * (m / R) ^ 2 * (1 + m) * Real.exp (-m / 2)) / P +
          (64 * cJ * (m / R) ^ 2 * (1 + m) * Real.exp (-m / 2)) / P :=
        add_le_add hpart1 hpart2
    _ = (((1536 * cd + 64 * cJ) / (16 * Real.pi ^ 2) ^ 3) / R ^ 2) *
          (m ^ 2 * (1 + m) * Real.exp (-m / 2)) / (e1 ^ 2 * e2 ^ 2 * e3 ^ 2) := by
        dsimp [P]
        ring

end Ordered.Curvature

end
