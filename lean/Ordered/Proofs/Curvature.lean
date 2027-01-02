-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Curvature.Transport
public import Ordered.Proofs.Curvature.Convergence
public import Ordered.Proofs.Curvature.KernelEstimates

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section

noncomputable section

namespace Ordered.Curvature

/-! ## 1. Explicit Kernel Assumptions for Cylinder vs. Flat Yukawa Reference -/

/-- Explicit kernel bounds relating the mass-one cylinder line covariance `F` (with exclusion
`D > η`) and the unit-mass Euclidean Yukawa covariance `G(z) = e^{-|z|} / (4π |z|)` (with exclusion
`|z| > η`) at sphere radius `R ≥ 1` (the paper §11 Lemma `fp:main` and §19 Lemma `curv:cost`). -/
structure CylinderCurvatureKernelBounds (F G : LocalRows) (R : ℝ) where
  /-- Finite-part diagonal shift `B_R(1)` at unit dilation. -/
  BR1 : ℝ
  /-- Finite-part cubic integral shift `J_R(1)` at unit dilation. -/
  JR1 : ℝ
  /-- Constant `c_{fp}` in Lemma `fp:main`: `|B_R(1)| + |J_R(1)| ≤ c_{fp} R^{-2}`. -/
  cfp : ℝ
  /-- Constant `c_{fourth}` in `|h_G - h_F - 4 B_R(1) j_F| ≤ c_{fourth} R^{-2}`. -/
  cFourth : ℝ
  /-- Constant `c_{tri}` in `|t_F - t_G| ≤ c_{tri} R^{-2}`. -/
  cTri : ℝ
  hR : 1 ≤ R
  hcfp_nonneg : 0 ≤ cfp
  hcFourth_nonneg : 0 ≤ cFourth
  hcTri_nonneg : 0 ≤ cTri
  /-- Regularized unit-dilation diagonal difference `γ_G - γ_F = B_R(1)` (so at physical dilation
  `p`, `γ_M - γ_K = B_R(1) / p`). -/
  hdiag : G.γ - F.γ = BR1
  /-- Cube-row difference `j_G - j_F = J_R(1)` (`j_M - j_K = J_R(1)`). -/
  hcube : G.j - F.j = JR1
  /-- Finite-part curvature decay from Lemma `fp:main`. -/
  hfp_bound : |BR1| + |JR1| ≤ cfp * R⁻¹ ^ 2

  hfourth_bound : |G.h - F.h - 4 * BR1 * F.j| ≤ cFourth * R⁻¹ ^ 2

  htri_bound : |F.t - G.t| ≤ cTri * R⁻¹ ^ 2

def CylinderCurvatureKernelBounds.ofChordKernelU
    (F U G : LocalRows) (R BR1 JR1 cfp cUF4 cUG4 cFUtri cUGtri : ℝ)
    (hR : 1 ≤ R)
    (hcfp : 0 ≤ cfp) (hcUF4 : 0 ≤ cUF4) (hcUG4 : 0 ≤ cUG4)
    (hcFUtri : 0 ≤ cFUtri) (hcUGtri : 0 ≤ cUGtri)
    (hdiag : G.γ - F.γ = BR1)
    (hcube : G.j - F.j = JR1)
    (hfp : |BR1| + |JR1| ≤ cfp * R⁻¹ ^ 2)
    (hUF_fourth : |U.h - F.h - 4 * BR1 * F.j| ≤ cUF4 * R⁻¹ ^ 2)
    (hUG_fourth : |G.h - U.h| ≤ cUG4 * R⁻¹ ^ 2)
    (hFU_tri : |F.t - U.t| ≤ cFUtri * R⁻¹ ^ 2)
    (hUG_tri : |U.t - G.t| ≤ cUGtri * R⁻¹ ^ 2) :
    CylinderCurvatureKernelBounds F G R where
  BR1 := BR1
  JR1 := JR1
  cfp := cfp
  cFourth := cUF4 + cUG4
  cTri := cFUtri + cUGtri
  hR := hR
  hcfp_nonneg := hcfp
  hcFourth_nonneg := add_nonneg hcUF4 hcUG4
  hcTri_nonneg := add_nonneg hcFUtri hcUGtri
  hdiag := hdiag
  hcube := hcube
  hfp_bound := hfp
  hfourth_bound := by
    have hsplit : G.h - F.h - 4 * BR1 * F.j = (G.h - U.h) + (U.h - F.h - 4 * BR1 * F.j) := by
      ring
    rw [hsplit]
    calc
      |(G.h - U.h) + (U.h - F.h - 4 * BR1 * F.j)|
          ≤ |G.h - U.h| + |U.h - F.h - 4 * BR1 * F.j| := abs_add_le _ _
      _ ≤ cUG4 * R⁻¹ ^ 2 + cUF4 * R⁻¹ ^ 2 := add_le_add hUG_fourth hUF_fourth
      _ = (cUF4 + cUG4) * R⁻¹ ^ 2 := by ring
  htri_bound := by
    have hsplit : F.t - G.t = (F.t - U.t) + (U.t - G.t) := by ring
    rw [hsplit]
    calc
      |(F.t - U.t) + (U.t - G.t)| ≤ |F.t - U.t| + |U.t - G.t| := abs_add_le _ _
      _ ≤ cFUtri * R⁻¹ ^ 2 + cUGtri * R⁻¹ ^ 2 := add_le_add hFU_tri hUG_tri
      _ = (cFUtri + cUGtri) * R⁻¹ ^ 2 := by ring

/-- Exact chart quadratic parameter `b(a, p)` packaged directly from `(R, λ, μ, B_R(1), J_R(1), p, a)`. -/
def exactChartB (R lam mu BR1 JR1 p a : ℝ) : ℝ :=
  chartQuadraticB R p
    (cylinderResidualMass R lam mu
      (BR1 + (1 - a) / (4 * Real.pi))
      (JR1 - Real.log a / (16 * Real.pi ^ 2)) a)

/-- Flat intermediate quadratic parameter `b_M(a, p) = (1 + d_∞(a)) / (2 p^2) - 1 / 2`
(independent of `R`, `B_R(1)`, and `J_R(1)`). -/
def exactFlatBM (lam mu p a : ℝ) : ℝ :=
  flatQuadraticBM p (flatResidualMass lam mu a)

/-! ## 2. Exact Polynomial Decomposition Through `M` and `p^3` Measure Cancellations -/

/-- At physical dilation `p ≠ 0`, `M = physicalRows G p` and `K = physicalRows F p` satisfy
`M.γ - K.γ = (G.γ - F.γ) / p` and `M.j - K.j = G.j - F.j`, so `transferResidual K M` produces
the `R`-independent flat quadratic coefficient `exactFlatBM lam mu p a`. -/
theorem transferResidual_physicalRows_to_flatBM
    (F G : LocalRows) {R lam mu BR1 JR1 p a : ℝ} (hp : p ≠ 0)
    (hdiag : G.γ - F.γ = BR1) (hcube : G.j - F.j = JR1) :
    transferResidual (physicalRows F p) (physicalRows G p) (lam * a / p)
        (exactChartB R lam mu BR1 JR1 p a) =
      exactFlatBM lam mu p a := by
  unfold exactChartB exactFlatBM
  refine exact_bM_cancellation (physicalRows F p) (physicalRows G p) hp ?_ ?_
  · unfold physicalRows
    dsimp
    rw [← sub_div, hdiag]
  · unfold physicalRows
    dsimp
    exact hcube

/-- **End-to-end single-profile transport decomposition through `M` (`§18.3` + `§19`)**:
for any target flat convention `E`, the exact scalar transport `S(K, E; k, b)` equals the curvature
cost `S(K, M; k, b)` plus the `R`-independent flat transport `S(M, E; k, b_M)`. -/
theorem transport_through_flat_reference
    (F G E : LocalRows) {R lam mu BR1 JR1 p a : ℝ} (hp : p ≠ 0)
    (hdiag : G.γ - F.γ = BR1) (hcube : G.j - F.j = JR1) :
    scalarTransport (physicalRows F p) E (lam * a / p) (exactChartB R lam mu BR1 JR1 p a) =
      scalarTransport (physicalRows F p) (physicalRows G p) (lam * a / p)
          (exactChartB R lam mu BR1 JR1 p a) +
        scalarTransport (physicalRows G p) E (lam * a / p) (exactFlatBM lam mu p a) := by
  rw [← transferResidual_physicalRows_to_flatBM F G hp hdiag hcube]
  exact (scalarTransport_trans (physicalRows F p) (physicalRows G p) E
    (lam * a / p) (exactChartB R lam mu BR1 JR1 p a)).symm

/-- **Two-profile replacement identity (`§19`, Lemma `curv:cost`)**:
replacing the exact change `K → E` by the flat change `M → E` in a comparison between two profiles
`a_2` and `a_1` leaves **purely** `S(K, M; k_2, b_2) - S(K, M; k_1, b_1)`. -/
theorem two_profile_curvature_replacement_diff
    (F G E : LocalRows) {R lam mu BR1 JR1 p a1 a2 : ℝ} (hp : p ≠ 0)
    (hdiag : G.γ - F.γ = BR1) (hcube : G.j - F.j = JR1) :
    (scalarTransport (physicalRows F p) E (lam * a2 / p) (exactChartB R lam mu BR1 JR1 p a2) -
        scalarTransport (physicalRows F p) E (lam * a1 / p) (exactChartB R lam mu BR1 JR1 p a1)) -
      (scalarTransport (physicalRows G p) E (lam * a2 / p) (exactFlatBM lam mu p a2) -
        scalarTransport (physicalRows G p) E (lam * a1 / p) (exactFlatBM lam mu p a1)) =
      scalarTransport (physicalRows F p) (physicalRows G p) (lam * a2 / p)
          (exactChartB R lam mu BR1 JR1 p a2) -
        scalarTransport (physicalRows F p) (physicalRows G p) (lam * a1 / p)
          (exactChartB R lam mu BR1 JR1 p a1) := by
  rw [transport_through_flat_reference F G E (a := a2) hp hdiag hcube,
    transport_through_flat_reference F G E (a := a1) hp hdiag hcube]
  ring

/-- Single-profile `p^3` measure-rescaled curvature density `S(K, M; k, b) * p^3` (`dm = p^3 dc`):
all negative powers of `p` cancel identically. -/
theorem curvature_density_mul_p3
    (F G : LocalRows) {R lam p a dRa : ℝ} (hp : p ≠ 0) :
    scalarTransport (physicalRows F p) (physicalRows G p) (lam * a / p)
        (chartQuadraticB R p dRa) * p ^ 3 =
      -3 * lam * a * (G.γ - F.γ) ^ 2 -
        ((1 - 1 / (4 * R ^ 2) + dRa - p ^ 2) / 2) * (G.γ - F.γ) +
        12 * (lam * a) ^ 2 * (G.h - F.h - 4 * (G.γ - F.γ) * F.j) +
        288 * (lam * a) ^ 3 * (F.t - G.t) := by
  unfold scalarTransport physicalRows chartQuadraticB
  dsimp
  field_simp [hp]

/-- **Exact `p`-independence of two-profile curvature cost in cylinder volume `dc = p^{-3} dm`**:
multiplying `S(K, M; k_2, b_2) - S(K, M; k_1, b_1)` by `p^3` cancels **every** occurrence of the
chart dilation `p` (as well as `1 - 1 / (4 R^2)`). -/
theorem two_profile_curvature_density_mul_p3_p_independent
    (F G : LocalRows) {R lam p a1 a2 dRa1 dRa2 : ℝ} (hp : p ≠ 0) :
    (scalarTransport (physicalRows F p) (physicalRows G p) (lam * a2 / p)
          (chartQuadraticB R p dRa2) -
        scalarTransport (physicalRows F p) (physicalRows G p) (lam * a1 / p)
          (chartQuadraticB R p dRa1)) * p ^ 3 =
      -3 * lam * (a2 - a1) * (G.γ - F.γ) ^ 2 -
        ((dRa2 - dRa1) / 2) * (G.γ - F.γ) +
        12 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * (G.h - F.h - 4 * (G.γ - F.γ) * F.j) +
        288 * lam ^ 3 * (a2 ^ 3 - a1 ^ 3) * (F.t - G.t) := by
  rw [sub_mul, curvature_density_mul_p3 F G hp, curvature_density_mul_p3 F G hp]
  ring

/-! ## 3. Lemma 19.1 (`\label{curv:cost}`): Pointwise `O(R^{-2})` Curvature Cost -/

/-- Explicit upper bound on `|d_∞(a)|` over a compact positive interval `a ∈ [a_-, a_+]`. -/
def flatResidualMassBound (lam mu aMin aMax : ℝ) : ℝ :=
  1 + aMax ^ 2 * (1 + |mu|) + (3 * |lam| / Real.pi) * aMax * (1 + aMax) +
    (6 * lam ^ 2 / Real.pi ^ 2) * aMax ^ 2 * max |Real.log aMin| |Real.log aMax|

theorem abs_log_le_on_Icc {a aMin aMax : ℝ} (haMin : 0 < aMin)
    (hlo : aMin ≤ a) (hhi : a ≤ aMax) :
    |Real.log a| ≤ max |Real.log aMin| |Real.log aMax| := by
  have ha_pos : 0 < a := lt_of_lt_of_le haMin hlo
  have hlog_lo : Real.log aMin ≤ Real.log a := Real.log_le_log haMin hlo
  have hlog_hi : Real.log a ≤ Real.log aMax := Real.log_le_log ha_pos hhi
  rw [abs_le]
  constructor
  · have : -|Real.log aMin| ≤ Real.log aMin := neg_abs_le _
    linarith [le_max_left |Real.log aMin| |Real.log aMax|]
  · have : Real.log aMax ≤ |Real.log aMax| := le_abs_self _
    linarith [le_max_right |Real.log aMin| |Real.log aMax|]

theorem abs_flatResidualMass_le
    {lam mu a aMin aMax : ℝ} (haMin : 0 < aMin) (hlo : aMin ≤ a) (hhi : a ≤ aMax) :
    |flatResidualMass lam mu a| ≤ flatResidualMassBound lam mu aMin aMax := by
  have ha_pos : 0 < a := lt_of_lt_of_le haMin hlo
  have ha0 : 0 ≤ a := le_of_lt ha_pos
  have haMax0 : 0 ≤ aMax := le_trans ha0 hhi
  have ha2 : a ^ 2 ≤ aMax ^ 2 := pow_le_pow_left₀ ha0 hhi 2
  have hlog := abs_log_le_on_Icc haMin hlo hhi
  unfold flatResidualMass flatResidualMassBound
  have h1 : |-1 + a ^ 2 * (1 + mu)| ≤ 1 + aMax ^ 2 * (1 + |mu|) := by
    calc
      |-1 + a ^ 2 * (1 + mu)| ≤ |-1| + |a ^ 2 * (1 + mu)| := abs_add_le _ _
      _ = 1 + a ^ 2 * |1 + mu| := by simp [abs_mul, abs_of_nonneg (sq_nonneg a)]
      _ ≤ 1 + aMax ^ 2 * (1 + |mu|) := by
          have hmu : |1 + mu| ≤ 1 + |mu| := by
            calc
              |1 + mu| ≤ |(1 : ℝ)| + |mu| := abs_add_le _ _
              _ = 1 + |mu| := by norm_num
          have hmul : a ^ 2 * |1 + mu| ≤ aMax ^ 2 * (1 + |mu|) :=
            mul_le_mul ha2 hmu (abs_nonneg _) (sq_nonneg aMax)
          linarith
  have h2 : |-(3 * lam / Real.pi) * a * (1 - a)| ≤ (3 * |lam| / Real.pi) * aMax * (1 + aMax) := by
    have h1a : |1 - a| ≤ 1 + aMax := by
      calc
        |1 - a| ≤ |(1 : ℝ)| + |a| := abs_sub _ _
        _ = 1 + a := by rw [abs_one, abs_of_nonneg ha0]
        _ ≤ 1 + aMax := by linarith
    calc
      |-(3 * lam / Real.pi) * a * (1 - a)|
          = (3 * |lam| / Real.pi) * a * |1 - a| := by
            rw [abs_mul, abs_mul, abs_neg, abs_div, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos Real.pi_pos, abs_of_nonneg ha0]
      _ ≤ (3 * |lam| / Real.pi) * aMax * (1 + aMax) := by
          have hleft : (3 * |lam| / Real.pi) * a ≤ (3 * |lam| / Real.pi) * aMax :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
          exact mul_le_mul hleft h1a (abs_nonneg _) (by positivity)
  have h3 :
      |(6 * lam ^ 2 / Real.pi ^ 2) * a ^ 2 * Real.log a| ≤
        (6 * lam ^ 2 / Real.pi ^ 2) * aMax ^ 2 * max |Real.log aMin| |Real.log aMax| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * lam ^ 2 / Real.pi ^ 2),
      abs_of_nonneg (sq_nonneg a)]
    have hleft : (6 * lam ^ 2 / Real.pi ^ 2) * a ^ 2 ≤ (6 * lam ^ 2 / Real.pi ^ 2) * aMax ^ 2 :=
      mul_le_mul_of_nonneg_left ha2 (by positivity)
    exact mul_le_mul hleft hlog (abs_nonneg _) (by positivity)
  calc
    |-1 + a ^ 2 * (1 + mu) - 3 * lam / Real.pi * a * (1 - a) -
        6 * lam ^ 2 / Real.pi ^ 2 * a ^ 2 * Real.log a|
        ≤ |-1 + a ^ 2 * (1 + mu) + (-(3 * lam / Real.pi) * a * (1 - a))| +
            |(6 * lam ^ 2 / Real.pi ^ 2) * a ^ 2 * Real.log a| := by
          have hrew :
              -1 + a ^ 2 * (1 + mu) - 3 * lam / Real.pi * a * (1 - a) -
                  6 * lam ^ 2 / Real.pi ^ 2 * a ^ 2 * Real.log a =
                (-1 + a ^ 2 * (1 + mu) + (-(3 * lam / Real.pi) * a * (1 - a))) -
                  ((6 * lam ^ 2 / Real.pi ^ 2) * a ^ 2 * Real.log a) := by
            ring
          rw [hrew]
          exact abs_sub _ _
    _ ≤ |-1 + a ^ 2 * (1 + mu)| + |-(3 * lam / Real.pi) * a * (1 - a)| +
          |(6 * lam ^ 2 / Real.pi ^ 2) * a ^ 2 * Real.log a| := by
        linarith [abs_add_le (-1 + a ^ 2 * (1 + mu)) (-(3 * lam / Real.pi) * a * (1 - a))]
    _ ≤ flatResidualMassBound lam mu aMin aMax := by
        unfold flatResidualMassBound
        linarith

/-- Explicit uniform upper bound on `|b(a, p)| = |exactChartB R lam mu BR1 JR1 p a|` for `R ≥ 1`,
`p ∈ [p_-, p_+]`, `a ∈ [a_-, a_+]` when `|BR1| + |JR1| ≤ c_{fp} R^{-2}`. -/
def chartQuadraticBBound (lam mu pMin aMin aMax cfp : ℝ) : ℝ :=
  (1 + 1 / 4 + flatResidualMassBound lam mu aMin aMax +
      (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp)) /
    (2 * pMin ^ 2) + 1 / 2

theorem abs_exactChartB_le
    {R lam mu BR1 JR1 p a pMin aMin aMax cfp : ℝ}
    (hR : 1 ≤ R) (hpMin : 0 < pMin) (haMin : 0 < aMin) (hcfp : 0 ≤ cfp)
    (hp_lo : pMin ≤ p) (ha_lo : aMin ≤ a) (ha_hi : a ≤ aMax)
    (hfp : |BR1| + |JR1| ≤ cfp * R⁻¹ ^ 2) :
    |exactChartB R lam mu BR1 JR1 p a| ≤ chartQuadraticBBound lam mu pMin aMin aMax cfp := by
  have hp_pos : 0 < p := lt_of_lt_of_le hpMin hp_lo
  have ha0 : 0 ≤ a := le_of_lt (lt_of_lt_of_le haMin ha_lo)
  have haMax0 : 0 ≤ aMax := le_trans ha0 ha_hi
  have hRinv2_le : R⁻¹ ^ 2 ≤ 1 := by
    have h1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have h0 : 0 ≤ R⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hR)
    calc
      R⁻¹ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 := one_pow 2
  have hd_diff := cylinderResidualMass_sub_flat_bound (lam := lam) (mu := mu) ha0 ha_hi hfp
  have hd_flat := abs_flatResidualMass_le (lam := lam) (mu := mu) haMin ha_lo ha_hi
  set dRa := cylinderResidualMass R lam mu
    (BR1 + (1 - a) / (4 * Real.pi)) (JR1 - Real.log a / (16 * Real.pi ^ 2)) a
  have hdRa_le :
      |dRa| ≤ flatResidualMassBound lam mu aMin aMax +
        (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp) := by
    have htri : |dRa| ≤ |flatResidualMass lam mu a| + |dRa - flatResidualMass lam mu a| := by
      have : dRa = flatResidualMass lam mu a + (dRa - flatResidualMass lam mu a) := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    have herr1 :
        (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp) * R⁻¹ ^ 2 ≤
          1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp := by
      calc
        (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp) * R⁻¹ ^ 2
            ≤ (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp) * 1 :=
              mul_le_mul_of_nonneg_left hRinv2_le (by positivity)
        _ = 1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp := mul_one _
    linarith
  unfold exactChartB chartQuadraticB chartQuadraticBBound
  have h14R : |1 / (4 * R ^ 2)| ≤ 1 / 4 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (4 * R ^ 2))]
    have : 1 / (4 * R ^ 2) = (1 / 4 : ℝ) * R⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith
  have hnum :
      |1 - 1 / (4 * R ^ 2) + dRa| ≤
        1 + 1 / 4 + flatResidualMassBound lam mu aMin aMax +
          (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp) := by
    calc
      |1 - 1 / (4 * R ^ 2) + dRa| ≤ |1 - 1 / (4 * R ^ 2)| + |dRa| := abs_add_le _ _
      _ ≤ |(1 : ℝ)| + |1 / (4 * R ^ 2)| + |dRa| := by
          linarith [abs_sub (1 : ℝ) (1 / (4 * R ^ 2))]
      _ ≤ 1 + 1 / 4 + (flatResidualMassBound lam mu aMin aMax +
            (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp)) := by
          rw [abs_one]
          linarith
      _ = 1 + 1 / 4 + flatResidualMassBound lam mu aMin aMax +
            (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp) := by ring
  have hp2 : 2 * pMin ^ 2 ≤ 2 * p ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hpMin) hp_lo 2) zero_le_two
  calc
    |(1 - 1 / (4 * R ^ 2) + dRa) / (2 * p ^ 2) - 1 / 2|
        ≤ |(1 - 1 / (4 * R ^ 2) + dRa) / (2 * p ^ 2)| + |(1 / 2 : ℝ)| := abs_sub _ _
    _ = |1 - 1 / (4 * R ^ 2) + dRa| / (2 * p ^ 2) + 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * p ^ 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 + 1 / 4 + flatResidualMassBound lam mu aMin aMax +
            (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp)) / (2 * p ^ 2) +
          1 / 2 := by
        linarith [div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * p ^ 2)]
    _ ≤ (1 + 1 / 4 + flatResidualMassBound lam mu aMin aMax +
            (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp)) / (2 * pMin ^ 2) +
          1 / 2 := by
        have hnum_nn : 0 ≤ 1 + 1 / 4 + flatResidualMassBound lam mu aMin aMax +
            (1 / 4 + (12 * |lam| * aMax + 96 * lam ^ 2 * aMax ^ 2) * cfp) :=
          le_trans (abs_nonneg _) hnum
        linarith [div_le_div_of_nonneg_left hnum_nn (by positivity : 0 < 2 * pMin ^ 2) hp2]

/-- Explicit `R`-independent constant `c` in Lemma 19.1 (`|S(K, M; k, b)| ≤ c R^{-2}`). -/
def curvaturePointwiseConst
    (lam mu pMin aMin aMax cfp cFourth cTri : ℝ) : ℝ :=
  3 * (|lam| * aMax / pMin) * (cfp / pMin) ^ 2 +
    chartQuadraticBBound lam mu pMin aMin aMax cfp * (cfp / pMin) +
    12 * (|lam| * aMax / pMin) ^ 2 * (cFourth / pMin) +
    288 * (|lam| * aMax / pMin) ^ 3 * cTri

theorem curvaturePointwiseConst_nonneg
    {lam mu pMin aMin aMax cfp cFourth cTri : ℝ}
    (hpMin : 0 < pMin) (haMin : 0 < aMin) (haMax : aMin ≤ aMax)
    (hcfp : 0 ≤ cfp) (hcFourth : 0 ≤ cFourth) (hcTri : 0 ≤ cTri) :
    0 ≤ curvaturePointwiseConst lam mu pMin aMin aMax cfp cFourth cTri := by
  have haMax_pos : 0 < aMax := lt_of_lt_of_le haMin haMax
  have hflat_nn : 0 ≤ flatResidualMassBound lam mu aMin aMax := by
    unfold flatResidualMassBound
    have : 0 ≤ max |Real.log aMin| |Real.log aMax| := le_trans (abs_nonneg _) (le_max_left _ _)
    positivity
  have hb_nn : 0 ≤ chartQuadraticBBound lam mu pMin aMin aMax cfp := by
    unfold chartQuadraticBBound
    positivity
  unfold curvaturePointwiseConst
  positivity

theorem curvature_cost_pointwise_bound
    {F G : LocalRows} {R : ℝ} (hb : CylinderCurvatureKernelBounds F G R)
    {lam mu p a pMin pMax aMin aMax : ℝ}
    (hpMin : 0 < pMin) (haMin : 0 < aMin)
    (hp_lo : pMin ≤ p) (_hp_hi : p ≤ pMax)
    (ha_lo : aMin ≤ a) (ha_hi : a ≤ aMax) :
    |scalarTransport (physicalRows F p) (physicalRows G p) (lam * a / p)
        (exactChartB R lam mu hb.BR1 hb.JR1 p a)| ≤
      curvaturePointwiseConst lam mu pMin aMin aMax hb.cfp hb.cFourth hb.cTri * R⁻¹ ^ 2 := by
  have hp_pos : 0 < p := lt_of_lt_of_le hpMin hp_lo
  have ha_pos : 0 < a := lt_of_lt_of_le haMin ha_lo
  have haMax_pos : 0 < aMax := lt_of_lt_of_le ha_pos ha_hi
  have hBR1 : |hb.BR1| ≤ hb.cfp * R⁻¹ ^ 2 := by
    linarith [hb.hfp_bound, abs_nonneg hb.JR1]
  have hRinv2_le : R⁻¹ ^ 2 ≤ 1 := by
    have h1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb.hR
    have h0 : 0 ≤ R⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hb.hR)
    calc
      R⁻¹ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 := one_pow 2
  set K := physicalRows F p
  set M := physicalRows G p
  set k := lam * a / p
  set b := exactChartB R lam mu hb.BR1 hb.JR1 p a
  have hδ_eq : M.γ - K.γ = hb.BR1 / p := by
    dsimp [M, K, physicalRows]
    rw [← sub_div, hb.hdiag]
  have hδ_le : |M.γ - K.γ| ≤ (hb.cfp / pMin) * R⁻¹ ^ 2 := by
    rw [hδ_eq, abs_div, abs_of_pos hp_pos]
    calc
      |hb.BR1| / p ≤ (hb.cfp * R⁻¹ ^ 2) / p :=
        div_le_div_of_nonneg_right hBR1 (le_of_lt hp_pos)
      _ ≤ (hb.cfp * R⁻¹ ^ 2) / pMin :=
        div_le_div_of_nonneg_left (mul_nonneg hb.hcfp_nonneg (sq_nonneg _)) hpMin hp_lo
      _ = (hb.cfp / pMin) * R⁻¹ ^ 2 := by ring
  have hk_le : |k| ≤ |lam| * aMax / pMin := by
    dsimp [k]
    rw [abs_div, abs_mul, abs_of_pos hp_pos, abs_of_pos ha_pos]
    calc
      (|lam| * a) / p ≤ (|lam| * aMax) / p :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_hi (abs_nonneg _))
          (le_of_lt hp_pos)
      _ ≤ (|lam| * aMax) / pMin :=
        div_le_div_of_nonneg_left (by positivity) hpMin hp_lo
  have hb_le : |b| ≤ chartQuadraticBBound lam mu pMin aMin aMax hb.cfp :=
    abs_exactChartB_le hb.hR hpMin haMin hb.hcfp_nonneg hp_lo ha_lo ha_hi hb.hfp_bound
  have hbB_nn : 0 ≤ chartQuadraticBBound lam mu pMin aMin aMax hb.cfp :=
    le_trans (abs_nonneg b) hb_le
  have hfourth_eq : M.h - K.h - 4 * (M.γ - K.γ) * K.j =
      (G.h - F.h - 4 * hb.BR1 * F.j) / p := by
    rw [hδ_eq]
    dsimp [M, K, physicalRows]
    ring
  have hfourth_le : |M.h - K.h - 4 * (M.γ - K.γ) * K.j| ≤ (hb.cFourth / pMin) * R⁻¹ ^ 2 := by
    rw [hfourth_eq, abs_div, abs_of_pos hp_pos]
    calc
      |G.h - F.h - 4 * hb.BR1 * F.j| / p
          ≤ (hb.cFourth * R⁻¹ ^ 2) / p :=
            div_le_div_of_nonneg_right hb.hfourth_bound (le_of_lt hp_pos)
      _ ≤ (hb.cFourth * R⁻¹ ^ 2) / pMin :=
          div_le_div_of_nonneg_left (mul_nonneg hb.hcFourth_nonneg (sq_nonneg _)) hpMin hp_lo
      _ = (hb.cFourth / pMin) * R⁻¹ ^ 2 := by ring
  have htri_le : |K.t - M.t| ≤ hb.cTri * R⁻¹ ^ 2 := by
    dsimp [M, K, physicalRows]
    exact hb.htri_bound
  -- Bound each of the four terms in `scalarTransport K M k b`:
  have ht1 : |-3 * k * (M.γ - K.γ) ^ 2| ≤
      3 * (|lam| * aMax / pMin) * (hb.cfp / pMin) ^ 2 * R⁻¹ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (M.γ - K.γ)), abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hδ2 : (M.γ - K.γ) ^ 2 ≤ (hb.cfp / pMin) ^ 2 * R⁻¹ ^ 2 := by
      have hsq : (M.γ - K.γ) ^ 2 ≤ ((hb.cfp / pMin) * R⁻¹ ^ 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hδ_le 2
      calc
        (M.γ - K.γ) ^ 2 ≤ (hb.cfp / pMin) ^ 2 * (R⁻¹ ^ 2 * R⁻¹ ^ 2) := by
            linarith [show ((hb.cfp / pMin) * R⁻¹ ^ 2) ^ 2 =
              (hb.cfp / pMin) ^ 2 * (R⁻¹ ^ 2 * R⁻¹ ^ 2) by ring]
        _ ≤ (hb.cfp / pMin) ^ 2 * (R⁻¹ ^ 2 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hRinv2_le (sq_nonneg _)) (sq_nonneg _)
        _ = (hb.cfp / pMin) ^ 2 * R⁻¹ ^ 2 := by ring
    calc
      3 * |k| * (M.γ - K.γ) ^ 2
          ≤ 3 * (|lam| * aMax / pMin) * ((hb.cfp / pMin) ^ 2 * R⁻¹ ^ 2) := by
            have hleft : 3 * |k| ≤ 3 * (|lam| * aMax / pMin) :=
              mul_le_mul_of_nonneg_left hk_le (by norm_num)
            exact mul_le_mul hleft hδ2 (sq_nonneg _) (by positivity)
      _ = 3 * (|lam| * aMax / pMin) * (hb.cfp / pMin) ^ 2 * R⁻¹ ^ 2 := by ring
  have ht2 : |b * (M.γ - K.γ)| ≤
      chartQuadraticBBound lam mu pMin aMin aMax hb.cfp * (hb.cfp / pMin) * R⁻¹ ^ 2 := by
    rw [abs_mul]
    calc
      |b| * |M.γ - K.γ|
          ≤ chartQuadraticBBound lam mu pMin aMin aMax hb.cfp * ((hb.cfp / pMin) * R⁻¹ ^ 2) :=
            mul_le_mul hb_le hδ_le (abs_nonneg _) hbB_nn
      _ = chartQuadraticBBound lam mu pMin aMin aMax hb.cfp * (hb.cfp / pMin) * R⁻¹ ^ 2 := by
          ring
  have ht3 : |12 * k ^ 2 * (M.h - K.h - 4 * (M.γ - K.γ) * K.j)| ≤
      12 * (|lam| * aMax / pMin) ^ 2 * (hb.cFourth / pMin) * R⁻¹ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_nonneg (sq_nonneg k)]
    have hk2 : k ^ 2 ≤ (|lam| * aMax / pMin) ^ 2 := by
      rw [← sq_abs k]
      exact pow_le_pow_left₀ (abs_nonneg k) hk_le 2
    calc
      12 * k ^ 2 * |M.h - K.h - 4 * (M.γ - K.γ) * K.j|
          ≤ (12 * (|lam| * aMax / pMin) ^ 2) * ((hb.cFourth / pMin) * R⁻¹ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk2 (by norm_num))
              hfourth_le (abs_nonneg _) (by positivity)
      _ = 12 * (|lam| * aMax / pMin) ^ 2 * (hb.cFourth / pMin) * R⁻¹ ^ 2 := by ring
  have ht4 : |288 * k ^ 3 * (K.t - M.t)| ≤
      288 * (|lam| * aMax / pMin) ^ 3 * hb.cTri * R⁻¹ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 288), abs_pow]
    have hk3 : |k| ^ 3 ≤ (|lam| * aMax / pMin) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg k) hk_le 3
    calc
      288 * |k| ^ 3 * |K.t - M.t|
          ≤ (288 * (|lam| * aMax / pMin) ^ 3) * (hb.cTri * R⁻¹ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk3 (by norm_num))
              htri_le (abs_nonneg _) (by positivity)
      _ = 288 * (|lam| * aMax / pMin) ^ 3 * hb.cTri * R⁻¹ ^ 2 := by ring
  unfold scalarTransport curvaturePointwiseConst
  have hrew :
      -3 * k * (M.γ - K.γ) ^ 2 - b * (M.γ - K.γ) +
          12 * k ^ 2 * (M.h - K.h - 4 * (M.γ - K.γ) * K.j) +
          288 * k ^ 3 * (K.t - M.t) =
        ((-3 * k * (M.γ - K.γ) ^ 2) - (b * (M.γ - K.γ))) +
          ((12 * k ^ 2 * (M.h - K.h - 4 * (M.γ - K.γ) * K.j)) +
            (288 * k ^ 3 * (K.t - M.t))) := by
    ring
  rw [hrew]
  calc
    |((-3 * k * (M.γ - K.γ) ^ 2) - (b * (M.γ - K.γ))) +
        ((12 * k ^ 2 * (M.h - K.h - 4 * (M.γ - K.γ) * K.j)) +
          (288 * k ^ 3 * (K.t - M.t)))|
        ≤ |(-3 * k * (M.γ - K.γ) ^ 2) - (b * (M.γ - K.γ))| +
            |(12 * k ^ 2 * (M.h - K.h - 4 * (M.γ - K.γ) * K.j)) +
              (288 * k ^ 3 * (K.t - M.t))| := abs_add_le _ _
    _ ≤ |-3 * k * (M.γ - K.γ) ^ 2| + |b * (M.γ - K.γ)| +
          |12 * k ^ 2 * (M.h - K.h - 4 * (M.γ - K.γ) * K.j)| +
          |288 * k ^ 3 * (K.t - M.t)| := by
        linarith [
          abs_sub (-3 * k * (M.γ - K.γ) ^ 2) (b * (M.γ - K.γ)),
          abs_add_le (12 * k ^ 2 * (M.h - K.h - 4 * (M.γ - K.γ) * K.j))
            (288 * k ^ 3 * (K.t - M.t))]
    _ ≤ (3 * (|lam| * aMax / pMin) * (hb.cfp / pMin) ^ 2 +
          chartQuadraticBBound lam mu pMin aMin aMax hb.cfp * (hb.cfp / pMin) +
          12 * (|lam| * aMax / pMin) ^ 2 * (hb.cFourth / pMin) +
          288 * (|lam| * aMax / pMin) ^ 3 * hb.cTri) * R⁻¹ ^ 2 := by
        linarith

theorem curvature_replacement_pointwise_bound
    {F G : LocalRows} (E : LocalRows) {R : ℝ} (hb : CylinderCurvatureKernelBounds F G R)
    {lam mu p a pMin pMax aMin aMax : ℝ}
    (hpMin : 0 < pMin) (haMin : 0 < aMin)
    (hp_lo : pMin ≤ p) (hp_hi : p ≤ pMax)
    (ha_lo : aMin ≤ a) (ha_hi : a ≤ aMax) :
    |scalarTransport (physicalRows F p) E (lam * a / p) (exactChartB R lam mu hb.BR1 hb.JR1 p a) -
        scalarTransport (physicalRows G p) E (lam * a / p) (exactFlatBM lam mu p a)| ≤
      curvaturePointwiseConst lam mu pMin aMin aMax hb.cfp hb.cFourth hb.cTri * R⁻¹ ^ 2 := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le hpMin hp_lo)
  rw [transport_through_flat_reference F G E hp0 hb.hdiag hb.hcube, add_sub_cancel_right]
  exact curvature_cost_pointwise_bound hb hpMin haMin hp_lo hp_hi ha_lo ha_hi

/-- Explicit `p`-independent constant bounding the cylinder-volume curvature discrepancy
`|(S(K, M; k_2, b_2) - S(K, M; k_1, b_1)) * p^3| ≤ C_{cyl} |a_2 - a_1| R^{-2}`! -/
def cylinderTwoProfileLipschitzConst
    (lam mu aMin aMax cfp cFourth cTri : ℝ) : ℝ :=
  3 * |lam| * cfp ^ 2 +
    (1 / 2) *
      (2 * aMax * (1 + |mu|) + (3 * |lam| / Real.pi) * (1 + 2 * aMax) +
        (6 * lam ^ 2 / Real.pi ^ 2) *
          (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) +
        12 * |lam| * cfp + 192 * lam ^ 2 * aMax * cfp) * cfp +
    24 * lam ^ 2 * aMax * cFourth +
    864 * |lam| ^ 3 * aMax ^ 2 * cTri

theorem abs_log_sub_le {a1 a2 aMin : ℝ} (haMin : 0 < aMin)
    (ha1 : aMin ≤ a1) (ha2 : aMin ≤ a2) :
    |Real.log a2 - Real.log a1| ≤ |a2 - a1| / aMin := by
  have aux : ∀ u v : ℝ, aMin ≤ u → u ≤ v → |Real.log v - Real.log u| ≤ |v - u| / aMin := by
    intro u v hu huv
    have hu_pos : 0 < u := lt_of_lt_of_le haMin hu
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    have hlog_nn : 0 ≤ Real.log v - Real.log u :=
      sub_nonneg.mpr (Real.log_le_log hu_pos huv)
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (sub_nonneg.mpr huv)]
    have hquot : Real.log v - Real.log u = Real.log (v / u) :=
      (Real.log_div (ne_of_gt hv_pos) (ne_of_gt hu_pos)).symm
    rw [hquot]
    calc
      Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
      _ = (v - u) / u := by
          field_simp [ne_of_gt hu_pos]
      _ ≤ (v - u) / aMin := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) haMin hu
  rcases le_total a1 a2 with h12 | h21
  · exact aux a1 a2 ha1 h12
  · rw [abs_sub_comm (Real.log a2) (Real.log a1), abs_sub_comm a2 a1]
    exact aux a2 a1 ha2 h21

/-- **Cylinder-coordinate two-profile Lipschitz curvature bound**:
in cylinder measure `dc = p^{-3} dm`, the curvature replacement discrepancy between two profiles
`a_1, a_2 ∈ [a_-, a_+]` is independent of `p` and bounded by `C_{cyl} |a_2 - a_1| R^{-2}`! -/
theorem two_profile_cylinder_density_lipschitz_bound
    {F G : LocalRows} {R : ℝ} (hb : CylinderCurvatureKernelBounds F G R)
    {lam mu p a1 a2 aMin aMax : ℝ}
    (hp : p ≠ 0) (haMin : 0 < aMin)
    (ha1_lo : aMin ≤ a1) (ha1_hi : a1 ≤ aMax)
    (ha2_lo : aMin ≤ a2) (ha2_hi : a2 ≤ aMax) :
    |(scalarTransport (physicalRows F p) (physicalRows G p) (lam * a2 / p)
          (exactChartB R lam mu hb.BR1 hb.JR1 p a2) -
        scalarTransport (physicalRows F p) (physicalRows G p) (lam * a1 / p)
          (exactChartB R lam mu hb.BR1 hb.JR1 p a1)) * p ^ 3| ≤
      cylinderTwoProfileLipschitzConst lam mu aMin aMax hb.cfp hb.cFourth hb.cTri *
        |a2 - a1| * R⁻¹ ^ 2 := by
  have ha1_pos : 0 < a1 := lt_of_lt_of_le haMin ha1_lo
  have ha2_pos : 0 < a2 := lt_of_lt_of_le haMin ha2_lo
  have haMax_pos : 0 < aMax := lt_of_lt_of_le ha1_pos ha1_hi
  have hBR1 : |hb.BR1| ≤ hb.cfp * R⁻¹ ^ 2 := by
    linarith [hb.hfp_bound, abs_nonneg hb.JR1]
  have hJR1 : |hb.JR1| ≤ hb.cfp * R⁻¹ ^ 2 := by
    linarith [hb.hfp_bound, abs_nonneg hb.BR1]
  have hRinv2_le : R⁻¹ ^ 2 ≤ 1 := by
    have h1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb.hR
    have h0 : 0 ≤ R⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hb.hR)
    calc
      R⁻¹ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 := one_pow 2
  set dRa1 := cylinderResidualMass R lam mu
    (hb.BR1 + (1 - a1) / (4 * Real.pi)) (hb.JR1 - Real.log a1 / (16 * Real.pi ^ 2)) a1
  set dRa2 := cylinderResidualMass R lam mu
    (hb.BR1 + (1 - a2) / (4 * Real.pi)) (hb.JR1 - Real.log a2 / (16 * Real.pi ^ 2)) a2
  unfold exactChartB
  rw [two_profile_curvature_density_mul_p3_p_independent F G hp, hb.hdiag]
  -- Bound `|dRa2 - dRa1|`:
  have hd_lip :
      |dRa2 - dRa1| ≤
        (2 * aMax * (1 + |mu|) + (3 * |lam| / Real.pi) * (1 + 2 * aMax) +
          (6 * lam ^ 2 / Real.pi ^ 2) *
            (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) +
          12 * |lam| * hb.cfp + 192 * lam ^ 2 * aMax * hb.cfp) * |a2 - a1| := by
    have hsub2 := cylinderResidualMass_sub_flat R lam mu hb.BR1 hb.JR1 a2
    have hsub1 := cylinderResidualMass_sub_flat R lam mu hb.BR1 hb.JR1 a1
    have hd_decomp :
        dRa2 - dRa1 =
          (flatResidualMass lam mu a2 - flatResidualMass lam mu a1) +
            (-12 * lam * (a2 - a1) * hb.BR1 + 96 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * hb.JR1) := by
      dsimp [dRa1, dRa2] at hsub1 hsub2 ⊢
      linarith
    rw [hd_decomp]
    have ha_sum : a2 + a1 ≤ 2 * aMax := by linarith
    have ha_sq_diff : |a2 ^ 2 - a1 ^ 2| ≤ 2 * aMax * |a2 - a1| := by
      have : a2 ^ 2 - a1 ^ 2 = (a2 - a1) * (a2 + a1) := by ring
      rw [this, abs_mul, abs_of_pos (add_pos ha2_pos ha1_pos)]
      calc
        |a2 - a1| * (a2 + a1) ≤ |a2 - a1| * (2 * aMax) :=
          mul_le_mul_of_nonneg_left ha_sum (abs_nonneg _)
        _ = 2 * aMax * |a2 - a1| := by ring
    have hflat_lip :
        |flatResidualMass lam mu a2 - flatResidualMass lam mu a1| ≤
          (2 * aMax * (1 + |mu|) + (3 * |lam| / Real.pi) * (1 + 2 * aMax) +
            (6 * lam ^ 2 / Real.pi ^ 2) *
              (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin)) * |a2 - a1| := by
      unfold flatResidualMass
      have hf_alg :
          (-1 + a2 ^ 2 * (1 + mu) - 3 * lam / Real.pi * a2 * (1 - a2) -
              6 * lam ^ 2 / Real.pi ^ 2 * a2 ^ 2 * Real.log a2) -
            (-1 + a1 ^ 2 * (1 + mu) - 3 * lam / Real.pi * a1 * (1 - a1) -
              6 * lam ^ 2 / Real.pi ^ 2 * a1 ^ 2 * Real.log a1) =
            (a2 ^ 2 - a1 ^ 2) * (1 + mu) -
              (3 * lam / Real.pi) * (a2 - a1) * (1 - (a2 + a1)) -
              (6 * lam ^ 2 / Real.pi ^ 2) *
                ((a2 ^ 2 - a1 ^ 2) * Real.log a2 + a1 ^ 2 * (Real.log a2 - Real.log a1)) := by
        ring
      rw [hf_alg]
      have hp1 : |(a2 ^ 2 - a1 ^ 2) * (1 + mu)| ≤ 2 * aMax * (1 + |mu|) * |a2 - a1| := by
        rw [abs_mul]
        have hmu : |1 + mu| ≤ 1 + |mu| := by
          calc
            |1 + mu| ≤ |(1 : ℝ)| + |mu| := abs_add_le _ _
            _ = 1 + |mu| := by norm_num
        calc
          |a2 ^ 2 - a1 ^ 2| * |1 + mu|
              ≤ (2 * aMax * |a2 - a1|) * (1 + |mu|) :=
                mul_le_mul ha_sq_diff hmu (abs_nonneg _) (by positivity)
          _ = 2 * aMax * (1 + |mu|) * |a2 - a1| := by ring
      have hp2 :
          |(3 * lam / Real.pi) * (a2 - a1) * (1 - (a2 + a1))| ≤
            (3 * |lam| / Real.pi) * (1 + 2 * aMax) * |a2 - a1| := by
        rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos Real.pi_pos]
        have h1aa : |1 - (a2 + a1)| ≤ 1 + 2 * aMax := by
          calc
            |1 - (a2 + a1)| ≤ |(1 : ℝ)| + |a2 + a1| := abs_sub _ _
            _ = 1 + (a2 + a1) := by rw [abs_one, abs_of_pos (add_pos ha2_pos ha1_pos)]
            _ ≤ 1 + 2 * aMax := by linarith
        calc
          (3 * |lam| / Real.pi) * |a2 - a1| * |1 - (a2 + a1)|
              ≤ (3 * |lam| / Real.pi) * |a2 - a1| * (1 + 2 * aMax) :=
                mul_le_mul_of_nonneg_left h1aa (by positivity)
          _ = (3 * |lam| / Real.pi) * (1 + 2 * aMax) * |a2 - a1| := by ring
      have hp3 :
          |(6 * lam ^ 2 / Real.pi ^ 2) *
              ((a2 ^ 2 - a1 ^ 2) * Real.log a2 + a1 ^ 2 * (Real.log a2 - Real.log a1))| ≤
            (6 * lam ^ 2 / Real.pi ^ 2) *
              (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) * |a2 - a1| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * lam ^ 2 / Real.pi ^ 2)]
        have hlog2 := abs_log_le_on_Icc haMin ha2_lo ha2_hi
        have hlog_diff := abs_log_sub_le haMin ha1_lo ha2_lo
        have ha1_sq : a1 ^ 2 ≤ aMax ^ 2 := pow_le_pow_left₀ (le_of_lt ha1_pos) ha1_hi 2
        have hlog_part :
            |(a2 ^ 2 - a1 ^ 2) * Real.log a2 + a1 ^ 2 * (Real.log a2 - Real.log a1)| ≤
              (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) * |a2 - a1| := by
          calc
            |(a2 ^ 2 - a1 ^ 2) * Real.log a2 + a1 ^ 2 * (Real.log a2 - Real.log a1)|
                ≤ |(a2 ^ 2 - a1 ^ 2) * Real.log a2| + |a1 ^ 2 * (Real.log a2 - Real.log a1)| :=
                  abs_add_le _ _
            _ = |a2 ^ 2 - a1 ^ 2| * |Real.log a2| + a1 ^ 2 * |Real.log a2 - Real.log a1| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a1)]
            _ ≤ (2 * aMax * |a2 - a1|) * max |Real.log aMin| |Real.log aMax| +
                  aMax ^ 2 * (|a2 - a1| / aMin) := by
                refine add_le_add
                  (mul_le_mul ha_sq_diff hlog2 (abs_nonneg _) (by positivity))
                  (mul_le_mul ha1_sq hlog_diff (abs_nonneg _) (sq_nonneg aMax))
            _ = (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) * |a2 - a1| := by
                ring
        calc
          (6 * lam ^ 2 / Real.pi ^ 2) *
              |(a2 ^ 2 - a1 ^ 2) * Real.log a2 + a1 ^ 2 * (Real.log a2 - Real.log a1)|
              ≤ (6 * lam ^ 2 / Real.pi ^ 2) *
                  ((2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) *
                    |a2 - a1|) :=
                mul_le_mul_of_nonneg_left hlog_part (by positivity)
          _ = (6 * lam ^ 2 / Real.pi ^ 2) *
                (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) * |a2 - a1| := by
              ring
      calc
        |(a2 ^ 2 - a1 ^ 2) * (1 + mu) -
            (3 * lam / Real.pi) * (a2 - a1) * (1 - (a2 + a1)) -
            (6 * lam ^ 2 / Real.pi ^ 2) *
              ((a2 ^ 2 - a1 ^ 2) * Real.log a2 + a1 ^ 2 * (Real.log a2 - Real.log a1))|
            ≤ |(a2 ^ 2 - a1 ^ 2) * (1 + mu)| +
                |(3 * lam / Real.pi) * (a2 - a1) * (1 - (a2 + a1))| +
                |(6 * lam ^ 2 / Real.pi ^ 2) *
                  ((a2 ^ 2 - a1 ^ 2) * Real.log a2 + a1 ^ 2 * (Real.log a2 - Real.log a1))| := by
              linarith [
                abs_sub
                  ((a2 ^ 2 - a1 ^ 2) * (1 + mu) -
                    (3 * lam / Real.pi) * (a2 - a1) * (1 - (a2 + a1)))
                  ((6 * lam ^ 2 / Real.pi ^ 2) *
                    ((a2 ^ 2 - a1 ^ 2) * Real.log a2 + a1 ^ 2 * (Real.log a2 - Real.log a1))),
                abs_sub
                  ((a2 ^ 2 - a1 ^ 2) * (1 + mu))
                  ((3 * lam / Real.pi) * (a2 - a1) * (1 - (a2 + a1)))]
        _ ≤ (2 * aMax * (1 + |mu|) + (3 * |lam| / Real.pi) * (1 + 2 * aMax) +
              (6 * lam ^ 2 / Real.pi ^ 2) *
                (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin)) *
              |a2 - a1| := by
            linarith
    have hcurv_lip :
        |-12 * lam * (a2 - a1) * hb.BR1 + 96 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * hb.JR1| ≤
          (12 * |lam| * hb.cfp + 192 * lam ^ 2 * aMax * hb.cfp) * |a2 - a1| := by
      have hBR1_1 : |hb.BR1| ≤ hb.cfp := by
        calc
          |hb.BR1| ≤ hb.cfp * R⁻¹ ^ 2 := hBR1
          _ ≤ hb.cfp * 1 := mul_le_mul_of_nonneg_left hRinv2_le hb.hcfp_nonneg
          _ = hb.cfp := mul_one _
      have hJR1_1 : |hb.JR1| ≤ hb.cfp := by
        calc
          |hb.JR1| ≤ hb.cfp * R⁻¹ ^ 2 := hJR1
          _ ≤ hb.cfp * 1 := mul_le_mul_of_nonneg_left hRinv2_le hb.hcfp_nonneg
          _ = hb.cfp := mul_one _
      calc
        |-12 * lam * (a2 - a1) * hb.BR1 + 96 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * hb.JR1|
            ≤ |-12 * lam * (a2 - a1) * hb.BR1| + |96 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * hb.JR1| :=
              abs_add_le _ _
        _ = 12 * |lam| * |a2 - a1| * |hb.BR1| + 96 * lam ^ 2 * |a2 ^ 2 - a1 ^ 2| * |hb.JR1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12),
              abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 96 * lam ^ 2)]
        _ ≤ (12 * |lam| * |a2 - a1|) * hb.cfp +
              (96 * lam ^ 2 * (2 * aMax * |a2 - a1|)) * hb.cfp := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left hBR1_1 (by positivity))
              (mul_le_mul (mul_le_mul_of_nonneg_left ha_sq_diff (by positivity))
                hJR1_1 (abs_nonneg _) (by positivity))
        _ = (12 * |lam| * hb.cfp + 192 * lam ^ 2 * aMax * hb.cfp) * |a2 - a1| := by ring
    calc
      |(flatResidualMass lam mu a2 - flatResidualMass lam mu a1) +
          (-12 * lam * (a2 - a1) * hb.BR1 + 96 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * hb.JR1)|
          ≤ |flatResidualMass lam mu a2 - flatResidualMass lam mu a1| +
              |-12 * lam * (a2 - a1) * hb.BR1 + 96 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * hb.JR1| :=
            abs_add_le _ _
      _ ≤ (2 * aMax * (1 + |mu|) + (3 * |lam| / Real.pi) * (1 + 2 * aMax) +
            (6 * lam ^ 2 / Real.pi ^ 2) *
              (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) +
            12 * |lam| * hb.cfp + 192 * lam ^ 2 * aMax * hb.cfp) * |a2 - a1| := by
          linarith
  -- Now bound each of the four terms in `two_profile_curvature_density_mul_p3_p_independent`:
  have hs1 :
      |-3 * lam * (a2 - a1) * hb.BR1 ^ 2| ≤ 3 * |lam| * hb.cfp ^ 2 * |a2 - a1| * R⁻¹ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg hb.BR1), abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hBR2 : hb.BR1 ^ 2 ≤ hb.cfp ^ 2 * R⁻¹ ^ 2 := by
      have hsq : hb.BR1 ^ 2 ≤ (hb.cfp * R⁻¹ ^ 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hBR1 2
      calc
        hb.BR1 ^ 2 ≤ hb.cfp ^ 2 * (R⁻¹ ^ 2 * R⁻¹ ^ 2) := by
            linarith [show (hb.cfp * R⁻¹ ^ 2) ^ 2 = hb.cfp ^ 2 * (R⁻¹ ^ 2 * R⁻¹ ^ 2) by ring]
        _ ≤ hb.cfp ^ 2 * (R⁻¹ ^ 2 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hRinv2_le (sq_nonneg _)) (sq_nonneg _)
        _ = hb.cfp ^ 2 * R⁻¹ ^ 2 := by ring
    calc
      3 * |lam| * |a2 - a1| * hb.BR1 ^ 2
          ≤ (3 * |lam| * |a2 - a1|) * (hb.cfp ^ 2 * R⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left hBR2 (by positivity)
      _ = 3 * |lam| * hb.cfp ^ 2 * |a2 - a1| * R⁻¹ ^ 2 := by ring
  have hs2 :
      |((dRa2 - dRa1) / 2) * hb.BR1| ≤
        (1 / 2) *
          (2 * aMax * (1 + |mu|) + (3 * |lam| / Real.pi) * (1 + 2 * aMax) +
            (6 * lam ^ 2 / Real.pi ^ 2) *
              (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) +
            12 * |lam| * hb.cfp + 192 * lam ^ 2 * aMax * hb.cfp) *
          hb.cfp * |a2 - a1| * R⁻¹ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      (|dRa2 - dRa1| / 2) * |hb.BR1|
          ≤ (((2 * aMax * (1 + |mu|) + (3 * |lam| / Real.pi) * (1 + 2 * aMax) +
                (6 * lam ^ 2 / Real.pi ^ 2) *
                  (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) +
                12 * |lam| * hb.cfp + 192 * lam ^ 2 * aMax * hb.cfp) * |a2 - a1|) / 2) *
              (hb.cfp * R⁻¹ ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right hd_lip zero_le_two) hBR1
              (abs_nonneg _) (div_nonneg (le_trans (abs_nonneg _) hd_lip) zero_le_two)
      _ = (1 / 2) *
            (2 * aMax * (1 + |mu|) + (3 * |lam| / Real.pi) * (1 + 2 * aMax) +
              (6 * lam ^ 2 / Real.pi ^ 2) *
                (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) +
              12 * |lam| * hb.cfp + 192 * lam ^ 2 * aMax * hb.cfp) *
            hb.cfp * |a2 - a1| * R⁻¹ ^ 2 := by ring
  have hs3 :
      |12 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * (G.h - F.h - 4 * hb.BR1 * F.j)| ≤
        24 * lam ^ 2 * aMax * hb.cFourth * |a2 - a1| * R⁻¹ ^ 2 := by
    have ha_sq_diff : |a2 ^ 2 - a1 ^ 2| ≤ 2 * aMax * |a2 - a1| := by
      have : a2 ^ 2 - a1 ^ 2 = (a2 - a1) * (a2 + a1) := by ring
      rw [this, abs_mul, abs_of_pos (add_pos ha2_pos ha1_pos)]
      calc
        |a2 - a1| * (a2 + a1) ≤ |a2 - a1| * (2 * aMax) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = 2 * aMax * |a2 - a1| := by ring
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 12 * lam ^ 2)]
    calc
      12 * lam ^ 2 * |a2 ^ 2 - a1 ^ 2| * |G.h - F.h - 4 * hb.BR1 * F.j|
          ≤ (12 * lam ^ 2 * (2 * aMax * |a2 - a1|)) * (hb.cFourth * R⁻¹ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_sq_diff (by positivity))
              hb.hfourth_bound (abs_nonneg _) (by positivity)
      _ = 24 * lam ^ 2 * aMax * hb.cFourth * |a2 - a1| * R⁻¹ ^ 2 := by ring
  have hs4 :
      |288 * lam ^ 3 * (a2 ^ 3 - a1 ^ 3) * (F.t - G.t)| ≤
        864 * |lam| ^ 3 * aMax ^ 2 * hb.cTri * |a2 - a1| * R⁻¹ ^ 2 := by
    have ha_cu_diff : |a2 ^ 3 - a1 ^ 3| ≤ 3 * aMax ^ 2 * |a2 - a1| := by
      have : a2 ^ 3 - a1 ^ 3 = (a2 - a1) * (a2 ^ 2 + a2 * a1 + a1 ^ 2) := by ring
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < a2 ^ 2 + a2 * a1 + a1 ^ 2)]
      have hquad : a2 ^ 2 + a2 * a1 + a1 ^ 2 ≤ 3 * aMax ^ 2 := by
        have h1 : a2 ^ 2 ≤ aMax ^ 2 := pow_le_pow_left₀ (le_of_lt ha2_pos) ha2_hi 2
        have h2 : a1 ^ 2 ≤ aMax ^ 2 := pow_le_pow_left₀ (le_of_lt ha1_pos) ha1_hi 2
        have h3 : a2 * a1 ≤ aMax * aMax :=
          mul_le_mul ha2_hi ha1_hi (le_of_lt ha1_pos) (le_of_lt haMax_pos)
        nlinarith
      calc
        |a2 - a1| * (a2 ^ 2 + a2 * a1 + a1 ^ 2)
            ≤ |a2 - a1| * (3 * aMax ^ 2) := mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
        _ = 3 * aMax ^ 2 * |a2 - a1| := by ring
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 288), abs_pow]
    calc
      288 * |lam| ^ 3 * |a2 ^ 3 - a1 ^ 3| * |F.t - G.t|
          ≤ (288 * |lam| ^ 3 * (3 * aMax ^ 2 * |a2 - a1|)) * (hb.cTri * R⁻¹ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_cu_diff (by positivity))
              hb.htri_bound (abs_nonneg _) (by positivity)
      _ = 864 * |lam| ^ 3 * aMax ^ 2 * hb.cTri * |a2 - a1| * R⁻¹ ^ 2 := by ring
  unfold cylinderTwoProfileLipschitzConst
  calc
    |-3 * lam * (a2 - a1) * hb.BR1 ^ 2 - (dRa2 - dRa1) / 2 * hb.BR1 +
        12 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * (G.h - F.h - 4 * hb.BR1 * F.j) +
        288 * lam ^ 3 * (a2 ^ 3 - a1 ^ 3) * (F.t - G.t)|
        ≤ |-3 * lam * (a2 - a1) * hb.BR1 ^ 2| + |(dRa2 - dRa1) / 2 * hb.BR1| +
            |12 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * (G.h - F.h - 4 * hb.BR1 * F.j)| +
            |288 * lam ^ 3 * (a2 ^ 3 - a1 ^ 3) * (F.t - G.t)| := by
          linarith [
            abs_add_le
              (-3 * lam * (a2 - a1) * hb.BR1 ^ 2 - (dRa2 - dRa1) / 2 * hb.BR1 +
                12 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * (G.h - F.h - 4 * hb.BR1 * F.j))
              (288 * lam ^ 3 * (a2 ^ 3 - a1 ^ 3) * (F.t - G.t)),
            abs_add_le
              (-3 * lam * (a2 - a1) * hb.BR1 ^ 2 - (dRa2 - dRa1) / 2 * hb.BR1)
              (12 * lam ^ 2 * (a2 ^ 2 - a1 ^ 2) * (G.h - F.h - 4 * hb.BR1 * F.j)),
            abs_sub
              (-3 * lam * (a2 - a1) * hb.BR1 ^ 2)
              ((dRa2 - dRa1) / 2 * hb.BR1)]
    _ ≤ (3 * |lam| * hb.cfp ^ 2 +
          (1 / 2) *
            (2 * aMax * (1 + |mu|) + (3 * |lam| / Real.pi) * (1 + 2 * aMax) +
              (6 * lam ^ 2 / Real.pi ^ 2) *
                (2 * aMax * max |Real.log aMin| |Real.log aMax| + aMax ^ 2 / aMin) +
              12 * |lam| * hb.cfp + 192 * lam ^ 2 * aMax * hb.cfp) * hb.cfp +
          24 * lam ^ 2 * aMax * hb.cFourth +
          864 * |lam| ^ 3 * aMax ^ 2 * hb.cTri) * |a2 - a1| * R⁻¹ ^ 2 := by
        linarith

/-! ## 4. Area and Volume Dependence of the Integrated Residual (`Lemma 19.1b`) -/

/-- **General Physical-Volume Bound on the Integrated Curvature Replacement Error (`O(R^{-2} · Vol_{dm})`)**:
on any chart measure space `(α, dm)` and finite-volume domain `Ω` (`dm Ω < ⊤`), replacing the exact
transport `K → E` by the flat transport `M → E` in a comparison between two profiles `a_1, a_2`
costs at most `2 C_{curv} R^{-2} · dm.real Ω`. -/
theorem integrated_curvature_cost_volume_bound
    {α : Type*} [MeasurableSpace α]
    (dm : MeasureTheory.Measure α) (Ω : Set α) (hΩ : dm Ω < ⊤)
    (F G E : α → LocalRows) {R : ℝ}
    (BR1 JR1 : ℝ) {cfp cFourth cTri : ℝ}
    (hb : ∀ x ∈ Ω,
      ∃ hbx : CylinderCurvatureKernelBounds (F x) (G x) R,
        hbx.BR1 = BR1 ∧ hbx.JR1 = JR1 ∧ hbx.cfp = cfp ∧
          hbx.cFourth = cFourth ∧ hbx.cTri = cTri)
    {lam mu pMin pMax aMin aMax : ℝ}
    (hpMin : 0 < pMin) (haMin : 0 < aMin)
    (p a1 a2 : α → ℝ)
    (hp_range : ∀ x ∈ Ω, pMin ≤ p x ∧ p x ≤ pMax)
    (ha1_range : ∀ x ∈ Ω, aMin ≤ a1 x ∧ a1 x ≤ aMax)
    (ha2_range : ∀ x ∈ Ω, aMin ≤ a2 x ∧ a2 x ≤ aMax) :
    |∫ x in Ω,
        ((scalarTransport (physicalRows (F x) (p x)) (E x) (lam * a2 x / p x)
              (exactChartB R lam mu BR1 JR1 (p x) (a2 x)) -
            scalarTransport (physicalRows (F x) (p x)) (E x) (lam * a1 x / p x)
              (exactChartB R lam mu BR1 JR1 (p x) (a1 x))) -
          (scalarTransport (physicalRows (G x) (p x)) (E x) (lam * a2 x / p x)
              (exactFlatBM lam mu (p x) (a2 x)) -
            scalarTransport (physicalRows (G x) (p x)) (E x) (lam * a1 x / p x)
              (exactFlatBM lam mu (p x) (a1 x)))) ∂dm| ≤
      (2 * curvaturePointwiseConst lam mu pMin aMin aMax cfp cFourth cTri) *
        R⁻¹ ^ 2 * dm.real Ω := by
  rw [← Real.norm_eq_abs]
  refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hΩ ?_
  intro x hx
  rw [Real.norm_eq_abs]
  rcases hb x hx with ⟨hbx, hBR, hJR, hcf, hc4, hct⟩
  subst hBR; subst hJR; subst hcf; subst hc4; subst hct
  have hp0 : p x ≠ 0 := ne_of_gt (lt_of_lt_of_le hpMin (hp_range x hx).1)
  rw [two_profile_curvature_replacement_diff (F x) (G x) (E x) hp0 hbx.hdiag hbx.hcube]
  have h1 := curvature_cost_pointwise_bound hbx (lam := lam) (mu := mu) hpMin haMin
    (hp_range x hx).1 (hp_range x hx).2 (ha1_range x hx).1 (ha1_range x hx).2
  have h2 := curvature_cost_pointwise_bound hbx (lam := lam) (mu := mu) hpMin haMin
    (hp_range x hx).1 (hp_range x hx).2 (ha2_range x hx).1 (ha2_range x hx).2
  calc
    |scalarTransport (physicalRows (F x) (p x)) (physicalRows (G x) (p x)) (lam * a2 x / p x)
          (exactChartB R lam mu hbx.BR1 hbx.JR1 (p x) (a2 x)) -
        scalarTransport (physicalRows (F x) (p x)) (physicalRows (G x) (p x)) (lam * a1 x / p x)
          (exactChartB R lam mu hbx.BR1 hbx.JR1 (p x) (a1 x))|
        ≤ |scalarTransport (physicalRows (F x) (p x)) (physicalRows (G x) (p x))
              (lam * a2 x / p x) (exactChartB R lam mu hbx.BR1 hbx.JR1 (p x) (a2 x))| +
            |scalarTransport (physicalRows (F x) (p x)) (physicalRows (G x) (p x))
              (lam * a1 x / p x) (exactChartB R lam mu hbx.BR1 hbx.JR1 (p x) (a1 x))| :=
          abs_sub _ _
    _ ≤ curvaturePointwiseConst lam mu pMin aMin aMax hbx.cfp hbx.cFourth hbx.cTri * R⁻¹ ^ 2 +
          curvaturePointwiseConst lam mu pMin aMin aMax hbx.cfp hbx.cFourth hbx.cTri * R⁻¹ ^ 2 :=
        add_le_add h2 h1
    _ = (2 * curvaturePointwiseConst lam mu pMin aMin aMax hbx.cfp hbx.cFourth hbx.cTri) *
          R⁻¹ ^ 2 := by ring

theorem two_charts_curvature_cost_O_R_from_volume
    {α1 α2 : Type*} [MeasurableSpace α1] [MeasurableSpace α2]
    (dm1 : MeasureTheory.Measure α1) (dm2 : MeasureTheory.Measure α2)
    (Ω1 : Set α1) (Ω2 : Set α2) (hΩ1 : dm1 Ω1 < ⊤) (hΩ2 : dm2 Ω2 < ⊤)
    (F1 G1 E1 : α1 → LocalRows) (F2 G2 E2 : α2 → LocalRows)
    {R BR1 JR1 cfp cFourth cTri cVol : ℝ}
    (hR_pos : 0 < R)
    (hb1 : ∀ x ∈ Ω1,
      ∃ hbx : CylinderCurvatureKernelBounds (F1 x) (G1 x) R,
        hbx.BR1 = BR1 ∧ hbx.JR1 = JR1 ∧ hbx.cfp = cfp ∧
          hbx.cFourth = cFourth ∧ hbx.cTri = cTri)
    (hb2 : ∀ x ∈ Ω2,
      ∃ hbx : CylinderCurvatureKernelBounds (F2 x) (G2 x) R,
        hbx.BR1 = BR1 ∧ hbx.JR1 = JR1 ∧ hbx.cfp = cfp ∧
          hbx.cFourth = cFourth ∧ hbx.cTri = cTri)
    {lam mu pMin pMax aMin aMax : ℝ}
    (hpMin : 0 < pMin) (haMin : 0 < aMin) (haMax : aMin ≤ aMax)
    (hcfp : 0 ≤ cfp) (hcFourth : 0 ≤ cFourth) (hcTri : 0 ≤ cTri)
    (p1 a1_1 a1_2 : α1 → ℝ) (p2 a2_1 a2_2 : α2 → ℝ)
    (hp1 : ∀ x ∈ Ω1, pMin ≤ p1 x ∧ p1 x ≤ pMax)
    (ha1_1 : ∀ x ∈ Ω1, aMin ≤ a1_1 x ∧ a1_1 x ≤ aMax)
    (ha1_2 : ∀ x ∈ Ω1, aMin ≤ a1_2 x ∧ a1_2 x ≤ aMax)
    (hp2 : ∀ x ∈ Ω2, pMin ≤ p2 x ∧ p2 x ≤ pMax)
    (ha2_1 : ∀ x ∈ Ω2, aMin ≤ a2_1 x ∧ a2_1 x ≤ aMax)
    (ha2_2 : ∀ x ∈ Ω2, aMin ≤ a2_2 x ∧ a2_2 x ≤ aMax)
    (hvol : dm1.real Ω1 + dm2.real Ω2 ≤ cVol * R ^ 3) :
    |(∫ x in Ω1,
        ((scalarTransport (physicalRows (F1 x) (p1 x)) (E1 x) (lam * a1_2 x / p1 x)
              (exactChartB R lam mu BR1 JR1 (p1 x) (a1_2 x)) -
            scalarTransport (physicalRows (F1 x) (p1 x)) (E1 x) (lam * a1_1 x / p1 x)
              (exactChartB R lam mu BR1 JR1 (p1 x) (a1_1 x))) -
          (scalarTransport (physicalRows (G1 x) (p1 x)) (E1 x) (lam * a1_2 x / p1 x)
              (exactFlatBM lam mu (p1 x) (a1_2 x)) -
            scalarTransport (physicalRows (G1 x) (p1 x)) (E1 x) (lam * a1_1 x / p1 x)
              (exactFlatBM lam mu (p1 x) (a1_1 x)))) ∂dm1) +
      (∫ x in Ω2,
        ((scalarTransport (physicalRows (F2 x) (p2 x)) (E2 x) (lam * a2_2 x / p2 x)
              (exactChartB R lam mu BR1 JR1 (p2 x) (a2_2 x)) -
            scalarTransport (physicalRows (F2 x) (p2 x)) (E2 x) (lam * a2_1 x / p2 x)
              (exactChartB R lam mu BR1 JR1 (p2 x) (a2_1 x))) -
          (scalarTransport (physicalRows (G2 x) (p2 x)) (E2 x) (lam * a2_2 x / p2 x)
              (exactFlatBM lam mu (p2 x) (a2_2 x)) -
            scalarTransport (physicalRows (G2 x) (p2 x)) (E2 x) (lam * a2_1 x / p2 x)
              (exactFlatBM lam mu (p2 x) (a2_1 x)))) ∂dm2)| ≤
      (2 * cVol * curvaturePointwiseConst lam mu pMin aMin aMax cfp cFourth cTri) * R := by
  have hI1 := integrated_curvature_cost_volume_bound (lam := lam) (mu := mu)
    dm1 Ω1 hΩ1 F1 G1 E1 BR1 JR1 hb1 hpMin haMin p1 a1_1 a1_2 hp1 ha1_1 ha1_2
  have hI2 := integrated_curvature_cost_volume_bound (lam := lam) (mu := mu)
    dm2 Ω2 hΩ2 F2 G2 E2 BR1 JR1 hb2 hpMin haMin p2 a2_1 a2_2 hp2 ha2_1 ha2_2
  have hC_nn := curvaturePointwiseConst_nonneg (lam := lam) (mu := mu)
    hpMin haMin haMax hcfp hcFourth hcTri
  have hR0 : R ≠ 0 := ne_of_gt hR_pos
  calc
    |(∫ x in Ω1, _ ∂dm1) + (∫ x in Ω2, _ ∂dm2)|
        ≤ |∫ x in Ω1, _ ∂dm1| + |∫ x in Ω2, _ ∂dm2| := abs_add_le _ _
    _ ≤ (2 * curvaturePointwiseConst lam mu pMin aMin aMax cfp cFourth cTri) * R⁻¹ ^ 2 *
          (dm1.real Ω1 + dm2.real Ω2) := by linarith
    _ ≤ (2 * curvaturePointwiseConst lam mu pMin aMin aMax cfp cFourth cTri) * R⁻¹ ^ 2 *
          (cVol * R ^ 3) :=
        mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = (2 * cVol * curvaturePointwiseConst lam mu pMin aMin aMax cfp cFourth cTri) * R := by
        field_simp [hR0]

/-- Exact physical volume integral of an exponential cylinder slab `[t_1, t_2] × S` (`p(t) = e^{t/R}`,
spatial area `A`): `∫_{t_1}^{t_2} e^{3 t / R} A dt = A (R / 3) (e^{3 t_2 / R} - e^{3 t_1 / R})`. -/
theorem exact_chart_physical_volume_integral
    {R : ℝ} (hR : R ≠ 0) (t1 t2 A : ℝ) :
    (∫ t in t1..t2, (Real.exp (t / R)) ^ 3 * A) =
      A * (R / 3) * (Real.exp (3 * t2 / R) - Real.exp (3 * t1 / R)) := by
  have hc : (3 / R : ℝ) ≠ 0 := div_ne_zero (by norm_num) hR
  have hD : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => (A * (R / 3)) * Real.exp ((3 / R) * s))
        ((Real.exp (t / R)) ^ 3 * A) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => (3 / R) * s) (3 / R) t := by
      simpa using (hasDerivAt_id t).const_mul (3 / R)
    have hexp := (hlin.exp).const_mul (A * (R / 3))
    have hval :
        (A * (R / 3)) * (Real.exp ((3 / R) * t) * (3 / R)) = (Real.exp (t / R)) ^ 3 * A := by
      rw [← Real.exp_natCast_mul]
      have : ((3 : ℕ) : ℝ) * (t / R) = (3 / R) * t := by push_cast; ring
      rw [this]
      field_simp [hR]
    rwa [hval] at hexp
  rw [intervalIntegral.integral_deriv_eq_sub'
    (fun s => (A * (R / 3)) * Real.exp ((3 / R) * s))
    (funext fun t => (hD t).deriv)
    (fun t _ => (hD t).differentiableAt)
    (by fun_prop)]
  have h1 : (3 / R) * t2 = 3 * t2 / R := by ring
  have h2 : (3 / R) * t1 = 3 * t1 / R := by ring
  rw [h1, h2]
  ring

theorem canonical_chart_annulus_volume {R : ℝ} (hR : R ≠ 0) :
    (∫ t in (0 : ℝ)..(R * Real.log 5),
      (Real.exp (t / R)) ^ 3 * (4 * Real.pi * R ^ 2)) =
      (496 * Real.pi / 3) * R ^ 3 := by
  rw [exact_chart_physical_volume_integral hR]
  have htop : 3 * (R * Real.log 5) / R = ((3 : ℕ) : ℝ) * Real.log 5 := by
    push_cast
    field_simp [hR]
  have hbot : 3 * (0 : ℝ) / R = 0 := by ring
  rw [htop, hbot, Real.exp_zero, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
  ring

/-- Cylinder product measure of a time-space slab `Set.Icc t_1 t_2 ×ˢ Y` (`t_1 ≤ t_2`, spatial
cross-section `Y` of finite area `σ Y < ⊤`) equals `(t_2 - t_1) * σ.real Y` (`Δt · Area`). -/
theorem cylinder_slab_measure_eq_time_mul_area
    {Y : Type*} [MeasurableSpace Y]
    (σ : MeasureTheory.Measure Y) [MeasureTheory.SigmaFinite σ]
    {t1 t2 : ℝ} (ht : t1 ≤ t2) (S : Set Y) :
    (MeasureTheory.volume.prod σ).real (Set.Icc t1 t2 ×ˢ S) = (t2 - t1) * σ.real S := by
  simp only [MeasureTheory.measureReal_def, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]

/-- **Explicit Area `×` Time-Width Bound in Cylinder Coordinates (`O(Area · Δt · R^{-2})`)**:
integrating the physical curvature replacement discrepancy `(·) * p^3` over a cylinder slab
`[t_1, t_2] × S` (`t_1 ≤ t_2`, spatial area `A = σ.real S`) yields a `p`-independent bound
proportional to `Area · (t_2 - t_1) · ‖a_2 - a_1‖_∞ · R^{-2}`! -/
theorem integrated_curvature_cost_area_time_bound
    {Y : Type*} [MeasurableSpace Y]
    (σ : MeasureTheory.Measure Y) [MeasureTheory.SigmaFinite σ]
    (S : Set Y) (hS : σ S < ⊤)
    {t1 t2 : ℝ} (ht : t1 ≤ t2)
    (F G E : ℝ × Y → LocalRows) {R : ℝ}
    (BR1 JR1 : ℝ) {cfp cFourth cTri : ℝ}
    (hb : ∀ z ∈ Set.Icc t1 t2 ×ˢ S,
      ∃ hbz : CylinderCurvatureKernelBounds (F z) (G z) R,
        hbz.BR1 = BR1 ∧ hbz.JR1 = JR1 ∧ hbz.cfp = cfp ∧
          hbz.cFourth = cFourth ∧ hbz.cTri = cTri)
    {lam mu aMin aMax δa : ℝ} (haMin : 0 < aMin) (_hδa : 0 ≤ δa)
    (p a1 a2 : ℝ × Y → ℝ)
    (hp_nz : ∀ z ∈ Set.Icc t1 t2 ×ˢ S, p z ≠ 0)
    (ha1_range : ∀ z ∈ Set.Icc t1 t2 ×ˢ S, aMin ≤ a1 z ∧ a1 z ≤ aMax)
    (ha2_range : ∀ z ∈ Set.Icc t1 t2 ×ˢ S, aMin ≤ a2 z ∧ a2 z ≤ aMax)
    (ha_diff : ∀ z ∈ Set.Icc t1 t2 ×ˢ S, |a2 z - a1 z| ≤ δa) :
    |∫ z in Set.Icc t1 t2 ×ˢ S,
        (((scalarTransport (physicalRows (F z) (p z)) (E z) (lam * a2 z / p z)
              (exactChartB R lam mu BR1 JR1 (p z) (a2 z)) -
            scalarTransport (physicalRows (F z) (p z)) (E z) (lam * a1 z / p z)
              (exactChartB R lam mu BR1 JR1 (p z) (a1 z))) -
          (scalarTransport (physicalRows (G z) (p z)) (E z) (lam * a2 z / p z)
              (exactFlatBM lam mu (p z) (a2 z)) -
            scalarTransport (physicalRows (G z) (p z)) (E z) (lam * a1 z / p z)
              (exactFlatBM lam mu (p z) (a1 z)))) * (p z) ^ 3) ∂(MeasureTheory.volume.prod σ)| ≤
      cylinderTwoProfileLipschitzConst lam mu aMin aMax cfp cFourth cTri *
        δa * σ.real S * (t2 - t1) * R⁻¹ ^ 2 := by
  have hslab_lt : (MeasureTheory.volume.prod σ) (Set.Icc t1 t2 ×ˢ S) < ⊤ := by
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS
  have hpt :
      ∀ z ∈ Set.Icc t1 t2 ×ˢ S,
        ‖(((scalarTransport (physicalRows (F z) (p z)) (E z) (lam * a2 z / p z)
                (exactChartB R lam mu BR1 JR1 (p z) (a2 z)) -
              scalarTransport (physicalRows (F z) (p z)) (E z) (lam * a1 z / p z)
                (exactChartB R lam mu BR1 JR1 (p z) (a1 z))) -
            (scalarTransport (physicalRows (G z) (p z)) (E z) (lam * a2 z / p z)
                (exactFlatBM lam mu (p z) (a2 z)) -
              scalarTransport (physicalRows (G z) (p z)) (E z) (lam * a1 z / p z)
                (exactFlatBM lam mu (p z) (a1 z)))) * (p z) ^ 3)‖ ≤
          cylinderTwoProfileLipschitzConst lam mu aMin aMax cfp cFourth cTri * δa * R⁻¹ ^ 2 := by
    intro z hz
    rw [Real.norm_eq_abs]
    rcases hb z hz with ⟨hbz, hBR, hJR, hcf, hc4, hct⟩
    subst hBR; subst hJR; subst hcf; subst hc4; subst hct
    rw [two_profile_curvature_replacement_diff (F z) (G z) (E z)
      (hp_nz z hz) hbz.hdiag hbz.hcube]
    have hlip := two_profile_cylinder_density_lipschitz_bound hbz (lam := lam) (mu := mu)
      (hp_nz z hz) haMin (ha1_range z hz).1 (ha1_range z hz).2
      (ha2_range z hz).1 (ha2_range z hz).2
    have hC_nn : 0 ≤ cylinderTwoProfileLipschitzConst lam mu aMin aMax
        hbz.cfp hbz.cFourth hbz.cTri := by
      unfold cylinderTwoProfileLipschitzConst
      have haMax_pos : 0 < aMax :=
        lt_of_lt_of_le haMin (le_trans (ha1_range z hz).1 (ha1_range z hz).2)
      have hmax_nn : 0 ≤ max |Real.log aMin| |Real.log aMax| :=
        le_trans (abs_nonneg _) (le_max_left _ _)
      have hcfp_nn := hbz.hcfp_nonneg
      have hc4_nn := hbz.hcFourth_nonneg
      have hct_nn := hbz.hcTri_nonneg
      positivity
    calc
      |(scalarTransport (physicalRows (F z) (p z)) (physicalRows (G z) (p z))
            (lam * a2 z / p z) (exactChartB R lam mu hbz.BR1 hbz.JR1 (p z) (a2 z)) -
          scalarTransport (physicalRows (F z) (p z)) (physicalRows (G z) (p z))
            (lam * a1 z / p z) (exactChartB R lam mu hbz.BR1 hbz.JR1 (p z) (a1 z))) *
          (p z) ^ 3|
          ≤ cylinderTwoProfileLipschitzConst lam mu aMin aMax hbz.cfp hbz.cFourth hbz.cTri *
              |a2 z - a1 z| * R⁻¹ ^ 2 := hlip
      _ ≤ cylinderTwoProfileLipschitzConst lam mu aMin aMax hbz.cfp hbz.cFourth hbz.cTri *
            δa * R⁻¹ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (ha_diff z hz) hC_nn
  rw [← Real.norm_eq_abs]
  have hbound := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (μ := MeasureTheory.volume.prod σ) hslab_lt hpt
  rw [cylinder_slab_measure_eq_time_mul_area σ ht S] at hbound
  calc
    ‖∫ z in Set.Icc t1 t2 ×ˢ S, _ ∂(MeasureTheory.volume.prod σ)‖
        ≤ (cylinderTwoProfileLipschitzConst lam mu aMin aMax cfp cFourth cTri * δa * R⁻¹ ^ 2) *
            ((t2 - t1) * σ.real S) := hbound
    _ = cylinderTwoProfileLipschitzConst lam mu aMin aMax cfp cFourth cTri *
          δa * σ.real S * (t2 - t1) * R⁻¹ ^ 2 := by ring

/-- **Cancellation of `S_R^2` Area `4π R^2` Against Curvature `R^{-2}` (`O(1)` Per Unit Time,
`O(R)` on Charts of Time Length `O(R)`)**:
when `σ.real S = 4 π R^2` (`S = S_R^2`) and `t_2 - t_1 ≤ c_{time} R`, the slab curvature cost
`Area · (t_2 - t_1) · R^{-2}` simplifies directly to `4π (t_2 - t_1) ≤ 4π c_{time} R`. -/
theorem sphere_area_cancels_curvature_R_inv_sq
    {C δa A Δt cTime R : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hδa : 0 ≤ δa) (_hΔt0 : 0 ≤ Δt)
    (hArea : A = 4 * Real.pi * R ^ 2)
    (hTime : Δt ≤ cTime * R) :
    C * δa * A * Δt * R⁻¹ ^ 2 = (4 * Real.pi * C * δa) * Δt ∧
      C * δa * A * Δt * R⁻¹ ^ 2 ≤ (4 * Real.pi * cTime * C * δa) * R := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have heq : C * δa * A * Δt * R⁻¹ ^ 2 = (4 * Real.pi * C * δa) * Δt := by
    rw [hArea]
    field_simp [hR0]
  refine ⟨heq, ?_⟩
  rw [heq]
  calc
    (4 * Real.pi * C * δa) * Δt
        ≤ (4 * Real.pi * C * δa) * (cTime * R) :=
          mul_le_mul_of_nonneg_left hTime (by positivity)
    _ = (4 * Real.pi * cTime * C * δa) * R := by ring

/-! ## 5. Section 18.3 Continuum Transport Limit, Periodic Specialization, and 3D `G^4` Moment -/

theorem transport_of_pressure_differences_limit
    (L_loc_K L_loc_E L_com_K L_com_E S_K S_E : ℕ → Bool → ℝ)
    (L_lim1 L_lim2 S_lim : ℝ)
    (hK_eq : ∀ n α, L_loc_K n α - L_com_K n α = S_K n α)
    (hE_eq : ∀ n α, L_loc_E n α - L_com_E n α = S_E n α)
    (hcom1_K : Filter.Tendsto (fun n => L_com_K n false) Filter.atTop (nhds L_lim1))
    (hcom1_E : Filter.Tendsto (fun n => L_com_E n false) Filter.atTop (nhds L_lim1))
    (hcom2_K : Filter.Tendsto (fun n => L_com_K n true) Filter.atTop (nhds L_lim2))
    (hcom2_E : Filter.Tendsto (fun n => L_com_E n true) Filter.atTop (nhds L_lim2))
    (hS : Filter.Tendsto
      (fun n => (S_K n true - S_K n false) - (S_E n true - S_E n false))
      Filter.atTop (nhds S_lim)) :
    Filter.Tendsto
      (fun n =>
        (L_loc_K n true - L_loc_K n false) - (L_loc_E n true - L_loc_E n false))
      Filter.atTop (nhds S_lim) := by
  have hrew :
      (fun n => (L_loc_K n true - L_loc_K n false) - (L_loc_E n true - L_loc_E n false)) =
        fun n =>
          ((L_com_K n true - L_com_E n true) - (L_com_K n false - L_com_E n false)) +
            ((S_K n true - S_K n false) - (S_E n true - S_E n false)) := by
    ext n
    have hk1 := hK_eq n false
    have hk2 := hK_eq n true
    have he1 := hE_eq n false
    have he2 := hE_eq n true
    linarith
  rw [hrew]
  have hzero2 : Filter.Tendsto (fun n => L_com_K n true - L_com_E n true)
      Filter.atTop (nhds (L_lim2 - L_lim2)) := hcom2_K.sub hcom2_E
  have hzero1 : Filter.Tendsto (fun n => L_com_K n false - L_com_E n false)
      Filter.atTop (nhds (L_lim1 - L_lim1)) := hcom1_K.sub hcom1_E
  have hcom_diff := hzero2.sub hzero1
  simp only [sub_self] at hcom_diff
  simpa only [zero_add] using hcom_diff.add hS

theorem periodic_reference_transport_f_eq_one (K C_per : LocalRows) (k : ℝ) :
    physicalRows K 1 = K ∧
      scalarTransport (physicalRows K 1) C_per k 0 =
        -3 * k * (C_per.γ - K.γ) ^ 2 +
          12 * k ^ 2 * (C_per.h - K.h) -
          48 * k ^ 2 * (C_per.γ - K.γ) * K.j +
          288 * k ^ 3 * (K.t - C_per.t) := by
  have h1 : physicalRows K 1 = K := by
    ext <;> simp [physicalRows]
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold scalarTransport
  ring

theorem radial_fourth_moment_yukawaG_integral :
    (∫ r in Set.Ioi (0 : ℝ), (4 * Real.pi * r ^ 2) * (r ^ 2 * (yukawaG r) ^ 4)) =
      1 / (256 * Real.pi ^ 3) := by
  have hcongr :
      Set.EqOn
        (fun r : ℝ => (4 * Real.pi * r ^ 2) * (r ^ 2 * (yukawaG r) ^ 4))
        (fun r : ℝ => (1 / (64 * Real.pi ^ 3)) * Real.exp ((-4 : ℝ) * r))
        (Set.Ioi (0 : ℝ)) := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hr0 : r ≠ 0 := ne_of_gt hr_pos
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    unfold yukawaG
    dsimp only
    rw [div_pow, ← Real.exp_natCast_mul]
    have hexp_arg : ((4 : ℕ) : ℝ) * -r = (-4 : ℝ) * r := by push_cast; ring
    rw [hexp_arg]
    field_simp [hr0, hpi0]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 0]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [mul_zero, Real.exp_zero]
  field_simp [hpi0]
  ring

end Ordered.Curvature

end
