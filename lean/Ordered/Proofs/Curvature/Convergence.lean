-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Curvature.Transport
public import Mathlib.Algebra.Order.Star.Real

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section

noncomputable section

namespace Ordered.Curvature

/-! ## 1. Caccioppoli Cutoff Identity and Resolvent Hölder Bound `(18.4)` -/

theorem caccioppoli_edge_identity (Dx Dy ζx ζy : ℝ) :
    (Dx - Dy) * (ζx ^ 2 * Dx - ζy ^ 2 * Dy) =
      (ζx * Dx - ζy * Dy) ^ 2 - Dx * Dy * (ζx - ζy) ^ 2 := by
  ring

/-- Weighted graph Caccioppoli energy bound: testing with `ζ^2 D` bounds the weighted squared
increments of `ζ D` by the gradient pairing plus the cutoff-gradient square-row error. -/
theorem caccioppoli_graph_energy_le {ι : Type*} [Fintype ι]
    (c : ι → ι → ℝ) (hc : ∀ x y, 0 ≤ c x y) (D ζ : ι → ℝ) :
    ∑ x, ∑ y, c x y * (ζ x * D x - ζ y * D y) ^ 2 ≤
      ∑ x, ∑ y, c x y * (D x - D y) * (ζ x ^ 2 * D x - ζ y ^ 2 * D y) +
        (1 / 2 : ℝ) * ∑ x, ∑ y, c x y * (D x ^ 2 + D y ^ 2) * (ζ x - ζ y) ^ 2 := by
  have hsum :
      ∑ x, ∑ y, c x y * (ζ x * D x - ζ y * D y) ^ 2 -
          ∑ x, ∑ y, c x y * (D x - D y) * (ζ x ^ 2 * D x - ζ y ^ 2 * D y) =
        ∑ x, ∑ y, c x y * (D x * D y) * (ζ x - ζ y) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro y _
    have hedge := caccioppoli_edge_identity (D x) (D y) (ζ x) (ζ y)
    linarith [congrArg (fun t => c x y * t) hedge]
  have herr :
      ∑ x, ∑ y, c x y * (D x * D y) * (ζ x - ζ y) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ x, ∑ y, c x y * (D x ^ 2 + D y ^ 2) * (ζ x - ζ y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro x _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro y _
    have hxy : 2 * (D x * D y) ≤ D x ^ 2 + D y ^ 2 := by
      nlinarith [sq_nonneg (D x - D y)]
    have hnonneg : 0 ≤ c x y * (ζ x - ζ y) ^ 2 := mul_nonneg (hc x y) (sq_nonneg _)
    nlinarith
  linarith

/-- Weighted `L^2(m)` Cauchy–Schwarz inequality on a finite set. -/
theorem weighted_sum_mul_sq_le {ι : Type*} [Fintype ι]
    (m f g : ι → ℝ) (hm : ∀ k, 0 ≤ m k) :
    (∑ k, m k * f k * g k) ^ 2 ≤
      (∑ k, m k * (f k) ^ 2) * (∑ k, m k * (g k) ^ 2) := by
  have hrew :
      ∑ k, m k * f k * g k =
        ∑ k, (Real.sqrt (m k) * f k) * (Real.sqrt (m k) * g k) := by
    refine Finset.sum_congr rfl ?_
    intro k _
    have hsq : Real.sqrt (m k) * Real.sqrt (m k) = m k := Real.mul_self_sqrt (hm k)
    calc
      m k * f k * g k = (Real.sqrt (m k) * Real.sqrt (m k)) * f k * g k := by rw [hsq]
      _ = (Real.sqrt (m k) * f k) * (Real.sqrt (m k) * g k) := by ring
  have hrew_f :
      ∑ k, m k * (f k) ^ 2 = ∑ k, (Real.sqrt (m k) * f k) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [mul_pow, Real.sq_sqrt (hm k)]
  have hrew_g :
      ∑ k, m k * (g k) ^ 2 = ∑ k, (Real.sqrt (m k) * g k) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [mul_pow, Real.sq_sqrt (hm k)]
  rw [hrew, hrew_f, hrew_g]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => Real.sqrt (m k) * f k) (fun k => Real.sqrt (m k) * g k)

theorem regular_part_holder_bound {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (hm : ∀ k, 0 ≤ m k)
    (C D : ι → ι → ℝ) (g : ι → ℝ) {cR : ℝ} (hcR : 0 ≤ cR)
    (i j : ι)
    (hi : D i i = ∑ k, m k * C i k * g k)
    (hj : D i j = ∑ k, m k * C j k * g k)
    (hg : ∑ k, m k * (g k) ^ 2 ≤ cR ^ 2) :
    |D i j - D i i| ≤ cR * Real.sqrt (∑ k, m k * (C i k - C j k) ^ 2) := by
  have hdiff : D i j - D i i = ∑ k, m k * (C j k - C i k) * g k := by
    rw [hj, hi, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have hcs := weighted_sum_mul_sq_le m (fun k => C j k - C i k) g hm
  have hsymm :
      ∑ k, m k * (C j k - C i k) ^ 2 = ∑ k, m k * (C i k - C j k) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have hC_nonneg : 0 ≤ ∑ k, m k * (C i k - C j k) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro k _
    exact mul_nonneg (hm k) (sq_nonneg _)
  have hsq :
      (D i j - D i i) ^ 2 ≤ (cR * Real.sqrt (∑ k, m k * (C i k - C j k) ^ 2)) ^ 2 := by
    rw [hdiff]
    calc
      (∑ k, m k * (C j k - C i k) * g k) ^ 2
          ≤ (∑ k, m k * (C j k - C i k) ^ 2) * (∑ k, m k * (g k) ^ 2) := hcs
      _ = (∑ k, m k * (C i k - C j k) ^ 2) * (∑ k, m k * (g k) ^ 2) := by rw [hsymm]
      _ ≤ (∑ k, m k * (C i k - C j k) ^ 2) * cR ^ 2 :=
          mul_le_mul_of_nonneg_left hg hC_nonneg
      _ = (cR * Real.sqrt (∑ k, m k * (C i k - C j k) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC_nonneg, mul_comm]
  have hrhs_nonneg : 0 ≤ cR * Real.sqrt (∑ k, m k * (C i k - C j k) ^ 2) :=
    mul_nonneg hcR (Real.sqrt_nonneg _)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hrhs_nonneg)

/-! ## 2. Fourth-Row Expansion and Dyadic Scale Bounds `O_R(r^{5/2})` and `O_R(r^{1/2})` -/

/-- Exact fourth-row polynomial expansion of `C_{ij}^4 - K_{ij}^4 - 4 D_{ii} K_{ij}^3` in terms of
`K_{ij}` and `D_{ij} = C_{ij} - K_{ij}`. -/
theorem fourth_row_expansion_in_K (Cij Kij Dii : ℝ) :
    Cij ^ 4 - Kij ^ 4 - 4 * Dii * Kij ^ 3 =
      4 * Kij ^ 3 * ((Cij - Kij) - Dii) +
        6 * Kij ^ 2 * (Cij - Kij) ^ 2 +
        4 * Kij * (Cij - Kij) ^ 3 +
        (Cij - Kij) ^ 4 := by
  ring

theorem fourth_row_expansion_in_C (Cij Kij Dii : ℝ) :
    Cij ^ 4 - Kij ^ 4 - 4 * Dii * Kij ^ 3 =
      4 * Cij ^ 3 * ((Cij - Kij) - Dii) +
        (-6 * (Cij - Kij) ^ 2 + 12 * Dii * (Cij - Kij)) * Cij ^ 2 +
        (4 * (Cij - Kij) ^ 3 - 12 * Dii * (Cij - Kij) ^ 2) * Cij +
        (-(Cij - Kij) ^ 4 + 4 * Dii * (Cij - Kij) ^ 3) := by
  ring

/-- Pointwise bound on the difference between `C^4 - K^4 - 4 D_{ii} K^3` and
`4 C^3 (D_{ij} - D_{ii})` when `|C_{ij} - K_{ij}| ≤ M` and `|D_{ii}| ≤ M`. -/
theorem fourth_row_replace_K3_by_C3_bound {Cij Kij Dii M : ℝ}
    (hM : 0 ≤ M) (hD : |Cij - Kij| ≤ M) (hDii : |Dii| ≤ M) :
    |(Cij ^ 4 - Kij ^ 4 - 4 * Dii * Kij ^ 3) - 4 * Cij ^ 3 * ((Cij - Kij) - Dii)| ≤
      18 * M ^ 2 * Cij ^ 2 + 16 * M ^ 3 * |Cij| + 5 * M ^ 4 := by
  have hexp := fourth_row_expansion_in_C Cij Kij Dii
  have hrew :
      (Cij ^ 4 - Kij ^ 4 - 4 * Dii * Kij ^ 3) - 4 * Cij ^ 3 * ((Cij - Kij) - Dii) =
        (-6 * (Cij - Kij) ^ 2 + 12 * Dii * (Cij - Kij)) * Cij ^ 2 +
          (4 * (Cij - Kij) ^ 3 - 12 * Dii * (Cij - Kij) ^ 2) * Cij +
          (-(Cij - Kij) ^ 4 + 4 * Dii * (Cij - Kij) ^ 3) := by
    linarith
  rw [hrew]
  set d := Cij - Kij
  have hd2 : d ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
  have hd_abs : |d| ≤ M := hD
  have h1 : |(-6 * d ^ 2 + 12 * Dii * d) * Cij ^ 2| ≤ 18 * M ^ 2 * Cij ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg Cij)]
    have hcoeff : |-6 * d ^ 2 + 12 * Dii * d| ≤ 18 * M ^ 2 := by
      calc
        |-6 * d ^ 2 + 12 * Dii * d| ≤ |-6 * d ^ 2| + |12 * Dii * d| := abs_add_le _ _
        _ = 6 * d ^ 2 + 12 * (|Dii| * |d|) := by
            simp [abs_mul, abs_of_nonneg (sq_nonneg d)]
            ring
        _ ≤ 6 * M ^ 2 + 12 * (M * M) := by
            have hmul : |Dii| * |d| ≤ M * M :=
              mul_le_mul hDii hd_abs (abs_nonneg _) hM
            linarith
        _ = 18 * M ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg Cij)
  have hd3 : |d| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg d) hd_abs 3
  have hd4 : |d| ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (abs_nonneg d) hd_abs 4
  have h2 : |(4 * d ^ 3 - 12 * Dii * d ^ 2) * Cij| ≤ 16 * M ^ 3 * |Cij| := by
    rw [abs_mul]
    have hcoeff : |4 * d ^ 3 - 12 * Dii * d ^ 2| ≤ 16 * M ^ 3 := by
      calc
        |4 * d ^ 3 - 12 * Dii * d ^ 2| ≤ |4 * d ^ 3| + |12 * Dii * d ^ 2| := abs_sub _ _
        _ = 4 * |d| ^ 3 + 12 * (|Dii| * d ^ 2) := by
            simp [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg d)]
            ring
        _ ≤ 4 * M ^ 3 + 12 * (M * M ^ 2) := by
            have hmul : |Dii| * d ^ 2 ≤ M * M ^ 2 :=
              mul_le_mul hDii hd2 (sq_nonneg d) hM
            linarith
        _ = 16 * M ^ 3 := by ring
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg Cij)
  have h3 : |-d ^ 4 + 4 * Dii * d ^ 3| ≤ 5 * M ^ 4 := by
    calc
      |-d ^ 4 + 4 * Dii * d ^ 3| ≤ |-d ^ 4| + |4 * Dii * d ^ 3| := abs_add_le _ _
      _ = |d| ^ 4 + 4 * (|Dii| * |d| ^ 3) := by
          simp [abs_mul, abs_pow]
          ring
      _ ≤ M ^ 4 + 4 * (M * M ^ 3) := by
          have hmul : |Dii| * |d| ^ 3 ≤ M * M ^ 3 :=
            mul_le_mul hDii hd3 (pow_nonneg (abs_nonneg d) 3) hM
          linarith
      _ = 5 * M ^ 4 := by ring
  calc
    |(-6 * d ^ 2 + 12 * Dii * d) * Cij ^ 2 +
        (4 * d ^ 3 - 12 * Dii * d ^ 2) * Cij +
        (-d ^ 4 + 4 * Dii * d ^ 3)|
      ≤ |(-6 * d ^ 2 + 12 * Dii * d) * Cij ^ 2 + (4 * d ^ 3 - 12 * Dii * d ^ 2) * Cij| +
          |-d ^ 4 + 4 * Dii * d ^ 3| := abs_add_le _ _
    _ ≤ |(-6 * d ^ 2 + 12 * Dii * d) * Cij ^ 2| +
          |(4 * d ^ 3 - 12 * Dii * d ^ 2) * Cij| +
          |-d ^ 4 + 4 * Dii * d ^ 3| := by
          linarith [abs_add_le ((-6 * d ^ 2 + 12 * Dii * d) * Cij ^ 2)
            ((4 * d ^ 3 - 12 * Dii * d ^ 2) * Cij)]
    _ ≤ 18 * M ^ 2 * Cij ^ 2 + 16 * M ^ 3 * |Cij| + 5 * M ^ 4 := by linarith

theorem dyadic_first_power_holder_bound {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (Cr D rowDiffSq : ι → ι → ℝ)
    (hCr : ∀ i j, 0 ≤ Cr i j)
    (hrow_nonneg : ∀ i j, 0 ≤ rowDiffSq i j)
    {cR c1 c0 r : ℝ} (hcR : 0 ≤ cR) (hc1 : 0 ≤ c1) (hc0 : 0 ≤ c0) (hr : 0 ≤ r)
    (hHolder : ∀ i j, |D i j - D i i| ≤ cR * Real.sqrt (rowDiffSq i j))
    (hmass : ∑ i, ∑ j, m i * m j * Cr i j ≤ c1 * r ^ 2)
    (hvacK : ∑ i, ∑ j, m i * m j * Cr i j * rowDiffSq i j ≤ c0 * r ^ 3) :
    ∑ i, ∑ j, m i * m j * Cr i j * |D i j - D i i| ≤
      cR * Real.sqrt (c1 * c0) * (r ^ 2 * Real.sqrt r) := by
  have hstep1 :
      ∑ i, ∑ j, m i * m j * Cr i j * |D i j - D i i| ≤
        cR * ∑ i, ∑ j, m i * m j * Cr i j * Real.sqrt (rowDiffSq i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro j _
    have hw : 0 ≤ m i * m j * Cr i j := mul_nonneg (mul_nonneg (hm i) (hm j)) (hCr i j)
    calc
      m i * m j * Cr i j * |D i j - D i i|
          ≤ m i * m j * Cr i j * (cR * Real.sqrt (rowDiffSq i j)) :=
            mul_le_mul_of_nonneg_left (hHolder i j) hw
      _ = cR * (m i * m j * Cr i j * Real.sqrt (rowDiffSq i j)) := by ring
  let w : ι × ι → ℝ := fun p => m p.1 * m p.2 * Cr p.1 p.2
  have hw_nonneg : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (mul_nonneg (hm p.1) (hm p.2)) (hCr p.1 p.2)
  have hcs := weighted_sum_mul_sq_le w (fun _ => (1 : ℝ))
    (fun p => Real.sqrt (rowDiffSq p.1 p.2)) hw_nonneg
  have hprod_sum :
      ∑ i, ∑ j, m i * m j * Cr i j * Real.sqrt (rowDiffSq i j) =
        ∑ p : ι × ι, w p * 1 * Real.sqrt (rowDiffSq p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    dsimp [w]
    ring
  have hprod_mass :
      ∑ p : ι × ι, w p * (1 : ℝ) ^ 2 = ∑ i, ∑ j, m i * m j * Cr i j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    dsimp [w]
    ring
  have hprod_vacK :
      ∑ p : ι × ι, w p * (Real.sqrt (rowDiffSq p.1 p.2)) ^ 2 =
        ∑ i, ∑ j, m i * m j * Cr i j * rowDiffSq i j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Real.sq_sqrt (hrow_nonneg i j)]
  have hsum_nonneg :
      0 ≤ ∑ i, ∑ j, m i * m j * Cr i j * Real.sqrt (rowDiffSq i j) := by
    refine Finset.sum_nonneg ?_
    intro i _
    refine Finset.sum_nonneg ?_
    intro j _
    exact mul_nonneg (mul_nonneg (mul_nonneg (hm i) (hm j)) (hCr i j)) (Real.sqrt_nonneg _)
  have hsq :
      (∑ i, ∑ j, m i * m j * Cr i j * Real.sqrt (rowDiffSq i j)) ^ 2 ≤
        (Real.sqrt (c1 * c0) * (r ^ 2 * Real.sqrt r)) ^ 2 := by
    rw [hprod_sum]
    rw [hprod_mass, hprod_vacK] at hcs
    have hmass_nonneg : 0 ≤ ∑ i, ∑ j, m i * m j * Cr i j := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hm i) (hm j)) (hCr i j)
    have hvac_nonneg : 0 ≤ c0 * r ^ 3 := mul_nonneg hc0 (pow_nonneg hr 3)
    calc
      (∑ p : ι × ι, w p * 1 * Real.sqrt (rowDiffSq p.1 p.2)) ^ 2
          ≤ (∑ i, ∑ j, m i * m j * Cr i j) *
              (∑ i, ∑ j, m i * m j * Cr i j * rowDiffSq i j) := hcs
      _ ≤ (c1 * r ^ 2) * (c0 * r ^ 3) :=
          mul_le_mul hmass hvacK
            (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (hm i) (hm j)) (hCr i j)) (hrow_nonneg i j))
            (mul_nonneg hc1 (sq_nonneg r))
      _ = (c1 * c0) * (r ^ 4 * r) := by ring
      _ = (Real.sqrt (c1 * c0) * (r ^ 2 * Real.sqrt r)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hc1 hc0), Real.sq_sqrt hr]
          ring
  have hrhs_nonneg : 0 ≤ Real.sqrt (c1 * c0) * (r ^ 2 * Real.sqrt r) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg r) (Real.sqrt_nonneg _))
  have hsqrt_le :
      ∑ i, ∑ j, m i * m j * Cr i j * Real.sqrt (rowDiffSq i j) ≤
        Real.sqrt (c1 * c0) * (r ^ 2 * Real.sqrt r) := by
    have habs := (abs_le_of_sq_le_sq' hsq hrhs_nonneg).2
    exact habs
  calc
    ∑ i, ∑ j, m i * m j * Cr i j * |D i j - D i i|
        ≤ cR * ∑ i, ∑ j, m i * m j * Cr i j * Real.sqrt (rowDiffSq i j) := hstep1
    _ ≤ cR * (Real.sqrt (c1 * c0) * (r ^ 2 * Real.sqrt r)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hcR
    _ = cR * Real.sqrt (c1 * c0) * (r ^ 2 * Real.sqrt r) := by ring

theorem dyadic_cubic_holder_bound {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (Cr H3r D rowDiffSq : ι → ι → ℝ)
    (hCr : ∀ i j, 0 ≤ Cr i j)
    (hrow_nonneg : ∀ i j, 0 ≤ rowDiffSq i j)
    {cR c1 c0 c3 r : ℝ} (hcR : 0 ≤ cR) (hc1 : 0 ≤ c1) (hc0 : 0 ≤ c0) (hc3 : 0 ≤ c3)
    (hr : 0 < r)
    (hH3 : ∀ i j, H3r i j ≤ c3 * r⁻¹ ^ 2 * Cr i j)
    (hHolder : ∀ i j, |D i j - D i i| ≤ cR * Real.sqrt (rowDiffSq i j))
    (hmass : ∑ i, ∑ j, m i * m j * Cr i j ≤ c1 * r ^ 2)
    (hvacK : ∑ i, ∑ j, m i * m j * Cr i j * rowDiffSq i j ≤ c0 * r ^ 3) :
    ∑ i, ∑ j, m i * m j * H3r i j * |D i j - D i i| ≤
      c3 * cR * Real.sqrt (c1 * c0) * Real.sqrt r := by
  have h1 := dyadic_first_power_holder_bound m hm Cr D rowDiffSq hCr hrow_nonneg
    hcR hc1 hc0 (le_of_lt hr) hHolder hmass hvacK
  have hstep :
      ∑ i, ∑ j, m i * m j * H3r i j * |D i j - D i i| ≤
        (c3 * r⁻¹ ^ 2) * ∑ i, ∑ j, m i * m j * Cr i j * |D i j - D i i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro j _
    have hnonneg : 0 ≤ m i * m j * |D i j - D i i| :=
      mul_nonneg (mul_nonneg (hm i) (hm j)) (abs_nonneg _)
    calc
      m i * m j * H3r i j * |D i j - D i i|
          = H3r i j * (m i * m j * |D i j - D i i|) := by ring
      _ ≤ (c3 * r⁻¹ ^ 2 * Cr i j) * (m i * m j * |D i j - D i i|) :=
          mul_le_mul_of_nonneg_right (hH3 i j) hnonneg
      _ = (c3 * r⁻¹ ^ 2) * (m i * m j * Cr i j * |D i j - D i i|) := by ring
  have hr0 : r ≠ 0 := ne_of_gt hr
  calc
    ∑ i, ∑ j, m i * m j * H3r i j * |D i j - D i i|
        ≤ (c3 * r⁻¹ ^ 2) * (cR * Real.sqrt (c1 * c0) * (r ^ 2 * Real.sqrt r)) :=
          le_trans hstep (mul_le_mul_of_nonneg_left h1 (mul_nonneg hc3 (sq_nonneg _)))
    _ = c3 * cR * Real.sqrt (c1 * c0) * Real.sqrt r := by
        field_simp [hr0]

/-- Dyadic summability of the `r^{1/2}` scale bound over `r = 2^{-n}` (`n ∈ ℕ`). -/
theorem summable_dyadic_sqrt :
    Summable (fun n : ℕ => Real.sqrt ((2 : ℝ)⁻¹ ^ n)) := by
  have hrew : (fun n : ℕ => Real.sqrt ((2 : ℝ)⁻¹ ^ n)) = fun n : ℕ => (Real.sqrt 2⁻¹) ^ n := by
    ext n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [hrew]
  refine summable_geometric_of_lt_one (Real.sqrt_nonneg _) ?_
  have hlt : (2 : ℝ)⁻¹ < 1 := by norm_num
  calc
    Real.sqrt (2 : ℝ)⁻¹ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) hlt
    _ = 1 := Real.sqrt_one

theorem fourth_row_symmetrization_multiplier {wi wj fi fj : ℝ}
    (hfi : fi ≠ 0) (hfj : fj ≠ 0) :
    wi * (fi / fj - 1) + wj * (fj / fi - 1) =
      (fi - fj) * (wi / fj - wj / fi) := by
  field_simp [hfi, hfj]
  ring

theorem fourth_row_symmetrization_lipschitz_bound
    {wi wj fi fj ti tj fmin fmax Wmax Lf Lw : ℝ}
    (hfmin : 0 < fmin)
    (hfi_lo : fmin ≤ fi) (hfj_lo : fmin ≤ fj)
    (hfi_hi : fi ≤ fmax)
    (hwj : |wj| ≤ Wmax)
    (hLf : 0 ≤ Lf) (hLw : 0 ≤ Lw)
    (hf_lip : |fi - fj| ≤ Lf * |ti - tj|)
    (hw_lip : |wi - wj| ≤ Lw * |ti - tj|) :
    |wi * (fi / fj - 1) + wj * (fj / fi - 1)| ≤
      (Lf * (Lw * fmax + Wmax * Lf) / fmin ^ 2) * |ti - tj| ^ 2 := by
  have hfi_pos : 0 < fi := lt_of_lt_of_le hfmin hfi_lo
  have hfj_pos : 0 < fj := lt_of_lt_of_le hfmin hfj_lo
  have hfmax_pos : 0 < fmax := lt_of_lt_of_le hfi_pos hfi_hi
  have hWmax_nonneg : 0 ≤ Wmax := le_trans (abs_nonneg wj) hwj
  rw [fourth_row_symmetrization_multiplier (ne_of_gt hfi_pos) (ne_of_gt hfj_pos)]
  have hfrac :
      wi / fj - wj / fi = ((wi - wj) * fi + wj * (fi - fj)) / (fi * fj) := by
    field_simp [ne_of_gt hfi_pos, ne_of_gt hfj_pos]
    ring
  rw [hfrac, abs_mul, abs_div, abs_of_pos (mul_pos hfi_pos hfj_pos)]
  have hnum :
      |(wi - wj) * fi + wj * (fi - fj)| ≤ (Lw * fmax + Wmax * Lf) * |ti - tj| := by
    calc
      |(wi - wj) * fi + wj * (fi - fj)|
          ≤ |(wi - wj) * fi| + |wj * (fi - fj)| := abs_add_le _ _
      _ = |wi - wj| * fi + |wj| * |fi - fj| := by
          rw [abs_mul, abs_mul, abs_of_pos hfi_pos]
      _ ≤ (Lw * |ti - tj|) * fmax + Wmax * (Lf * |ti - tj|) := by
          have h1 : |wi - wj| * fi ≤ (Lw * |ti - tj|) * fmax :=
            mul_le_mul hw_lip hfi_hi (le_of_lt hfi_pos)
              (mul_nonneg hLw (abs_nonneg _))
          have h2 : |wj| * |fi - fj| ≤ Wmax * (Lf * |ti - tj|) :=
            mul_le_mul hwj hf_lip (abs_nonneg _) hWmax_nonneg
          linarith
      _ = (Lw * fmax + Wmax * Lf) * |ti - tj| := by ring
  have hden : fmin ^ 2 ≤ fi * fj := by
    calc
      fmin ^ 2 = fmin * fmin := sq fmin
      _ ≤ fi * fj := mul_le_mul hfi_lo hfj_lo (le_of_lt hfmin) (le_of_lt hfi_pos)
  have hquot :
      |(wi - wj) * fi + wj * (fi - fj)| / (fi * fj) ≤
        ((Lw * fmax + Wmax * Lf) * |ti - tj|) / fmin ^ 2 := by
    calc
      |(wi - wj) * fi + wj * (fi - fj)| / (fi * fj)
          ≤ ((Lw * fmax + Wmax * Lf) * |ti - tj|) / (fi * fj) :=
            div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hfi_pos hfj_pos))
      _ ≤ ((Lw * fmax + Wmax * Lf) * |ti - tj|) / fmin ^ 2 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (by nlinarith) (abs_nonneg _))
            (sq_pos_of_pos hfmin) hden
  calc
    |fi - fj| * (|(wi - wj) * fi + wj * (fi - fj)| / (fi * fj))
        ≤ (Lf * |ti - tj|) * (((Lw * fmax + Wmax * Lf) * |ti - tj|) / fmin ^ 2) :=
          mul_le_mul hf_lip hquot (div_nonneg (abs_nonneg _) (le_of_lt (mul_pos hfi_pos hfj_pos)))
            (mul_nonneg hLf (abs_nonneg _))
    _ = (Lf * (Lw * fmax + Wmax * Lf) / fmin ^ 2) * |ti - tj| ^ 2 := by ring

theorem fourth_row_symmetric_cutoff_sum {ι : Type*} [Fintype ι]
    (m w f : ι → ℝ) (hf : ∀ i, f i ≠ 0)
    (Ψ : ι → ι → ℝ) (hΨ : ∀ i j, Ψ i j = Ψ j i) :
    ∑ i, ∑ j, m i * m j * w i * (f i / f j - 1) * Ψ i j =
      (1 / 2 : ℝ) *
        ∑ i, ∑ j, m i * m j * ((f i - f j) * (w i / f j - w j / f i)) * Ψ i j := by
  have hswap :
      ∑ i, ∑ j, m i * m j * w i * (f i / f j - 1) * Ψ i j =
        ∑ i, ∑ j, m i * m j * w j * (f j / f i - 1) * Ψ i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hΨ j i]
    ring
  have hdouble :
      2 * ∑ i, ∑ j, m i * m j * w i * (f i / f j - 1) * Ψ i j =
        ∑ i, ∑ j, m i * m j * ((f i - f j) * (w i / f j - w j / f i)) * Ψ i j := by
    calc
      2 * ∑ i, ∑ j, m i * m j * w i * (f i / f j - 1) * Ψ i j
          = (∑ i, ∑ j, m i * m j * w i * (f i / f j - 1) * Ψ i j) +
              (∑ i, ∑ j, m i * m j * w j * (f j / f i - 1) * Ψ i j) := by
              linarith [hswap]
      _ = ∑ i, ∑ j, m i * m j *
            (w i * (f i / f j - 1) + w j * (f j / f i - 1)) * Ψ i j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
      _ = ∑ i, ∑ j, m i * m j * ((f i - f j) * (w i / f j - w j / f i)) * Ψ i j := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [fourth_row_symmetrization_multiplier (hf i) (hf j)]
  linarith

theorem cube_row_measure_conversion {ι : Type*}
    (F : ι → ι → ℝ) (f dc : ι → ℝ) (i j : ι)
    (hfi : 0 < f i) (hfj : 0 < f j) :
    (F i j) ^ 3 * dc j =
      (Real.sqrt (f i / f j)) ^ 3 * ((physicalKernel F f i j) ^ 3 * ((f j) ^ 3 * dc j)) := by
  unfold physicalKernel
  have hfi0 : f i ≠ 0 := ne_of_gt hfi
  have hfj0 : f j ≠ 0 := ne_of_gt hfj
  have hsqrt_div : Real.sqrt (f i / f j) = Real.sqrt (f i) / Real.sqrt (f j) :=
    Real.sqrt_div (le_of_lt hfi) (f j)
  have hsqrt_mul : Real.sqrt (f i * f j) = Real.sqrt (f i) * Real.sqrt (f j) :=
    Real.sqrt_mul (le_of_lt hfi) (f j)
  have hsfi : Real.sqrt (f i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hfi)
  have hsfj : Real.sqrt (f j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hfj)
  have hfj_sq : (Real.sqrt (f j)) ^ 2 = f j := Real.sq_sqrt (le_of_lt hfj)
  rw [hsqrt_div, hsqrt_mul]
  have hpow6 : (Real.sqrt (f j)) ^ 6 = (f j) ^ 3 := by
    calc
      (Real.sqrt (f j)) ^ 6 = ((Real.sqrt (f j)) ^ 2) ^ 3 := by ring
      _ = (f j) ^ 3 := by rw [hfj_sq]
  field_simp [hsfi, hsfj, hfi0, hfj0]
  rw [hpow6]

theorem cube_row_conversion_factor_bound {fi fj fmin fmax : ℝ}
    (hfmin : 0 < fmin)
    (hfi_lo : fmin ≤ fi) (hfj_lo : fmin ≤ fj)
    (hfi_hi : fi ≤ fmax) (hfj_hi : fj ≤ fmax) :
    |(Real.sqrt (fi / fj)) ^ 3 - 1| ≤ (3 * fmax / (2 * fmin ^ 2)) * |fi - fj| := by
  have hfi_pos : 0 < fi := lt_of_lt_of_le hfmin hfi_lo
  have hfj_pos : 0 < fj := lt_of_lt_of_le hfmin hfj_lo
  set u := Real.sqrt fi
  set v := Real.sqrt fj
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hfi_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hfj_pos
  have hu_sq : u ^ 2 = fi := Real.sq_sqrt (le_of_lt hfi_pos)
  have hv_sq : v ^ 2 = fj := Real.sq_sqrt (le_of_lt hfj_pos)
  have hdiv : Real.sqrt (fi / fj) = u / v := Real.sqrt_div (le_of_lt hfi_pos) fj
  rw [hdiv]
  have halg :
      (u / v) ^ 3 - 1 = ((fi - fj) * (u ^ 2 + u * v + v ^ 2)) / ((u + v) * v ^ 3) := by
    have hv0 : v ≠ 0 := ne_of_gt hv_pos
    have huv0 : u + v ≠ 0 := ne_of_gt (add_pos hu_pos hv_pos)
    rw [← hu_sq, ← hv_sq]
    field_simp [hv0, huv0]
    ring
  rw [halg, abs_div, abs_mul]
  have hquad_pos : 0 ≤ u ^ 2 + u * v + v ^ 2 := by positivity
  have hden_pos : 0 < (u + v) * v ^ 3 := by positivity
  rw [abs_of_nonneg hquad_pos, abs_of_pos hden_pos]
  have huv_le : u * v ≤ fmax := by
    have hsq_uv : (u * v) ^ 2 ≤ fmax ^ 2 := by
      rw [mul_pow, hu_sq, hv_sq, sq fmax]
      exact mul_le_mul hfi_hi hfj_hi (le_of_lt hfj_pos) (le_trans (le_of_lt hfi_pos) hfi_hi)
    exact (abs_le_of_sq_le_sq' hsq_uv (le_trans (le_of_lt hfi_pos) hfi_hi)).2
  have hnum_le : u ^ 2 + u * v + v ^ 2 ≤ 3 * fmax := by
    rw [hu_sq, hv_sq]
    linarith
  have hu_lo : Real.sqrt fmin ≤ u := Real.sqrt_le_sqrt hfi_lo
  have hv_lo : Real.sqrt fmin ≤ v := Real.sqrt_le_sqrt hfj_lo
  have hden_ge : 2 * fmin ^ 2 ≤ (u + v) * v ^ 3 := by
    have h1 : 2 * Real.sqrt fmin ≤ u + v := by linarith
    have h2 : fmin * Real.sqrt fmin ≤ v ^ 3 := by
      calc
        fmin * Real.sqrt fmin = (Real.sqrt fmin) ^ 2 * Real.sqrt fmin := by
            rw [Real.sq_sqrt (le_of_lt hfmin)]
        _ = (Real.sqrt fmin) ^ 3 := by ring
        _ ≤ v ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv_lo 3
    calc
      2 * fmin ^ 2 = (2 * Real.sqrt fmin) * (fmin * Real.sqrt fmin) := by
          have hsq : Real.sqrt fmin * Real.sqrt fmin = fmin :=
            Real.mul_self_sqrt (le_of_lt hfmin)
          calc
            2 * fmin ^ 2 = 2 * fmin * (Real.sqrt fmin * Real.sqrt fmin) := by
                rw [hsq]
                ring
            _ = (2 * Real.sqrt fmin) * (fmin * Real.sqrt fmin) := by ring
      _ ≤ (u + v) * v ^ 3 :=
          mul_le_mul h1 h2 (by positivity) (le_of_lt (add_pos hu_pos hv_pos))
  calc
    |fi - fj| * (u ^ 2 + u * v + v ^ 2) / ((u + v) * v ^ 3)
        ≤ (|fi - fj| * (3 * fmax)) / ((u + v) * v ^ 3) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)
          exact mul_le_mul_of_nonneg_left hnum_le (abs_nonneg _)
    _ ≤ (|fi - fj| * (3 * fmax)) / (2 * fmin ^ 2) := by
          refine div_le_div_of_nonneg_left ?_ (by positivity) hden_ge
          have hfmax_nonneg : 0 ≤ fmax := le_trans (le_of_lt hfi_pos) hfi_hi
          positivity
    _ = (3 * fmax / (2 * fmin ^ 2)) * |fi - fj| := by ring

theorem triangle_sq_telescope (a1 a2 a3 b1 b2 b3 : ℝ) :
    a1 ^ 2 * a2 ^ 2 * a3 ^ 2 - b1 ^ 2 * b2 ^ 2 * b3 ^ 2 =
      (a1 - b1) * (a1 + b1) * a2 ^ 2 * a3 ^ 2 +
        b1 ^ 2 * (a2 - b2) * (a2 + b2) * a3 ^ 2 +
        b1 ^ 2 * b2 ^ 2 * (a3 - b3) * (a3 + b3) := by
  ring

theorem triangle_row_measure_conversion {ι : Type*}
    (F : ι → ι → ℝ) (f dc : ι → ℝ) (i j l : ι)
    (hfi : 0 < f i) (hfj : 0 < f j) (hfl : 0 < f l) :
    (F i j) ^ 2 * (F j l) ^ 2 * (F l i) ^ 2 * dc j * dc l =
      ((f i) ^ 2 / (f j * f l)) *
        ((physicalKernel F f i j) ^ 2 * (physicalKernel F f j l) ^ 2 *
          (physicalKernel F f l i) ^ 2 * ((f j) ^ 3 * dc j) * ((f l) ^ 3 * dc l)) := by
  unfold physicalKernel
  have h1 : (Real.sqrt (f i * f j)) ^ 2 = f i * f j :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hfi) (le_of_lt hfj))
  have h2 : (Real.sqrt (f j * f l)) ^ 2 = f j * f l :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hfj) (le_of_lt hfl))
  have h3 : (Real.sqrt (f l * f i)) ^ 2 = f l * f i :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hfl) (le_of_lt hfi))
  have hfi0 : f i ≠ 0 := ne_of_gt hfi
  have hfj0 : f j ≠ 0 := ne_of_gt hfj
  have hfl0 : f l ≠ 0 := ne_of_gt hfl
  rw [div_pow, div_pow, div_pow, h1, h2, h3]
  field_simp [hfi0, hfj0, hfl0]

theorem triangle_factor_star_tree_bound {fi fj fl fmin fmax : ℝ}
    (hfmin : 0 < fmin)
    (hfi_lo : fmin ≤ fi) (hfj_lo : fmin ≤ fj) (hfl_lo : fmin ≤ fl)
    (hfi_hi : fi ≤ fmax) (hfj_hi : fj ≤ fmax) :
    |fi ^ 2 / (fj * fl) - 1| ≤ (fmax / fmin ^ 2) * (|fi - fj| + |fi - fl|) := by
  have hfi_pos : 0 < fi := lt_of_lt_of_le hfmin hfi_lo
  have hfj_pos : 0 < fj := lt_of_lt_of_le hfmin hfj_lo
  have hfl_pos : 0 < fl := lt_of_lt_of_le hfmin hfl_lo
  have hfmax_pos : 0 < fmax := lt_of_lt_of_le hfi_pos hfi_hi
  have halg : fi ^ 2 / (fj * fl) - 1 = (fi * (fi - fj) + fj * (fi - fl)) / (fj * fl) := by
    field_simp [ne_of_gt hfj_pos, ne_of_gt hfl_pos]
    ring
  rw [halg, abs_div, abs_of_pos (mul_pos hfj_pos hfl_pos)]
  have hnum : |fi * (fi - fj) + fj * (fi - fl)| ≤ fmax * (|fi - fj| + |fi - fl|) := by
    calc
      |fi * (fi - fj) + fj * (fi - fl)|
          ≤ |fi * (fi - fj)| + |fj * (fi - fl)| := abs_add_le _ _
      _ = fi * |fi - fj| + fj * |fi - fl| := by
          rw [abs_mul, abs_mul, abs_of_pos hfi_pos, abs_of_pos hfj_pos]
      _ ≤ fmax * |fi - fj| + fmax * |fi - fl| := by
          have h1 : fi * |fi - fj| ≤ fmax * |fi - fj| :=
            mul_le_mul_of_nonneg_right hfi_hi (abs_nonneg _)
          have h2 : fj * |fi - fl| ≤ fmax * |fi - fl| :=
            mul_le_mul_of_nonneg_right hfj_hi (abs_nonneg _)
          linarith
      _ = fmax * (|fi - fj| + |fi - fl|) := by ring
  have hden : fmin ^ 2 ≤ fj * fl := by
    calc
      fmin ^ 2 = fmin * fmin := sq fmin
      _ ≤ fj * fl := mul_le_mul hfj_lo hfl_lo (le_of_lt hfmin) (le_of_lt hfj_pos)
  calc
    |fi * (fi - fj) + fj * (fi - fl)| / (fj * fl)
        ≤ (fmax * (|fi - fj| + |fi - fl|)) / (fj * fl) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hfj_pos hfl_pos))
    _ ≤ (fmax * (|fi - fj| + |fi - fl|)) / fmin ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hfmin) hden
    _ = (fmax / fmin ^ 2) * (|fi - fj| + |fi - fl|) := by ring

theorem triangle_factor_path_tree_bound {fi fj fl fmin fmax : ℝ}
    (hfmin : 0 < fmin)
    (hfi_lo : fmin ≤ fi) (hfj_lo : fmin ≤ fj) (hfl_lo : fmin ≤ fl)
    (hfi_hi : fi ≤ fmax) (hfj_hi : fj ≤ fmax) :
    |fi ^ 2 / (fj * fl) - 1| ≤ (2 * fmax / fmin ^ 2) * (|fi - fj| + |fj - fl|) := by
  have hfi_pos : 0 < fi := lt_of_lt_of_le hfmin hfi_lo
  have hfj_pos : 0 < fj := lt_of_lt_of_le hfmin hfj_lo
  have hfl_pos : 0 < fl := lt_of_lt_of_le hfmin hfl_lo
  have hfmax_pos : 0 < fmax := lt_of_lt_of_le hfi_pos hfi_hi
  have halg : fi ^ 2 / (fj * fl) - 1 = ((fi + fj) * (fi - fj) + fj * (fj - fl)) / (fj * fl) := by
    field_simp [ne_of_gt hfj_pos, ne_of_gt hfl_pos]
    ring
  rw [halg, abs_div, abs_of_pos (mul_pos hfj_pos hfl_pos)]
  have hnum : |(fi + fj) * (fi - fj) + fj * (fj - fl)| ≤ 2 * fmax * (|fi - fj| + |fj - fl|) := by
    calc
      |(fi + fj) * (fi - fj) + fj * (fj - fl)|
          ≤ |(fi + fj) * (fi - fj)| + |fj * (fj - fl)| := abs_add_le _ _
      _ = (fi + fj) * |fi - fj| + fj * |fj - fl| := by
          rw [abs_mul, abs_mul, abs_of_pos (add_pos hfi_pos hfj_pos), abs_of_pos hfj_pos]
      _ ≤ (2 * fmax) * |fi - fj| + (2 * fmax) * |fj - fl| := by
          have h1 : (fi + fj) * |fi - fj| ≤ (2 * fmax) * |fi - fj| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          have h2 : fj * |fj - fl| ≤ (2 * fmax) * |fj - fl| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          linarith
      _ = 2 * fmax * (|fi - fj| + |fj - fl|) := by ring
  have hden : fmin ^ 2 ≤ fj * fl := by
    calc
      fmin ^ 2 = fmin * fmin := sq fmin
      _ ≤ fj * fl := mul_le_mul hfj_lo hfl_lo (le_of_lt hfmin) (le_of_lt hfj_pos)
  calc
    |(fi + fj) * (fi - fj) + fj * (fj - fl)| / (fj * fl)
        ≤ (2 * fmax * (|fi - fj| + |fj - fl|)) / (fj * fl) :=
          div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hfj_pos hfl_pos))
    _ ≤ (2 * fmax * (|fi - fj| + |fj - fl|)) / fmin ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hfmin) hden
    _ = (2 * fmax / fmin ^ 2) * (|fi - fj| + |fj - fl|) := by ring

end Ordered.Curvature

end
