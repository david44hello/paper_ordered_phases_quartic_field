-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeCovariance
public import Ordered.Proofs.LongitudeSpectrum

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Fixed-ring matrix functional calculus, including eigenvalue collisions -/

open scoped RealInnerProductSpace
open Module
namespace Meridian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Meridian E) {b R : ℝ}

def vec (q : ℝ) := (M.symm q).eigenvectorBasis rfl

theorem vec_norm (q : ℝ) (i : Fin (finrank ℝ E)) : ‖M.vec q i‖ = 1 :=
  (M.vec q).norm_eq_one i

theorem apply_vec (q : ℝ) (i : Fin (finrank ℝ E)) :
    M.pencil q (M.vec q i) = M.eig i q • M.vec q i :=
  (M.symm q).apply_eigenvectorBasis rfl i

/-- The exact change of basis identity between two pencils. -/
theorem overlap (p q : ℝ) (i j : Fin (finrank ℝ E)) :
    (M.eig i q - M.eig j p) * ⟪M.vec q i, M.vec p j⟫ =
      (q ^ 2 - p ^ 2) * ⟪M.D (M.vec q i), M.vec p j⟫ := by
  have h : ⟪M.pencil q (M.vec q i), M.vec p j⟫ - ⟪M.pencil p (M.vec q i), M.vec p j⟫ =
      (q ^ 2 - p ^ 2) * ⟪M.D (M.vec q i), M.vec p j⟫ := by
    simp only [pencil, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
      real_inner_smul_left]
    ring
  rwa [M.apply_vec q, M.symm p _ _, M.apply_vec p, real_inner_smul_left,
    real_inner_smul_right, ← sub_mul] at h

private theorem tendsto_overlap {q : ℕ → ℝ} {p : ℝ} (hq : Tendsto q atTop (𝓝 p))
    {i j : Fin (finrank ℝ E)} (hne : M.eig i p ≠ M.eig j p) :
    Tendsto (fun n => ⟪M.vec (q n) i, M.vec p j⟫) atTop (𝓝 0) := by
  have he := ((M.continuous_eig i).tendsto p |>.comp hq).sub
    (tendsto_const_nhds (x := M.eig j p))
  have hd := tendsto_sub_nhds_zero_iff.mpr (hq.pow 2)
  have ht : Tendsto (fun n => (q n ^ 2 - p ^ 2) * ⟪M.D (M.vec (q n) i), M.vec p j⟫)
      atTop (𝓝 0) := by
    refine hd.zero_mul_isBoundedUnder_le
      ⟨‖M.D.toContinuousLinearMap‖, eventually_map.mpr (Eventually.of_forall ?_)⟩
    intro n
    refine (norm_inner_le_norm (𝕜 := ℝ) (M.D (M.vec (q n) i)) (M.vec p j)).trans ?_
    rw [vec_norm, mul_one]
    simpa only [vec_norm, mul_one] using! M.D.toContinuousLinearMap.le_opNorm (M.vec (q n) i)
  have hn := sub_ne_zero.mpr hne
  have hx := ht.div he hn
  rw [zero_div] at hx
  refine hx.congr' ?_
  filter_upwards [he.eventually_ne hn] with n h
  change M.eig i (q n) - M.eig j p ≠ 0 at h
  change (_ * _) / (M.eig i (q n) - M.eig j p) = _
  rw [← M.overlap, mul_div_cancel_left₀ _ h]

/-- Matrix element for spectral multiplier `a` in orthonormal coordinates. -/
def entry (q : ℝ) (a : Fin (finrank ℝ E) → ℝ) (x y : E) : ℝ :=
  ∑ i, a i * ⟪x, M.vec q i⟫ * ⟪M.vec q i, y⟫

theorem entry_expand (p q : ℝ) (a : Fin (finrank ℝ E) → ℝ) (x y : E) :
    M.entry q a x y = ∑ j, M.entry q a x (M.vec p j) * ⟪M.vec p j, y⟫ := by
  unfold entry
  simp_rw [sum_mul]
  rw [sum_comm (f := fun j i => a i * ⟪x, M.vec q i⟫ * ⟪M.vec q i, M.vec p j⟫ *
    ⟪M.vec p j, y⟫)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc (a i * _), ← mul_sum, (M.vec p).sum_inner_mul_inner]

private theorem tendsto_entry_vec {q : ℕ → ℝ} {p : ℝ} (hq : Tendsto q atTop (𝓝 p))
    {a : ℕ → Fin (finrank ℝ E) → ℝ} {v : Fin (finrank ℝ E) → ℝ}
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (v i)))
    (hv : ∀ i j, M.eig i p = M.eig j p → v i = v j) (x : E) (j : Fin (finrank ℝ E)) :
    Tendsto (fun n => M.entry (q n) (a n) x (M.vec p j)) atTop
      (𝓝 (v j * ⟪x, M.vec p j⟫)) := by
  let t (n : ℕ) (i : Fin (finrank ℝ E)) :=
    (a n i - v j) * ⟪M.vec (q n) i, M.vec p j⟫ * ⟪x, M.vec (q n) i⟫
  have ht (i : Fin (finrank ℝ E)) : Tendsto (fun n => t n i) atTop (𝓝 0) := by
    apply Tendsto.zero_mul_isBoundedUnder_le
    · by_cases h : M.eig i p = M.eig j p
      · rw [← hv i j h]
        apply (tendsto_sub_nhds_zero_iff.mpr (ha i)).zero_mul_isBoundedUnder_le
        refine ⟨1, eventually_map.mpr (Eventually.of_forall fun n =>
          (norm_inner_le_norm (𝕜 := ℝ) (M.vec (q n) i) (M.vec p j)).trans ?_)⟩
        simp
      · simpa using! ((ha i).sub (tendsto_const_nhds (x := v j))).mul (M.tendsto_overlap hq h)
    · refine ⟨‖x‖, eventually_map.mpr (Eventually.of_forall fun n =>
        (norm_inner_le_norm (𝕜 := ℝ) x (M.vec (q n) i)).trans ?_)⟩
      simp
  have hs : Tendsto (fun n => ∑ i, t n i) atTop (𝓝 0) := by
    simpa using! tendsto_finsetSum univ (fun i _ => ht i)
  apply tendsto_sub_nhds_zero_iff.mp
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  change ∑ i, t n i = M.entry (q n) (a n) x (M.vec p j) - v j * ⟪x, M.vec p j⟫
  rw [← (M.vec (q n)).sum_inner_mul_inner x (M.vec p j), mul_sum, entry, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold t; ring

/-- Pointwise scalar limits that agree within each limiting eigenspace
give convergence of matrix elements in any fixed coordinates. -/
theorem tendsto_entry {q : ℕ → ℝ} {p : ℝ} (hq : Tendsto q atTop (𝓝 p))
    {a : ℕ → Fin (finrank ℝ E) → ℝ} {v : Fin (finrank ℝ E) → ℝ}
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (v i)))
    (hv : ∀ i j, M.eig i p = M.eig j p → v i = v j) (x y : E) :
    Tendsto (fun n => M.entry (q n) (a n) x y) atTop (𝓝 (M.entry p v x y)) := by
  have h := tendsto_finsetSum univ fun j _ =>
    (M.tendsto_entry_vec hq ha hv x j).mul_const ⟪M.vec p j, y⟫
  exact h.congr' (Eventually.of_forall fun _ => (M.entry_expand _ _ _ _ _).symm)

theorem entry_bound (q : ℝ) (a : Fin (finrank ℝ E) → ℝ) (x y : E)
    {B : Fin (finrank ℝ E) → ℝ} (h : ∀ i, ‖a i‖ ≤ B i) :
    ‖M.entry q a x y‖ ≤ ∑ i, B i * ‖x‖ * ‖y‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul]
  have hx : ‖⟪x, M.vec q i⟫‖ ≤ ‖x‖ := by
    simpa [vec_norm] using norm_inner_le_norm (𝕜 := ℝ) x (M.vec q i)
  have hy : ‖⟪M.vec q i, y⟫‖ ≤ ‖y‖ := by
    simpa [vec_norm] using norm_inner_le_norm (𝕜 := ℝ) (M.vec q i) y
  exact mul_le_mul (mul_le_mul (h i) hx (norm_nonneg _) ((norm_nonneg _).trans (h i)))
    hy (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (h i)) (norm_nonneg _))

def gridLine (g : Grid b R) (k : ℤ) (t : ℝ) (x y : E) :=
  M.entry (wave g.m k) (fun i => line g.e ((M.band i).freq (wave g.m k)) t) x y

def contLine (k : ℤ) (t : ℝ) (x y : E) :=
  M.entry |(k : ℝ)| (fun i => profile ((M.band i).freq |(k : ℝ)|)
    (2 * (M.band i).freq |(k : ℝ)|) t) x y

theorem tendsto_line {g : ℕ → Grid b R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) (k : ℤ)
    {t : ℕ → ℝ} {s : ℝ} (ht : Tendsto t atTop (𝓝 s)) (x y : E) :
    Tendsto (fun i => M.gridLine (g i) k (t i) x y) atTop (𝓝 (M.contLine k s x y)) := by
  unfold gridLine contLine
  refine M.tendsto_entry (tendsto_wave hm k)
    (fun i => (M.band i).tendsto_line hm k ht) ?_ x y
  intro i j h
  simp only [band, h]

theorem gridLine_bound (g : Grid b R) {k : ℤ} (hk : k ∈ basic g.m) (t : ℝ) (x y : E) :
    ‖M.gridLine g k t x y‖ ≤ ∑ i,
      exp (-((M.band i).slope R * |t|)) / (2 * (M.band i).slope R * (1 + |(k : ℝ)|))
        * ‖x‖ * ‖y‖ :=
  M.entry_bound _ _ x y fun i => by
    rw [Real.norm_eq_abs]
    exact (M.band i).line_bound g hk t

def gridCorrection (g : Grid b R) (P : ℝ) (k : ℤ) (x y : E) :=
  M.entry (wave g.m k) (fun i => (M.band i).gridImage g P k) x y

def contCorrection (P : ℝ) (k : ℤ) (x y : E) :=
  M.entry |(k : ℝ)| (fun i => (M.band i).contImage P k) x y

/-- The full periodic minus line variance converges. For ring `i`, take
both vectors equal to the coordinate vector divided by the square root
of the ring weight, including any desired Fourier normalization. -/
theorem tendsto_correction_sum {g : ℕ → Grid b R}
    (hm : Tendsto (fun i => (g i).m) atTop atTop) {P : ℝ} (hP : 0 < P) (x y : E) :
    Tendsto (fun n => ∑ k ∈ basic (g n).m, M.gridCorrection (g n) P k x y)
      atTop (𝓝 (∑' k : ℤ, M.contCorrection P k x y)) := by
  have hb (i : Fin (finrank ℝ E)) := (summable_geom
    (mul_pos hP ((M.band i).slope_pos (g 0).R_pos))).mul_left (1 / (M.band i).a)
  refine tendsto_basic_sum hm (summable_sum (s := univ) fun i _ =>
    ((hb i).mul_right ‖x‖).mul_right ‖y‖) ?_ ?_
  · intro n k hk
    exact M.entry_bound _ _ _ _ (fun i => (M.band i).image_bound _ hP hk)
  · intro k
    unfold gridCorrection contCorrection
    refine M.tendsto_entry (tendsto_wave hm k)
      (fun i => (M.band i).tendsto_image hm k hP) ?_ x y
    intro i j h
    simp only [Band.contImage, band, h]

end Meridian

end Ordered.Longitude
