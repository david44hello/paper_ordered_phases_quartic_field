-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoChart

/-! Second differences along the three axes, uniform on an annulus, and the Laplacian of a radial factor times an angular function. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace Ordered.Charts.Physical

theorem second_diff {g g₁ g₂ : ℝ → ℝ} {h ε w : ℝ} (hh : 0 ≤ h)
    (h1 : ∀ t, |t| ≤ h → HasDerivAt g (g₁ t) t) (h2 : ∀ t, |t| ≤ h → HasDerivAt g₁ (g₂ t) t)
    (hb : ∀ t, |t| ≤ h → |g₂ t - w| ≤ ε) :
    |g h + g (-h) - 2 * g 0 - h^2 * w| ≤ 2*ε*h^2 := by
  have hm {t : ℝ} (ht : t ∈ Icc 0 h) : |t| ≤ h ∧ |-t| ≤ h := by
    rw [abs_neg, abs_of_nonneg ht.1]; exact ⟨ht.2,ht.2⟩
  have hneg {f f' : ℝ → ℝ} {t : ℝ} (hf : HasDerivAt f (f' (-t)) (-t)) :
      HasDerivAt (fun s => f (-s)) (-f' (-t)) t := by
    have := hf.comp t (hasDerivAt_neg t)
    simpa using! this
  have e1 (t : ℝ) (ht : t ∈ Icc 0 h) :
      HasDerivAt (fun s => g₁ s - g₁ (-s) - 2*s*w) (g₂ t + g₂ (-t) - 2*w) t := by
    have := ((h2 t (hm ht).1).sub (hneg (h2 (-t) (hm ht).2))).sub
      (((hasDerivAt_id' t).const_mul 2).mul_const w)
    exact this.congr_deriv (by ring)
  have e2 (t : ℝ) (ht : t ∈ Icc 0 h) :
      HasDerivAt (fun s => g s + g (-s) - 2 * g 0 - s^2*w) (g₁ t - g₁ (-t) - 2*t*w) t := by
    have := (((h1 t (hm ht).1).add (hneg (h1 (-t) (hm ht).2))).sub_const (2*g 0)).sub
      (((hasDerivAt_id' t).pow 2).mul_const w)
    exact this.congr_deriv (by simp; ring)
  have k1 (t : ℝ) (ht : t ∈ Icc 0 h) : ‖g₁ t - g₁ (-t) - 2*t*w‖ ≤ 2*ε*h := by
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hb t (hm ht).1)
    have := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s => g₁ s - g₁ (-s) - 2*s*w) (f' := fun s => g₂ s + g₂ (-s) - 2*w)
      (C := 2*ε) (a := 0) (b := h) (fun s hs => (e1 s hs).hasDerivWithinAt) (fun s hs => by
        have a1 := hb s (hm (Ico_subset_Icc_self hs)).1
        have a2 := hb (-s) (hm (Ico_subset_Icc_self hs)).2
        rw [Real.norm_eq_abs, show g₂ s + g₂ (-s) - 2*w = (g₂ s - w) + (g₂ (-s) - w) by ring]
        exact (abs_add_le _ _).trans (by linarith)) t ht
    simp only [neg_zero, sub_self, mul_zero, zero_mul, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => g s + g (-s) - 2 * g 0 - s^2*w) (f' := fun t => g₁ t - g₁ (-t) - 2*t*w)
    (C := 2*ε*h) (a := 0) (b := h) (fun s hs => (e2 s hs).hasDerivWithinAt)
    (fun s hs => k1 s (Ico_subset_Icc_self hs)) h ⟨hh,le_rfl⟩
  rw [Real.norm_eq_abs] at this
  calc _ = |(g h + g (-h) - 2 * g 0 - h^2*w) - (g 0 + g (-0) - 2 * g 0 - 0^2*w)| := by
        congr 1; simp; ring
    _ ≤ _ := this.trans (le_of_eq (by ring))

/-- The unit vectors of the lattice. -/
def axis (k : Fin 3) : E := EuclideanSpace.single k 1

theorem axis_norm (k : Fin 3) : ‖axis k‖ = 1 := by simp [axis]

theorem punctured : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton

section Lines
variable {φ : E → ℝ}

theorem line_first (hφ : ContDiffOn ℝ 2 φ {0}ᶜ) {z e : E} {t : ℝ} (hz : z + t • e ≠ 0) :
    HasDerivAt (fun s : ℝ => φ (z + s • e)) (fderiv ℝ φ (z + t • e) e) t := by
  have h1 : DifferentiableAt ℝ φ (z + t • e) :=
    (hφ.contDiffAt (punctured.mem_nhds hz)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => z + s • e) e t := by
    simpa using ((hasDerivAt_id' t).smul_const e).const_add z
  exact h1.hasFDerivAt.comp_hasDerivAt t h2

theorem line_second (hφ : ContDiffOn ℝ 2 φ {0}ᶜ) {z e : E} {t : ℝ} (hz : z + t • e ≠ 0) :
    HasDerivAt (fun s : ℝ => fderiv ℝ φ (z + s • e) e)
      (iteratedFDeriv ℝ 2 φ (z + t • e) ![e,e]) t := by
  have h0 : ContDiffOn ℝ 1 (fderiv ℝ φ) {0}ᶜ := hφ.fderiv_of_isOpen punctured (by norm_num)
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) (z + t • e) :=
    (h0.contDiffAt (punctured.mem_nhds hz)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => z + s • e) e t := by
    simpa using ((hasDerivAt_id' t).smul_const e).const_add z
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ φ (z + s • e))
      (fderiv ℝ (fderiv ℝ φ) (z + t • e) e) t := h1.hasFDerivAt.comp_hasDerivAt t h2
  have h4 : HasDerivAt (fun s : ℝ => fderiv ℝ φ (z + s • e) e)
      (fderiv ℝ (fderiv ℝ φ) (z + t • e) e e) t :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt t h3
  rw [iteratedFDeriv_two_apply]
  exact h4

theorem second_cont (hφ : ContDiffOn ℝ 2 φ {0}ᶜ) (e : E) :
    ContinuousOn (fun z => iteratedFDeriv ℝ 2 φ z ![e,e]) {0}ᶜ := by
  have h1 : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) {0}ᶜ :=
    (hφ.fderiv_of_isOpen (m := 1) punctured (by norm_num)).continuousOn_fderiv_of_isOpen
      punctured le_rfl
  simp only [iteratedFDeriv_two_apply]
  exact (h1.clm_apply continuousOn_const).clm_apply continuousOn_const

def collar (r s : ℝ) : Set E := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ s}

theorem collar_compact (r s : ℝ) : IsCompact (collar r s) := by
  have h : collar r s = Metric.closedBall 0 s ∩ {z | r ≤ ‖z‖} := by
    ext z; simp [collar, and_comm]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem collar_ne {r s : ℝ} (hr : 0 < r) : collar r s ⊆ {0}ᶜ := fun z hz h => by
  rw [mem_singleton_iff.mp h] at hz
  have := hz.1
  rw [norm_zero] at this
  linarith

theorem collar_step {r s t : ℝ} {z e : E} (hz : z ∈ collar r s) (he : ‖e‖ = 1) (ht : |t| ≤ r/2) :
    z + t • e ∈ collar (r/2) (s+r/2) := by
  have h1 : ‖t • e‖ = |t| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have h2 := norm_add_le z (t • e)
  have h3 := norm_sub_le (z + t • e) (t • e)
  rw [add_sub_cancel_right] at h3
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem second_uniform (hφ : ContDiffOn ℝ 2 φ {0}ᶜ) {e : E} (he : ‖e‖ = 1) {r s ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) : ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ z ∈ collar r s,
      |φ (z + h • e) + φ (z - h • e) - 2 * φ z - h^2 * iteratedFDeriv ℝ 2 φ z ![e,e]| ≤ ε*h^2 := by
  have hc := (collar_compact (r/2) (s+r/2)).uniformContinuousOn_of_continuous
    ((second_cont hφ e).mono (collar_ne (half_pos hr)))
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp hc (ε/2) (half_pos hε)
  refine ⟨min d (r/2), lt_min hd (half_pos hr), fun η hη z hz => ?_⟩
  have h1 := hη.2.trans_le (min_le_left _ _)
  have h2 := hη.2.trans_le (min_le_right _ _)
  have hm (t : ℝ) (ht : |t| ≤ η) : z + t • e ∈ collar (r/2) (s+r/2) :=
    collar_step hz he (ht.trans h2.le)
  have hn (t : ℝ) (ht : |t| ≤ η) : z + t • e ≠ 0 := collar_ne (half_pos hr) (hm t ht)
  have h0 : z ∈ collar (r/2) (s+r/2) := by
    simpa using hm 0 (by simpa using hη.1.le)
  have := second_diff (g := fun t => φ (z + t • e)) (h := η) (ε := ε/2)
    (w := iteratedFDeriv ℝ 2 φ z ![e,e]) hη.1.le
    (fun t ht => line_first hφ (hn t ht)) (fun t ht => line_second hφ (hn t ht)) fun t ht => by
      have := h _ (hm t ht) _ h0 (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
        exact ht.trans_lt h1)
      rw [Real.dist_eq] at this
      exact this.le
  simp only [neg_smul, zero_smul, add_zero, ← sub_eq_add_neg] at this
  exact this.trans (le_of_eq (by ring))

theorem laplace_axis (z : E) : Laplacian.laplacian φ z =
    ∑ k, iteratedFDeriv ℝ 2 φ z ![axis k,axis k] := by
  have h := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  rw [h]
  simp [axis, EuclideanSpace.basisFun_apply]

/-- The six neighbour sum, uniformly on an annulus. -/
theorem laplace_uniform (hφ : ContDiffOn ℝ 2 φ {0}ᶜ) {r s ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) : ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ z ∈ collar r s,
      |(∑ k, (φ (z + h • axis k) + φ (z - h • axis k) - 2 * φ z)) -
        h^2 * Laplacian.laplacian φ z| ≤ ε*h^2 := by
  choose d hd h using fun k => second_uniform hφ (axis_norm k) (r := r) (s := s) hr
    (show 0 < ε/3 by positivity)
  refine ⟨min (d 0) (min (d 1) (d 2)), lt_min (hd 0) (lt_min (hd 1) (hd 2)), fun η hη z hz => ?_⟩
  have hk (k : Fin 3) : η ∈ Ioo 0 (d k) := by
    refine ⟨hη.1, hη.2.trans_le ?_⟩
    fin_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  rw [laplace_axis, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => h k η (hk k) z hz).trans (le_of_eq ?_)
  simp
  ring

/-- Read the second derivative from an explicit first derivative. -/
theorem second_read (hφ : ContDiffOn ℝ 2 φ {0}ᶜ) {z e : E} (hz : z ≠ 0) {g : ℝ → ℝ} {w : ℝ}
    (h1 : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s : ℝ => φ (z + s • e)) (g t) t)
    (h2 : HasDerivAt g w 0) : iteratedFDeriv ℝ 2 φ z ![e,e] = w := by
  have hz' : z + (0:ℝ) • e ≠ 0 := by simpa using hz
  have h3 := line_second hφ hz'
  rw [zero_smul, add_zero] at h3
  refine h3.unique (h2.congr_of_eventuallyEq ?_)
  have h4 : ∀ᶠ t in 𝓝 (0:ℝ), z + t • e ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => z + t • e) 0 := by fun_prop
    exact hc.eventually_ne hz'
  filter_upwards [h1, h4] with t a b
  exact (line_first hφ b).unique a

end Lines

/-- `Angular.scale` is stated for natural factors. Continuity gives all positive factors. -/
theorem Angular.ray (Y : Angular) {r : ℝ} (hr : 0 < r) (z : E) : Y.H (r • z) = Y.H z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [smul_zero]
  have h1 : Tendsto (fun n : ℝ => (⌊r*n⌋₊ : ℝ)/n) atTop (𝓝 r) := tendsto_nat_floor_mul_div_atTop hr.le
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  have hc : ContinuousAt Y.H (r • z) :=
    Y.smooth.continuousOn.continuousAt (punctured.mem_nhds (smul_ne_zero hr.ne' hz))
  have h3 := hc.tendsto.comp (h2.smul_const z)
  refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr' ?_)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/r)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have hn0 : 0 < n := by omega
  have hn1 : (0:ℝ) < n := Nat.cast_pos.mpr hn0
  have hf : 0 < ⌊r*n⌋₊ := by
    rw [Nat.floor_pos]
    have : (N:ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    rw [div_lt_iff₀ hr] at hN
    nlinarith
  have e1 := Y.scale _ hf z
  have e2 := Y.scale n hn0 (((⌊r*n⌋₊ : ℝ)/n) • z)
  simp only [Function.comp_apply]
  rw [← e2, ← e1, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_div_cancel₀ _ hn1.ne']

/-- The Laplacian of a function of log |z|² times an angular function. -/
theorem laplace_ray {B B₁ B₂ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt B (B₁ t) t)
    (h2 : ∀ t, HasDerivAt B₁ (B₂ t) t) (Y : Angular)
    (hφ : ContDiffOn ℝ 2 (fun z : E => B (log (‖z‖^2)) * Y.H z) {0}ᶜ) {z : E} (hz : z ≠ 0) :
    Laplacian.laplacian (fun z : E => B (log (‖z‖^2)) * Y.H z) z =
      (4 * B₂ (log (‖z‖^2)) + 2 * B₁ (log (‖z‖^2)) - Y.κ * B (log (‖z‖^2))) * Y.H z / ‖z‖^2 := by
  have hY : ContDiffOn ℝ 2 Y.H {0}ᶜ := by exact_mod_cast contDiffOn_infty.mp Y.smooth 2
  have hq : 0 < ‖z‖^2 := by have := norm_pos_iff.mpr hz; positivity
  have hs (k : Fin 3) : iteratedFDeriv ℝ 2 (fun z : E => B (log (‖z‖^2)) * Y.H z) z
      ![axis k,axis k] = B₂ (log (‖z‖^2)) * (2 * z k/‖z‖^2)^2 * Y.H z +
        B₁ (log (‖z‖^2)) * (2/‖z‖^2 - (2 * z k)^2/(‖z‖^2)^2) * Y.H z +
        4 * B₁ (log (‖z‖^2)) / ‖z‖^2 * (z k * fderiv ℝ Y.H z (axis k)) +
        B (log (‖z‖^2)) * iteratedFDeriv ℝ 2 Y.H z ![axis k,axis k] := by
    let N (t : ℝ) := ‖z + t • axis k‖^2
    have hN (t : ℝ) : N t = ‖z‖^2 + 2 * z k * t + t^2 := by
      simp only [N]
      rw [norm_add_sq_real, norm_smul, axis_norm, real_inner_smul_right]
      have : inner ℝ z (axis k) = z k := by simp [axis, EuclideanSpace.inner_single_right]
      rw [this, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have hN1 (t : ℝ) : HasDerivAt N (2 * z k + 2*t) t := by
      rw [show N = fun t => ‖z‖^2 + 2 * z k * t + t^2 from funext hN]
      have := (((hasDerivAt_id' t).const_mul (2 * z k)).const_add (‖z‖^2)).add
        ((hasDerivAt_id' t).pow 2)
      exact this.congr_deriv (by simp)
    have hne : ∀ᶠ t in 𝓝 (0:ℝ), z + t • axis k ≠ 0 := by
      have hc : ContinuousAt (fun t : ℝ => z + t • axis k) 0 := by fun_prop
      exact hc.eventually_ne (by simpa using hz)
    have hl (t : ℝ) (ht : z + t • axis k ≠ 0) :
        HasDerivAt (fun s => log (N s)) ((2 * z k + 2*t)/N t) t :=
      (hN1 t).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))
    have h0 : z + (0:ℝ) • axis k ≠ 0 := by simpa using hz
    have hN0 : N 0 = ‖z‖^2 := by simp [N]
    apply second_read hφ hz (g := fun t => B₁ (log (N t)) * ((2 * z k + 2*t)/N t) *
      Y.H (z + t • axis k) + B (log (N t)) * fderiv ℝ Y.H (z + t • axis k) (axis k))
    · filter_upwards [hne] with t ht
      exact ((h1 _).comp t (hl t ht)).mul (line_first hY ht)
    · have a1 := (h2 (log (N 0))).comp 0 (hl 0 h0)
      have a2 := (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (2 * z k)).div (hN1 0)
        (by rw [hN0]; exact hq.ne')
      have a3 := ((a1.mul a2).mul (line_first hY h0)).add
        (((h1 (log (N 0))).comp 0 (hl 0 h0)).mul (line_second hY h0))
      refine a3.congr_deriv ?_
      simp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply, hN0, zero_smul, add_zero, mul_zero, mul_one]
      field_simp
      ring
  have h3 : (∑ k, z k * fderiv ℝ Y.H z (axis k)) = 0 := by
    have b1 : z = ∑ k, z k • axis k := by
      ext i
      simp [axis, Finset.sum_apply, Pi.single_apply]
    have b2 : fderiv ℝ Y.H z z = 0 := by
      have hd : DifferentiableAt ℝ Y.H z :=
        (hY.contDiffAt (punctured.mem_nhds hz)).differentiableAt (by norm_num)
      have c1 : HasDerivAt (fun r : ℝ => r • z) z 1 := by
        simpa using (hasDerivAt_id' (1:ℝ)).smul_const z
      have c2 : HasFDerivAt Y.H (fderiv ℝ Y.H z) ((1:ℝ) • z) := by
        rw [one_smul]; exact hd.hasFDerivAt
      have c3 := c2.comp_hasDerivAt (1:ℝ) c1
      refine c3.unique ((hasDerivAt_const (1:ℝ) (Y.H z)).congr_of_eventuallyEq ?_)
      filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with r hr
      exact Y.ray hr z
    conv_rhs => rw [← b2]
    conv_rhs => rw [show fderiv ℝ Y.H z z = fderiv ℝ Y.H z (∑ k, z k • axis k) from
      congrArg _ b1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  have h4 : (∑ k, z k^2) = ‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have h5 := Y.eigen z hz
  rw [laplace_axis] at h5 ⊢
  simp only [hs, Finset.sum_add_distrib, ← Finset.mul_sum, h3, h5]
  rw [Fin.sum_univ_three] at h4 ⊢
  rw [Fin.sum_univ_three]
  field_simp
  linear_combination (4 * B₂ (log (‖z‖^2)) - 4 * B₁ (log (‖z‖^2))) * Y.H z * h4

end Ordered.Charts.Physical
end
