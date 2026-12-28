-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxContinuation
public import Ordered.Proofs.MeridianApproxSmears

/-! Section 22. Holomorphic continuation of smoothed longitude covariances. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open scoped Real
section Average
variable {D : Type} [MeasurableSpace D] {ν : Measure D}
  {c : ℤ → ℂ} {a C v : ℝ} {θ : D → ℝ} {f : D → ℂ}

/-- Convolve in the real longitude before continuing the imaginary displacement. -/
def averaged (ν : Measure D) (f : D → ℂ) (θ : D → ℝ) (c : ℤ → ℂ) (k : ℤ) :=
  (∫ x, f x * wave k (θ x) ∂ν) * c k

theorem averaged_decay (h : Decay c a C) (hf : Integrable f ν) :
    Decay (averaged ν f θ c) a (C * ∫ x, ‖f x‖ ∂ν) := by
  refine ⟨h.radius,mul_nonneg h.constant (integral_nonneg fun _ => norm_nonneg _),fun k => ?_⟩
  have hn : ‖∫ x, f x * wave k (θ x) ∂ν‖ ≤ ∫ x, ‖f x‖ ∂ν :=
    norm_integral_le_of_norm_le hf.norm (ae_of_all _ fun x => by
      rw [norm_mul,wave_norm,mul_one])
  rw [averaged,norm_mul,mul_comm,← mul_assoc]
  exact mul_le_mul (h.le _) hn (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le h.constant)

theorem sum_bound (h : Decay c a C) {z : ℂ} (hz : |z.im| < a) :
    Summable (fun k => ‖wave k z * c k‖) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((geometric _ (sub_pos.mpr hr')).mul_right C)
  intro k
  rw [norm_mul]
  refine (mul_le_mul (wave_growth k (show z ∈ strip r from hr)) (h.le k)
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem average_eq (h : Decay c a C) (hf : Integrable f ν) (hm : Measurable θ)
    {z : ℂ} (hz : |z.im| < a) :
    (∫ x, f x * series c (θ x + z) ∂ν) = series (averaged ν f θ c) z := by
  let F (k : ℤ) (x : D) := (f x * wave k (θ x)) * (wave k z * c k)
  have hi (k) : Integrable (F k) ν := by
    have hθ : Measurable (fun x => wave k (θ x)) := by
      unfold wave
      fun_prop
    exact (hf.mul_bdd hθ.aestronglyMeasurable
      (ae_of_all _ fun _ => (wave_norm _ _).le)).mul_const _
  have hs : Summable (fun k => ∫ x, ‖F k x‖ ∂ν) := by
    simp only [F,norm_mul,wave_norm,mul_one,integral_mul_const]
    simpa only [norm_mul] using (sum_bound h hz).mul_left (∫ x, ‖f x‖ ∂ν)
  refine Eq.trans (integral_congr_ae ?_) ((integral_tsum_of_summable_integral_norm hi hs).symm.trans ?_)
  · refine ae_of_all _ fun x => ?_
    change f x * series c (θ x + z) = ∑' k, F k x
    rw [series,← tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [F,wave,add_mul,Complex.exp_add]
    ring
  · apply tsum_congr
    intro k
    simp only [F,averaged,integral_mul_const]
    ring

def shiftedAverage (ν : Measure D) (f : D → ℂ) (θ : D → ℝ) (c : ℤ → ℂ) (v : ℝ) (z : ℂ) :=
  series (averaged ν f θ c) (z * v * Complex.I)

theorem within {z : ℂ} (hz : z ∈ band 1) (ha : 0 < a) (hv : |v| ≤ a) :
    |(z * v * Complex.I).im| < a := by
  simp only [Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_im,
    Complex.ofReal_re,Complex.mul_re,mul_one,mul_zero,add_zero,sub_zero,abs_mul]
  exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_lt (mul_lt_of_lt_one_left ha hz)

theorem average_analytic (h : Decay c a C) (hf : Integrable f ν) (hv : |v| ≤ a) :
    AnalyticOnNhd ℂ (shiftedAverage ν f θ c v) (band 1) := by
  intro z hz
  obtain ⟨r,hr,hr'⟩ := exists_between (within hz h.radius hv)
  have hd : Differentiable ℂ (fun z : ℂ => z * v * Complex.I) := by fun_prop
  exact ((averaged_decay (θ := θ) h hf).analytic hr' _ hr).comp (f := fun z : ℂ => z * v * Complex.I) (hd.analyticAt z)

theorem average_rotated (h : Decay c a C) (hf : Integrable f ν) (hm : Measurable θ)
    (v s : ℝ) : shiftedAverage ν f θ c v (s * Complex.I) =
      ∫ x, f x * series c (↑(θ x - s * v : ℝ)) ∂ν := by
  unfold shiftedAverage
  rw [show (s:ℂ)*Complex.I*v*Complex.I = -(s*v:ℂ) by
    rw [show (s:ℂ)*Complex.I*v*Complex.I = s*v*Complex.I^2 by ring,Complex.I_sq];ring]
  rw [← average_eq h hf hm (by simpa using h.radius : |(-(s*v:ℂ)).im| < a)]
  simp [sub_eq_add_neg]

end Average
section Motion
variable {I D E : Type}
  [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {P : Rings E}

namespace Smears

/-- Cumulative velocities in the rescaled complex parameter. At u
they yield the specified physical shifts. -/
structure Motion (s : Smears P I D) (u : ℝ) where
  speed : I → ℝ
  bound : ∀ i j, |speed i - speed j| ≤ |s.time i - s.time j| / P.radius
  shift : ∀ i, s.shift i = u * speed i

variable (s : Smears P I D) (ν : Measure D) [IsFiniteMeasure ν]

def amp (i j : I) (p : D × D) := conj (s.f i p.1) * s.f j p.2
def longitude (p : D × D) := s.angle p.1 + s.angle p.2

omit [FiniteDimensional ℂ E] in
theorem amp_int (i j : I) : Integrable (s.amp i j) (ν.prod ν) :=
  Continuous.integrable_of_hasCompactSupport (by unfold amp; fun_prop) (.of_compactSpace _)

omit [CompactSpace D] [FiniteDimensional ℂ E] in
theorem longitude_meas : Measurable s.longitude :=
  (s.angle.continuous.measurable.comp measurable_fst).add
    (s.angle.continuous.measurable.comp measurable_snd)

variable {s} {u : ℝ} (m : s.Motion u)

namespace Motion

def kernel (m : s.Motion u) (ν : Measure D) (i j : I) (z : ℂ) :=
  if s.time i = s.time j then s.covariance ν i j else
    shiftedAverage (ν.prod ν) (s.amp i j) s.longitude
      (P.coeff (s.ring i) (s.ring j) (s.time i - s.time j)) (m.speed i - m.speed j) z

theorem kernel_analytic (i j : I) : AnalyticOnNhd ℂ (m.kernel ν i j) (band 1) := by
  unfold kernel
  split_ifs with ht
  · exact analyticOnNhd_const
  exact average_analytic (P.coeff_decay _ _ (sub_ne_zero.mpr ht))
    (s.amp_int ν i j) (m.bound i j)

theorem kernel_real (hu : |u| < 1) (i j : I) :
    m.kernel ν i j u = s.covariance ν i j := by
  unfold kernel
  split_ifs with ht
  · rfl
  let v := m.speed i - m.speed j
  let z := (u:ℂ) * v * Complex.I
  have hd := P.coeff_decay (s.ring i) (s.ring j) (sub_ne_zero.mpr ht)
  have hz : |z.im| < |s.time i - s.time j| / P.radius :=
    within (z := (u:ℂ)) (by simpa [band] using hu) hd.radius (m.bound i j)
  unfold shiftedAverage
  rw [← average_eq hd (s.amp_int ν i j) s.longitude_meas hz,covariance,Matrix.of_apply]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have he : location (s.angle p.1) (s.shift i) + conj (location (s.angle p.2) (s.shift j)) =
      (s.longitude p : ℂ) + z := by
    rw [m.shift i,m.shift j]
    simp only [location,longitude,z,v,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  have hr : (s.longitude p : ℂ) + z ∈ MeridianDensity.slab := by
    have h₁ := s.inside p.1
    have h₂ := s.inside p.2
    simp only [MeridianDensity.slab,mem_ofPred_eq,z,longitude,Complex.add_re,Complex.ofReal_re,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,
      add_zero,sub_zero]
    exact ⟨add_pos h₁.1 h₂.1,by linarith [h₁.2,h₂.2]⟩
  have hgap : |((s.longitude p : ℂ)+z).im| < |s.time i - s.time j| / P.radius := by
    simpa using hz
  simp only [amp,integrand,point,he,P.spectrum.shifted _ _ _ hr hgap]
  ring

/-- On the imaginary axis this is a real displacement of the original
longitude variable. Coincident times do not move relative to one another. -/
def ordinary (m : s.Motion u) (ν : Measure D) (i j : I) (t : ℝ) :=
  if s.time i = s.time j then s.covariance ν i j else
    ∫ p, s.amp i j p * series (P.coeff (s.ring i) (s.ring j) (s.time i - s.time j))
      (↑(s.longitude p - t * (m.speed i - m.speed j) : ℝ)) ∂ν.prod ν

theorem kernel_imag (i j : I) (t : ℝ) :
    m.kernel ν i j (t * Complex.I) = m.ordinary ν i j t := by
  unfold kernel ordinary
  split_ifs with ht
  · rfl
  exact average_rotated (P.coeff_decay _ _ (sub_ne_zero.mpr ht))
    (s.amp_int ν i j) s.longitude_meas _ _

end Motion
end Smears
end Motion

end Ordered.MeridianApprox
end
