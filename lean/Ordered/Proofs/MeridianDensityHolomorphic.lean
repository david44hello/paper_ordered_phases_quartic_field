-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensitySummation
public import Ordered.Proofs.MeridianDensityFree

/-! Section 22. Operator-valued analytic continuation of the free twists. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sector_closed (ι : Type) (n : ℤ) : IsClosed (sector ι n : Set (Fock ι)) := by
  rw [sector_eq]
  change IsClosed {v : Fock ι | ∀ t : ℝ, (rotation ι t).second v =
    Complex.exp (n * t * Complex.I) • v}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_eq (rotation ι t).second.continuous
    (by fun_prop)

instance sector_complete (ι : Type) (n : ℤ) : CompleteSpace (sector ι n) :=
  (sector_closed ι n).completeSpace_coe

omit [Fintype ι] in
theorem sector_orthogonal {n m : ℤ} (hne : m ≠ n) {v : Fock ι} (hv : v ∈ sector ι m) :
    v ∈ (sector ι n)ᗮ := by
  intro u hu
  rw [lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro d
  change ⟪(u d).val,(v d).val⟫_ℂ = 0
  rw [lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro w
  by_cases h : charge w = m
  · rw [hu d w (h ▸ hne),inner_zero_left]
  rw [hv d w h,inner_zero_right]

omit [Fintype ι] in
theorem project_other {n m : ℤ} (hne : m ≠ n) {v : Fock ι} (hv : v ∈ sector ι m) :
    (sector ι n).starProjection v = 0 := by
  exact (Submodule.eq_starProjection_of_mem_orthogonal ((sector ι n).zero_mem)
    (by simpa using sector_orthogonal hne hv))

theorem charge_basis (e : OrthonormalBasis ι ℂ E) {m : ℕ} (w : Word ι m) :
    (lp.single 2 m (⟨orbitSum e (basisMode e ∘ w),
      orbit_symmetric e _⟩ : Chaos ι m) : Fock ι) ∈ sector ι (charge w) := by
  classical
  intro d v hv
  by_cases h : d = m
  · subst d
    rw [lp.single_apply_self]
    change orbitSum e (basisMode e ∘ w) v = 0
    rw [orbit_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    change pure e (basisMode e ∘ (w ∘ σ)) v = 0
    rw [pure_single]
    apply lp.single_apply_ne
    rintro rfl
    exact hv (Equiv.sum_comp σ (fun j => (w j).1))
  rw [lp.single_apply_ne _ _ _ h]
  rfl

theorem sector_total (e : OrthonormalBasis ι ℂ E) :
    Dense (Submodule.span ℂ {v : Fock ι | ∃ n, v ∈ sector ι n} : Set (Fock ι)) := by
  let V := Submodule.span ℂ {v : Fock ι | ∃ n, v ∈ sector ι n}
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  apply lp.ext
  funext m
  apply Subtype.ext
  apply lp.ext
  funext w
  have h := Submodule.inner_right_of_mem_orthogonal (V.le_topologicalClosure
    (Submodule.subset_span ⟨_,charge_basis e w⟩)) hv
  rw [lp.inner_single_left] at h
  change ⟪orbitSum e (basisMode e ∘ w),(v m).val⟫_ℂ = 0 at h
  rw [orbit_inner] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

namespace Rings
variable [FiniteDimensional ℂ E] (P : Rings E) {d : ℝ}

/-- Project the untwisted propagation to input charge n. -/
def component (hd : 0 ≤ d) (n : ℤ) :=
  (P.free hd).second.comp (sector (Index E) n).starProjection

theorem component_norm (hd : 0 ≤ d) (n : ℤ) :
    ‖P.component hd n‖ ≤ Real.exp (-(d / P.radius) * |(n:ℝ)|) := by
  let s : ℝ := if 0 ≤ (n:ℝ) then 1 else -1
  have hs : |s| ≤ 1 := by unfold s; split <;> norm_num
  have he : s * (n:ℝ) = |(n:ℝ)| := by
    unfold s
    split
    · rw [one_mul,abs_of_nonneg ‹_›]
    · rw [neg_one_mul,abs_of_neg (not_le.mp ‹_›)]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro v
  let u := (sector (Index E) n).starProjection v
  have hu : u ∈ sector (Index E) n := Submodule.starProjection_apply_mem _ _
  have h := (P.twisted hd hs).contract u
  rw [(P.acts hd hs n).2 _ hu, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), he] at h
  change ‖(P.free hd).second u‖ ≤ _
  rw [show -(d / P.radius) * |(n:ℝ)| = -(|(n:ℝ)| * d / P.radius) by ring,
    Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  exact h.trans ((sector (Index E) n).norm_starProjection_apply_le v)

end Rings

/-- The dimensionless twist strip. -/
def band (r : ℝ) := {z : ℂ | |z.re| < r}

theorem band_open (r : ℝ) : IsOpen (band r) := isOpen_lt Complex.continuous_re.abs continuous_const

theorem band_connected (r : ℝ) : IsPreconnected (band r) := by
  rw [show band r = {z : ℂ | -r < z.re} ∩ {z : ℂ | z.re < r} by
    ext z; exact abs_lt (a := z.re) (b := r)]
  exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected

namespace Rings

variable [FiniteDimensional ℂ E] (P : Rings E) {d : ℝ}

private theorem scale_norm {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : ℂ) (A : H →L[ℂ] H) : ‖s • A‖ ≤ ‖s‖ * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖s • A x‖ ≤ _
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)

private theorem scale_diff {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : ℂ) (A : H →L[ℂ] H) :
    Differentiable ℂ (fun z : ℂ => Complex.exp (z*s) • A) := by
  have h : Differentiable ℂ (fun z : ℂ => Complex.exp (z*s)) := by fun_prop
  exact (ContinuousLinearMap.toSpanSingleton ℂ A).differentiable.comp h

def atom (hd : 0 ≤ d) (n : ℤ) (z : ℂ) :=
  Complex.exp (z * (n * d / P.radius)) • P.component hd n

def holomorphicGap (hd : 0 ≤ d) (z : ℂ) := ∑' n, P.atom hd n z

theorem atom_bound (hd : 0 ≤ d) {r : ℝ} (n : ℤ) {z : ℂ} (hz : z ∈ band r) :
    ‖P.atom hd n z‖ ≤ Real.exp (-((1-r)*(d/P.radius)) * |(n:ℝ)|) := by
  unfold atom
  refine (scale_norm _ (P.component hd n)).trans ?_
  rw [Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (P.component_norm hd n) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have h : z.re * (n:ℝ) ≤ r * |(n:ℝ)| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (le_of_lt hz) (abs_nonneg _)))
  rw [show z * (n * d / P.radius) = z * (↑((n:ℝ) * d / P.radius) : ℂ) by push_cast; rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have h' := mul_le_mul_of_nonneg_right h (div_nonneg hd P.positive.le)
  rw [mul_div_assoc, ← mul_assoc z.re]
  exact (add_le_add_left h' _).trans_eq (by ring)

theorem atom_summable (hd : 0 < d) {z : ℂ} (hz : z ∈ band 1) :
    Summable fun n => P.atom hd.le n z := by
  obtain ⟨r,hr,hr'⟩ := exists_between (show |z.re| < 1 from hz)
  exact Summable.of_norm_bounded
    (geometric _ (mul_pos (sub_pos.mpr hr') (div_pos hd P.positive)))
    (fun n => P.atom_bound hd.le n hr)

theorem gap_analytic (hd : 0 < d) :
    AnalyticOnNhd ℂ (P.holomorphicGap hd.le) (band 1) := by
  intro z hz
  obtain ⟨r,hr,hr'⟩ := exists_between (show |z.re| < 1 from hz)
  have ha : DifferentiableOn ℂ (P.holomorphicGap hd.le) (band r) :=
    Complex.differentiableOn_tsum_of_summable_norm (F := P.atom hd.le)
      (geometric _ (mul_pos (sub_pos.mpr hr') (div_pos hd P.positive)))
      (fun i => (scale_diff ((i:ℂ) * d / P.radius) (P.component hd.le i)).differentiableOn)
      (band_open r) (fun n _ => P.atom_bound hd.le n)
  exact ha.analyticOnNhd (band_open r) z hr

theorem gap_on_sector (hd : 0 < d) {z : ℂ} (hz : z ∈ band 1)
    {m : ℤ} {v : Fock (Index E)} (hv : v ∈ sector (Index E) m) :
    P.holomorphicGap hd.le z v =
      Complex.exp (z * (m * d / P.radius)) • (P.free hd.le).second v := by
  let ev := ContinuousLinearMap.apply ℂ (Fock (Index E)) v
  change ev (∑' n, P.atom hd.le n z) = _
  rw [ev.map_tsum (P.atom_summable hd hz), tsum_eq_single m]
  · change Complex.exp _ • (P.free hd.le).second ((sector (Index E) m).starProjection v) = _
    rw [Submodule.starProjection_eq_self_iff.mpr hv]
  · intro n hn
    change Complex.exp _ • (P.free hd.le).second ((sector (Index E) n).starProjection v) = _
    rw [project_other (Ne.symm hn) hv,map_zero,smul_zero]

theorem gap_real (hd : 0 < d) {κ : ℝ} (hk : |κ| < 1) :
    P.holomorphicGap hd.le κ = (P.twisted hd.le hk.le).second := by
  apply ContinuousLinearMap.ext_on (sector_total (P.basis 0))
  rintro v ⟨n,hv⟩
  rw [P.gap_on_sector hd (z := κ) (by simpa [band] using hk) hv, (P.acts hd.le hk.le n).2 v hv,
    Complex.ofReal_exp]
  push_cast
  congr 2
  ring

omit [FiniteDimensional ℂ E] in
theorem rotation_sector (θ : ℝ) {n : ℤ} {v : Fock (Index E)}
    (hv : v ∈ sector (Index E) n) :
    (rotation (Index E) θ).second v = Complex.exp (n*θ*Complex.I) • v :=
  (show v ∈ Pressure.sector (fun t => (rotation (Index E) t).second) n by
    rwa [← sector_eq]) θ

theorem gap_imaginary (hd : 0 < d) (s : ℝ) :
    P.holomorphicGap hd.le ((s:ℂ)*Complex.I) =
      (P.free hd.le).second.comp (rotation (Index E) (s*d/P.radius)).second := by
  apply ContinuousLinearMap.ext_on (sector_total (P.basis 0))
  rintro v ⟨n,hv⟩
  rw [P.gap_on_sector hd (z := (s:ℂ)*Complex.I) (by simp [band]) hv,
    ContinuousLinearMap.comp_apply,rotation_sector _ hv,map_smul]
  push_cast
  congr 2
  ring

end Rings

end Ordered.MeridianDensity
end
