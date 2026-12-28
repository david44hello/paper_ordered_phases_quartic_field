-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRows
public import Ordered.Proofs.ProfileBuiltFlatRowsYukawa

/-! The diagonal and the cube of the two lattice references, with their explicit limits. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat
open FiniteParts (E3)

namespace SiteBound
variable {C R e m d : ℝ}

theorem cube (h : SiteBound C R e m d) {r : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    |m^3-e^3| ≤ 3*C^3*major r := by
  have hC := h.nonneg
  have hR0 := hr.trans_le hR
  have he := h.e0
  have hm := h.m0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (major_anti hr hR) (by positivity))
  rcases le_or_gt R 1 with h1 | h1
  · have a := square_near he hR0 h.e1
    have b := square_near hm hR0 h.m1
    have c : m^2+m*e+e^2 ≤ 3*(C^2*(R^2)⁻¹) := by nlinarith [sq_nonneg (m-e)]
    rw [show m^3-e^3 = -((e-m)*(m^2+m*e+e^2)) by ring,abs_neg,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ m^2+m*e+e^2)]
    calc
      _ ≤ C*(3*(C^2*(R^2)⁻¹)) := mul_le_mul h.gap c (by positivity) hC
      _ = 3*C^3*(R^2)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (major_small hR0 h1).2.2.1 (by positivity)
  · obtain ⟨a1,a2⟩ := far he hC h1 h.e2
    obtain ⟨b1,b2⟩ := far hm hC h1 h.m2
    rw [major_large h1]
    have hP : 0 ≤ (R^4)⁻¹ := by positivity
    have c1 : e^3 ≤ C^3*(R^4)⁻¹ := by
      calc
        _ = e^2*e := by ring
        _ ≤ (C^2*(R^4)⁻¹)*C := by gcongr
        _ = _ := by ring
    have c2 : m^3 ≤ C^3*(R^4)⁻¹ := by
      calc
        _ = m^2*m := by ring
        _ ≤ (C^2*(R^4)⁻¹)*C := by gcongr
        _ = _ := by ring
    have c3 : 0 ≤ e^3 := by positivity
    have c4 : 0 ≤ m^3 := by positivity
    rw [mul_assoc]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end SiteBound

def cubeTerm (q ε : ℝ) (z : Z) : ℝ := kernel q ε z^3 - kernel 1 ε z^3

theorem cube_bound {C q ε : ℝ} (he : 0 < ε)
    (h : ∀ z : Z, SiteBound C (ε + ‖pos ε z‖) (kernel 1 ε z) (kernel q ε z) (delta q ε 0)) :
    ∀ᵐ x : X, ‖cubeTerm q ε (cell ε x)‖ ≤ 3*C^3*major ‖x‖ := by
  filter_upwards [ae_nonzero] with x hx
  exact (h (cell ε x)).cube (norm_pos_iff.mpr hx) (radius_le (cell_near he x))

theorem cube_measurable (q ε : ℝ) : Measurable fun x : X => cubeTerm q ε (cell ε x) :=
  (Measurable.of_discrete (f := cubeTerm q ε)).comp (cell_measurable ε)

theorem cube_joint {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ε q : ι → ℝ} {q₀ : ℝ}
    (he : ∀ᶠ i in l, 0 < ε i) (h0 : Tendsto ε l (𝓝 0)) (hq₀ : 0 < q₀) (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun i => (ε i)^3 * ∑' z, cubeTerm (q i) (ε i) z) l
      (𝓝 (∫ x : X, (field q₀ x^3 - field 1 x^3))) := by
  obtain ⟨C,hC⟩ := site_eventually he hq₀ hq
  have hM : Integrable (fun x : X => 3*C^3*major ‖x‖) := major_integrable.const_mul _
  have h : Tendsto (fun i => ∫ x : X, cubeTerm (q i) (ε i) (cell (ε i) x)) l
      (𝓝 (∫ x : X, (field q₀ x^3 - field 1 x^3))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun i => (cube_measurable _ _).aestronglyMeasurable)
      (hC.mono fun i hi => cube_bound hi.1 hi.2) hM ?_
    filter_upwards [ae_nonzero] with x hx
    have hz := near_limit h0 (he.mono fun i hi => cell_near hi x)
    exact ((kernel_limit he h0 hq₀ hq hz hx).pow 3).sub
      ((kernel_limit he h0 one_pos tendsto_const_nhds hz hx).pow 3)
  refine h.congr' (hC.mono fun i hi => ?_)
  exact (cell_sum (cell_measurable _) (cell_volume hi.1)
    (hM.mono' (cube_measurable _ _).aestronglyMeasurable (cube_bound hi.1 hi.2))).symm

/-! Euclidean coordinates. -/

theorem len_norm (z : E3) : len (WithLp.ofLp z) = ‖z‖ := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp [len]

theorem to_euclid (f : X → ℝ) : ∫ x : X, f x = ∫ z : E3, f (WithLp.ofLp z) :=
  ((PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding f).symm

theorem field_norm {w : ℝ} (hw : 0 < w) {z : E3} (hz : z ≠ 0) :
    field (w^2) (WithLp.ofLp z) = exp (-(w*‖z‖))/(4*π*‖z‖) := by
  rw [field_eq hw (fun h => hz (by ext d; exact congrFun h d)),len_norm,yukawa]

theorem cube_value {p : ℝ} (hp : 0 < p) :
    ∫ x : X, (field ((1/p)^2) x^3 - field 1 x^3) = log p/(16*π^2) := by
  have h := FiniteParts.integral_euclidean_yukawa_cube_diff (one_div_pos.mpr hp) (0:E3)
  rw [to_euclid,show log p/(16*π^2) = -log (1/p)/(16*π^2) by rw [one_div,log_inv,neg_neg],← h]
  refine integral_congr_ae ?_
  filter_upwards [(compl_mem_ae_iff.mpr (measure_singleton (0:E3)) : ∀ᵐ z : E3, z ≠ 0)] with z hz
  have h1 := field_norm one_pos hz
  rw [one_pow] at h1
  rw [field_norm (one_div_pos.mpr hp) hz,h1,sub_zero,div_pow,div_pow,← exp_natCast_mul,← exp_natCast_mul,← sub_div]
  congr 3 <;> (push_cast; ring)

theorem mass_eq (p : ℝ) : p^(-2:ℤ) = (1/p)^2 := by
  rw [zpow_neg,one_div,inv_pow]
  norm_cast

theorem cube_rows {q ε : ℝ} (hq : 0 < q) (he : 0 < ε) :
    (rowsOf ε (kernel q ε)).j - (rowsOf ε (kernel 1 ε)).j = ε^3 * ∑' z, cubeTerm q ε z := by
  unfold cubeTerm
  rw [(power_summable hq he 2).tsum_sub (power_summable one_pos he 2)]
  simp only [rowsOf]
  ring

end Ordered.Profile.Built.Flat

namespace Ordered.Profile.Built

/-- The diagonal and the cube of the two lattice references. -/
theorem lattice_first {p : ℝ} (hp : 0 < p) {ε : ℕ → ℝ} (hε : ∀ i, 0 < ε i)
    (ht : Tendsto ε atTop (𝓝 0)) {e m : ℕ → QuarticField.Site → ℝ} (he : ∀ i, IsGreen (ε i) (e i))
    (hm : ∀ i, IsMassive (p^(-2:ℤ)) (ε i) (m i)) :
    Tendsto (fun i => (rowsOf (ε i) (e i)).γ - (rowsOf (ε i) (m i)).γ) atTop
      (𝓝 ((1/p-1)/(4*Real.pi))) ∧
    Tendsto (fun i => (rowsOf (ε i) (m i)).j - (rowsOf (ε i) (e i)).j) atTop
      (𝓝 (Real.log p/(16*Real.pi^2))) := by
  have hq : 0 < p^(-2:ℤ) := zpow_pos hp _
  have e1 (i : ℕ) : e i = Flat.kernel 1 (ε i) := Flat.massive_unique one_pos (hε i) (he i)
  have e2 (i : ℕ) : m i = Flat.kernel (p^(-2:ℤ)) (ε i) := Flat.massive_unique hq (hε i) (hm i)
  have he' : ∀ᶠ i in atTop, 0 < ε i := Eventually.of_forall hε
  rw [← Flat.corner_eq (one_div_pos.mpr hp),← Flat.cube_value hp,← Flat.mass_eq]
  constructor
  · refine (Flat.corner_limit he' ht hq tendsto_const_nhds).congr fun i => ?_
    rw [e1,e2]
    rfl
  · refine (Flat.cube_joint he' ht hq tendsto_const_nhds).congr fun i => ?_
    rw [← Flat.cube_rows hq (hε i),← e1,← e2]

/-- The fourth and triangle rows of the two lattice references. -/
theorem lattice_rows : ∃ h tri : ℝ → ℝ, FlatRows h tri ∧
    ContinuousOn h (Ioi 0) ∧ ContinuousOn tri (Ioi 0) := by
  obtain ⟨h,tri,hh,ht,hr⟩ := exists_flatRows
  exact ⟨h,tri,hr,hh,ht⟩

end Ordered.Profile.Built
end
