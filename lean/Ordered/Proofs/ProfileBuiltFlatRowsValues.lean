-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlatRowsCut
public import Ordered.Proofs.ProfileBuiltScalarCut

/-! The two constants of the infinite lattice are the regular values of the flat kernels of mass one and of mass 1/p, with the exclusion |z| > pη. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Ordered.Profile.Built.Flat
open FiniteParts (E3)
open Curvature (yukawaG)
open Singular (eucTriCutoff euclideanTriangleIntegrand)

/-! The triangle. -/

abbrev vol2 : Measure (X × X) := (volume : Measure X).prod volume

def tri (q : ℝ) (p : X × X) : ℝ := field q p.1^2*field q (p.2-p.1)^2*field q p.2^2

def apart (η : ℝ) : Set (X × X) := {p | η < len p.1 ∧ η < len p.2 ∧ η < len (p.2-p.1)}

theorem apart_meas (η : ℝ) : MeasurableSet (apart η) := by
  have h := len_continuous.measurable
  exact (measurableSet_lt measurable_const (h.comp measurable_fst)).inter
    ((measurableSet_lt measurable_const (h.comp measurable_snd)).inter
      (measurableSet_lt measurable_const (h.comp (measurable_snd.sub measurable_fst))))

theorem difference_measure : QuasiMeasurePreserving (fun p : X × X => p.2-p.1) vol2 volume := by
  have h := (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure X) (volume : Measure X)).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure X)) (ν := volume)).quasiMeasurePreserving
  exact h

theorem tri_meas {q : ℝ} (hq : 0 < q) : AEStronglyMeasurable (tri q) vol2 := by
  have h := field_measurable hq
  exact (((h.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).pow 2).mul
    ((h.comp_quasiMeasurePreserving difference_measure).pow 2)).mul
    ((h.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).pow 2)

theorem tri_cut {q : ℝ} (hq : 0 < q) {η : ℝ} (hη : 0 < η) : IntegrableOn (tri q) (apart η) vol2 := by
  obtain ⟨C,hC⟩ := site_limit hq
  let B := 2*C/η
  let c := C^2+B^2
  have hi : Integrable (fun p : X × X => c*major ‖p.1‖*(c*major ‖p.2‖)*B^2) vol2 :=
    ((major_integrable.const_mul c).mul_prod (major_integrable.const_mul c)).mul_const _
  refine hi.integrableOn.mono' (tri_meas hq).restrict ?_
  filter_upwards [ae_restrict_mem (apart_meas η),ae_restrict_of_ae ae_pair] with p hp hp0
  have h1 := hC _ hp0.1
  have h2 := hC _ hp0.2.1
  have h3 := hC _ hp0.2.2
  have b1 := (cut_bound hη (hp.1.trans_le (len_le _)) h1.m0 h1.nonneg h1.m1 h1.m2).2
  have b2 := (cut_bound hη (hp.2.1.trans_le (len_le _)) h2.m0 h2.nonneg h2.m1 h2.m2).2
  have b3 := (cut_bound hη (hp.2.2.trans_le (len_le _)) h3.m0 h3.nonneg h3.m1 h3.m2).1
  have hc : 0 ≤ c := by positivity
  have n1 := major_nonneg (norm_nonneg p.1)
  have n2 := major_nonneg (norm_nonneg p.2)
  have h4 : field q (p.2-p.1)^2 ≤ B^2 := pow_le_pow_left₀ h3.m0 b3 2
  rw [Real.norm_of_nonneg (by unfold tri; positivity)]
  calc
    _ = field q p.1^2*field q p.2^2*field q (p.2-p.1)^2 := by unfold tri; ring
    _ ≤ _ := by gcongr

theorem tri_dilate {p : ℝ} (hp : 0 < p) (η : ℝ) :
    ∫ x in apart (p*η), tri ((1/p)^2) x ∂vol2 = ∫ x in apart η, tri 1 x ∂vol2 := by
  rw [← integral_indicator (apart_meas _),← integral_indicator (apart_meas _)]
  have h := Measure.integral_comp_smul vol2 ((apart (p*η)).indicator (tri ((1/p)^2))) p
  have hd : Module.finrank ℝ (X × X) = 6 := by
    rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  rw [hd,abs_of_pos (by positivity),smul_eq_mul] at h
  have h1 : ∫ x : X × X, (apart (p*η)).indicator (tri ((1/p)^2)) (p • x) ∂vol2 =
      (p⁻¹)^6*∫ x, (apart η).indicator (tri 1) x ∂vol2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_pair] with x hx
    have e : (p • x).2-(p • x).1 = p • (x.2-x.1) := (smul_sub _ _ _).symm
    have h2 : p • x ∈ apart (p*η) ↔ x ∈ apart η := by
      simp only [apart,mem_ofPred_eq,e]
      rw [Prod.smul_fst,Prod.smul_snd,len_smul hp,len_smul hp,len_smul hp]
      simp only [mul_lt_mul_iff_right₀ hp]
    by_cases h3 : x ∈ apart η
    · rw [indicator_of_mem h3,indicator_of_mem (h2.mpr h3)]
      unfold tri
      rw [e,Prod.smul_fst,Prod.smul_snd,field_smul hp hx.1,field_smul hp hx.2.1,field_smul hp hx.2.2]
      ring
    · rw [indicator_of_notMem h3,indicator_of_notMem (mt h2.mp h3),mul_zero]
  rw [h1] at h
  have hp6 : (p⁻¹)^6 = (p^6)⁻¹ := inv_pow p 6
  rw [hp6] at h
  exact (mul_left_cancel₀ (by positivity : (p^6)⁻¹ ≠ 0) h).symm

theorem tri_integrable {q : ℝ} (hq : 0 < q) : Integrable (fun p => tri q p - tri 1 p) vol2 := by
  obtain ⟨C,hC⟩ := site_limit hq
  refine (pair_integrable.const_mul (3*(2*C^2)^3)).mono' ((tri_meas hq).sub (tri_meas one_pos)) ?_
  filter_upwards [ae_pair] with p hp
  exact triangle_bound (hC _ hp.1) (hC _ hp.2.2) (hC _ hp.2.1) (norm_pos_iff.mpr hp.1)
    (norm_pos_iff.mpr hp.2.2) (norm_pos_iff.mpr hp.2.1) le_rfl le_rfl le_rfl

theorem tri_value {p : ℝ} (hp : 0 < p) :
    Tendsto (fun η => (∫ x in apart η, tri 1 x ∂vol2) - ∫ x in apart (p*η), tri 1 x ∂vol2) (𝓝[>] 0)
      (𝓝 (triLimit ((1/p)^2))) := by
  have hq : 0 < (1/p)^2 := by positivity
  have h := remove (tri_integrable hq) (A := fun η => apart (p*η)) (fun η => apart_meas _) (by
    filter_upwards [ae_pair] with x hx
    filter_upwards [small_eventually (p := p) (len_pos hx.1),small_eventually (p := p) (len_pos hx.2.1),
      small_eventually (p := p) (len_pos hx.2.2)] with η a b c
    exact ⟨a,b,c⟩)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη' : 0 < p*η := mul_pos hp hη
  rw [integral_sub (tri_cut hq hη') (tri_cut one_pos hη'),tri_dilate hp]

/-! The same integrals on the Euclidean space. -/

theorem unit_field {z : E3} (hz : z ≠ 0) : field 1 (WithLp.ofLp z) = yukawaG ‖z‖ := by
  have h := field_norm one_pos hz
  rw [one_pow,one_mul] at h
  exact h

theorem outside_euclid (η : ℝ) (n : ℕ) :
    ∫ x in outside η, field 1 x^n = ∫ z in {z : E3 | η < ‖z‖}, yukawaG ‖z‖^n := by
  rw [← integral_indicator (outside_meas _),to_euclid,
    ← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  refine integral_congr_ae ?_
  filter_upwards [(compl_mem_ae_iff.mpr (measure_singleton (0:E3)) : ∀ᵐ z : E3, z ≠ 0)] with z hz
  have h : WithLp.ofLp z ∈ outside η ↔ z ∈ {z : E3 | η < ‖z‖} := by
    simp only [outside,mem_ofPred_eq,len_norm]
  by_cases h1 : z ∈ {z : E3 | η < ‖z‖}
  · rw [indicator_of_mem h1,indicator_of_mem (h.mpr h1),unit_field hz]
  · rw [indicator_of_notMem h1,indicator_of_notMem (mt h.mp h1)]

theorem apart_euclid (η : ℝ) : ∫ x in apart η, tri 1 x ∂vol2 = yukTri η := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have he : MeasurePreserving (e.prodCongr e) ((volume : Measure E3).prod volume) vol2 :=
    (PiLp.volume_preserving_ofLp (Fin 3)).prod (PiLp.volume_preserving_ofLp (Fin 3))
  unfold yukTri
  rw [← integral_indicator (apart_meas _),← he.integral_comp',
    ← integral_indicator (Singular.eucTriCutoff_measurable η)]
  refine integral_congr_ae ?_
  filter_upwards [he.quasiMeasurePreserving.ae ae_pair] with z hz
  have z1 : z.1 ≠ 0 := fun h => hz.1 (by change WithLp.ofLp z.1 = 0; rw [h]; rfl)
  have z2 : z.2 ≠ 0 := fun h => hz.2.1 (by change WithLp.ofLp z.2 = 0; rw [h]; rfl)
  have z3 : z.2 - z.1 ≠ 0 := fun h => hz.2.2 (by
    change WithLp.ofLp z.2 - WithLp.ofLp z.1 = 0
    rw [← WithLp.ofLp_sub,h]; rfl)
  have h : (e.prodCongr e) z ∈ apart η ↔ z ∈ eucTriCutoff η := by
    change (η < len (WithLp.ofLp z.1) ∧ η < len (WithLp.ofLp z.2) ∧
      η < len (WithLp.ofLp z.2 - WithLp.ofLp z.1)) ↔ _
    rw [← WithLp.ofLp_sub,len_norm,len_norm,len_norm,norm_sub_rev]
    rfl
  have h2 : tri 1 ((e.prodCongr e) z) = euclideanTriangleIntegrand z := by
    change field 1 (WithLp.ofLp z.1)^2*field 1 (WithLp.ofLp z.2 - WithLp.ofLp z.1)^2*
      field 1 (WithLp.ofLp z.2)^2 = _
    rw [← WithLp.ofLp_sub,unit_field z1,unit_field z2,unit_field z3,norm_sub_rev]
    unfold euclideanTriangleIntegrand
    ring
  by_cases h1 : z ∈ eucTriCutoff η
  · rw [indicator_of_mem h1,indicator_of_mem (h.mpr h1),h2]
  · rw [indicator_of_notMem h1,indicator_of_notMem (mt h.mp h1)]

/-- The lattices exist at every spacing, so the constants are unique. -/
theorem rows_unique {h tri h' tri' : ℝ → ℝ} (H : FlatRows h tri) (H' : FlatRows h' tri') {p : ℝ}
    (hp : 0 < p) : h p = h' p ∧ tri p = tri' p := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by positivity
  have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have a := H p hp ε he h0 _ _ (fun i => kernel_massive one_pos (he i))
    (fun i => kernel_massive (zpow_pos hp _) (he i))
  have b := H' p hp ε he h0 _ _ (fun i => kernel_massive one_pos (he i))
    (fun i => kernel_massive (zpow_pos hp _) (he i))
  exact ⟨tendsto_nhds_unique a.1 b.1,tendsto_nhds_unique a.2 b.2⟩

end Ordered.Profile.Built.Flat

namespace Ordered.Profile.Built

/-- The two constants of the infinite lattice are the regular values of the flat kernels
of mass one and of mass 1/p, with the exclusion |z| > pη. -/
theorem flat_values {h tri : ℝ → ℝ} (hF : FlatRows h tri) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun η => yuk4 (p*η) - yuk4 η/p - 4*((1/p-1)/(4*π))*yuk3 η) (𝓝[>] 0) (𝓝 (h p)) ∧
      Tendsto (fun η => yukTri η - yukTri (p*η)) (𝓝[>] 0) (𝓝 (tri p)) := by
  obtain ⟨e1,e2⟩ := Flat.rows_unique hF Flat.flatRows hp
  rw [e1,e2]
  simp only [Flat.mass_eq]
  constructor
  · refine (Flat.fourth_value hp).congr fun η => ?_
    rw [Flat.outside_euclid,Flat.outside_euclid,Flat.outside_euclid]
    rfl
  · refine (Flat.tri_value hp).congr fun η => ?_
    rw [Flat.apart_euclid,Flat.apart_euclid]

end Ordered.Profile.Built
end
