-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudePhysicalTest

/-! Choose the meridian in the plane through the pole and the first observation axis. Integrate the latitude density over each exact band. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Topology Classical ENNReal
namespace Ordered.Profile.Annular.Data
open Pressure RingModes WeakSlabs

variable {R b lam mu : ℝ} {v : E} {B : Budget} {L : Collars.Lattices lam mu}
    {D : ℕ → Traces} {hl : 0 < lam}
    {cylinder : Cylinder R} (A : Data B L hl R b D cylinder) (a : Motion.Axes v) (c : E)
    (cells : ∀ i, Latitude.Regular (A.count i)) (hc : Longitude.GaussianSites.DegreeFour)
    {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {d h k : ℝ}

open Charts Real
open scoped RealInnerProductSpace
attribute [local instance] gridTime gridAngle gridRings

include a in
lemma pole_exists : ∃ z : E, ‖z‖ = 1 ∧ ⟪v,z⟫ = 0 ∧ ⟪a.w,z⟫ = 0 := by
  let U := Submodule.span ℝ ({v,a.w} : Set E)
  have hu : Module.finrank ℝ U ≤ 2 := by
    refine (finrank_span_le_card _).trans ?_
    simp only [Set.toFinset_insert,Set.toFinset_singleton]
    exact (Finset.card_insert_le ..).trans (by simp)
  have h := U.finrank_add_finrank_orthogonal
  have he : Module.finrank ℝ E = 3 := by simp [E]
  have hp : 0 < Module.finrank ℝ Uᗮ := by omega
  have hn : Nontrivial Uᗮ := Module.finrank_pos_iff.mp hp
  obtain ⟨x,hx⟩ := exists_ne (0 : Uᗮ)
  let z := ‖x‖⁻¹ • x
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine ⟨z,hz,?_,?_⟩
  · exact z.property v (Submodule.subset_span (by simp))
  · exact z.property a.w (Submodule.subset_span (by simp))

def polarArc {R : ℝ} (s : ℝ) : E :=
  cos (s/R) • (pole_exists a).choose + sin (s/R) • a.w

theorem polar_unit (s : ℝ) : ‖polarArc (R := R) a s‖ = 1 := by
  have he := (pole_exists a).choose_spec
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [polarArc,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm,
    he.2.2,norm_smul,norm_smul,he.1,a.norm_w]
  simp only [Real.norm_eq_abs,mul_one,sq_abs,mul_zero,add_zero,one_pow]
  exact Real.cos_sq_add_sin_sq _

def regular (i : ℕ) : Latitude.Regular (A.count i) where
  meridian := polarArc (R := R) a
  unit := polar_unit a
  cell r := A.metric.latMeasure.restrict
    {s | AxisCells.band A.metric.latLength (A.count i) s = r}
  measurable := by unfold polarArc; fun_prop
  finite r := by infer_instance

theorem bands (hn : Tendsto A.count atTop atTop) : A.Bands (A.regular a) where
  continuous := by change Continuous (polarArc (R := R) a); unfold polarArc; fun_prop
  same _ := rfl
  many := hn
  mass i r := by
    change (A.metric.latMeasure.restrict
      {s | AxisCells.band A.metric.latLength (A.count i) s = r}).real univ = _
    rw [measureReal_def,Measure.restrict_apply_univ]
    exact A.metric.lat_mass r
  located i r := by
    have hs := AxisCells.band_measurable A.metric.latLength (A.count i) r
    have ha : ∀ᵐ s ∂A.metric.latMeasure, s ∈ Ico 0 A.metric.latLength :=
      ae_restrict_mem measurableSet_Ico
    exact (ae_restrict_of_ae ha).and (ae_restrict_mem hs)

end Ordered.Profile.Annular.Data
end
