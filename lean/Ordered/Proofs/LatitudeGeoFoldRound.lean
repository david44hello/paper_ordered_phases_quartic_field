-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoFoldVolume

/-! Rounding to the cubic lattice inside the closed annulus. A point whose nearest
lattice point is outside is first moved by one mesh length into the annulus. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) (n : ℕ)

theorem fold_mesh_half : mesh n ≤ 1/2 := by
  unfold mesh
  rw [pow_succ]
  have := pow_le_one₀ (n := n) (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  linarith

theorem fold_lattice_apply (z : Site) (k : Fin 3) : lattice n z k = mesh n * z k := rfl

def rounded (z : E) : Site := Grid.nearest (mesh n) z

theorem rounded_near (z : E) : ‖z - lattice n (rounded n z)‖ < mesh n := by
  rw [← dist_eq_norm]
  exact Grid.radius (mesh_pos n) (Grid.round_mem (mesh_pos n) z)

theorem rounded_measurable : Measurable (rounded n) := by
  refine Measurable.of_eval fun k => ?_
  change Measurable fun z : E => round (z k / mesh n)
  simp only [round_eq]
  exact Measurable.floor (((by fun_prop : Measurable fun z : E => z k).div_const _).add_const _)

theorem rounded_eq {z : E} {w : Site} (h : ∀ k, |z k - lattice n w k| < mesh n/2) :
    rounded n z = w := by
  funext k
  have hh := mesh_pos n
  obtain ⟨h1,h2⟩ := abs_lt.mp (h k)
  rw [fold_lattice_apply] at h1 h2
  change round (z k / mesh n) = w k
  rw [round_eq,Int.floor_eq_iff]
  constructor
  · rw [← sub_le_iff_le_add,le_div_iff₀ hh]; nlinarith
  · rw [← lt_sub_iff_add_lt,div_lt_iff₀ hh]; nlinarith

theorem fold_axis_le (z : E) (k : Fin 3) : |z k| ≤ ‖z‖ := by
  simpa using PiLp.norm_apply_le z k

theorem rounded_ball {z : E} {w : Site} (h : ‖z - lattice n w‖ < mesh n/2) : rounded n z = w :=
  rounded_eq n fun k => (fold_axis_le (z - lattice n w) k).trans_lt h

/-- Move by one mesh length along the ray, away from the nearer sphere. -/
def moved (z : E) : E := (if ‖z‖ ≤ 3*P.R then 1 + mesh n/‖z‖ else 1 - mesh n/‖z‖) • z

theorem moved_spec {z : E} (hz : z ∈ P.shell) : ‖z - P.moved n z‖ = mesh n ∧
    ‖P.moved n z‖ = if ‖z‖ ≤ 3*P.R then ‖z‖ + mesh n else ‖z‖ - mesh n := by
  have hr := P.radius_pos
  have hh := mesh_pos n
  have h1 : P.R ≤ ‖z‖ := hz.1
  have hn : 0 < ‖z‖ := hr.trans_le h1
  have hu := fold_mesh_half n
  have hR := P.hR
  unfold moved
  split
  · constructor
    · rw [show z - (1 + mesh n/‖z‖) • z = -((mesh n/‖z‖) • z) by module,norm_neg,norm_smul,
        Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hn.ne']
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),add_mul,div_mul_cancel₀ _ hn.ne',one_mul]
  · constructor
    · rw [show z - (1 - mesh n/‖z‖) • z = (mesh n/‖z‖) • z by module,norm_smul,
        Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hn.ne']
    · have h2 : mesh n/‖z‖ ≤ 1 := (div_le_one hn).mpr (by linarith)
      rw [norm_smul,Real.norm_of_nonneg (by linarith),sub_mul,div_mul_cancel₀ _ hn.ne',one_mul]

/-- The label of a point of the annulus. -/
def snap (z : E) : Site :=
  if lattice n (rounded n z) ∈ P.shell then rounded n z else rounded n (P.moved n z)

theorem snap_mem {z : E} (hz : z ∈ P.shell) : lattice n (P.snap n z) ∈ P.shell := by
  unfold snap
  split
  · assumption
  · obtain ⟨-,he⟩ := P.moved_spec n hz
    have hd := rounded_near n (P.moved n z)
    have hu := fold_mesh_half n
    have hR := P.hR
    have h1 : P.R ≤ ‖z‖ := hz.1
    have h2 : ‖z‖ ≤ 5*P.R := hz.2
    obtain ⟨h3,h4⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hd.le)
    change ‖lattice n (rounded n (P.moved n z))‖ ∈ Icc P.R (5*P.R)
    rw [he] at h3 h4
    split at h3 <;> constructor <;> simp_all <;> linarith

theorem snap_near {z : E} (hz : z ∈ P.shell) : ‖z - lattice n (P.snap n z)‖ ≤ 2*mesh n := by
  unfold snap
  split
  · linarith [rounded_near n z,mesh_pos n]
  · have := norm_sub_le_norm_sub_add_norm_sub z (P.moved n z) (lattice n (rounded n (P.moved n z)))
    linarith [rounded_near n (P.moved n z),(P.moved_spec n hz).1]

theorem snap_eq {z : E} {w : Site} (hw : lattice n w ∈ P.shell) (h : rounded n z = w) :
    P.snap n z = w := by
  unfold snap
  rw [h,ite_eq_left hw]

/-- Away from the two spheres the label is the ordinary nearest lattice point. -/
theorem snap_inner {z : E} (hz : z ∈ P.shell)
    (hw : ‖lattice n (P.snap n z)‖ ∈ Icc (P.R+4*mesh n) (5*P.R-4*mesh n)) :
    P.snap n z = rounded n z := by
  by_cases h : lattice n (rounded n z) ∈ P.shell
  · exact ite_eq_left h
  · exfalso
    refine h ?_
    have h1 := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (P.snap_near n hz))
    have h2 := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (rounded_near n z).le)
    have hh := mesh_pos n
    exact ⟨by linarith [hw.1],by linarith [hw.2]⟩

theorem snap_measurable : Measurable (P.snap n) := by
  have hl : Measurable (lattice n) := measurable_of_countable _
  have hr := rounded_measurable n
  have hm : Measurable (P.moved n) := by
    unfold moved
    have hs : MeasurableSet {z : E | ‖z‖ ≤ 3*P.R} := measurableSet_le measurable_norm measurable_const
    have h1 : Measurable (fun z : E => 1 + mesh n/‖z‖) := by fun_prop
    have h2 : Measurable (fun z : E => 1 - mesh n/‖z‖) := by fun_prop
    exact (Measurable.ite hs h1 h2).smul measurable_id
  exact Measurable.ite ((hl.comp hr) P.fold_shell_measurable) hr (hr.comp hm)

theorem fold_plane_null (k : Fin 3) (c : ℝ) : volume {z : E | z k = c} = 0 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
    (s := {f : Fin 3 → ℝ | f k = c})
    (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).nullMeasurableSet
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · rw [volume_pi]
    exact Measure.pi_hyperplane (α := fun _ : Fin 3 => ℝ) (fun _ => volume) k c

/-- Outside a null set the closed cube is the rounding cell. -/
theorem rounded_ae : ∀ᵐ z : E, ∀ w : Site, rounded n z = w ↔
    ∀ k, |z k - lattice n w k| ≤ mesh n/2 := by
  have h : ∀ᵐ z : E, ∀ (k : Fin 3) (m : ℤ) (b : Bool),
      z k ≠ mesh n * m + (if b then mesh n/2 else -(mesh n/2)) := by
    simp only [ae_all_iff]
    intro k m b
    exact measure_mono_null (fun z hz => not_not.mp hz) (fold_plane_null k _)
  filter_upwards [h] with z hz w
  constructor
  · rintro rfl
    exact Grid.round_mem (mesh_pos n) z
  · intro hw
    refine rounded_eq n fun k => (hw k).lt_of_ne fun he => ?_
    rw [fold_lattice_apply] at he
    rcases (abs_eq (by have := mesh_pos n; positivity)).mp he with e | e
    · exact hz k (w k) true (by simp only [ite_true]; linarith)
    · exact hz k (w k) false (by simp only [Bool.false_eq_true,ite_false]; linarith)

theorem fold_cube_volume (c : E) {s : ℝ} (hs : 0 ≤ s) :
    volume.real {z : E | ∀ k, |z k - c k| ≤ s/2} = s^3 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
    (s := Icc (fun k => c k - s/2) (fun k => c k + s/2)) measurableSet_Icc.nullMeasurableSet
  have he : {z : E | ∀ k, |z k - c k| ≤ s/2} =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' Icc (fun k => c k - s/2) (fun k => c k + s/2) := by
    ext z
    simp only [mem_ofPred_eq,mem_preimage,mem_Icc,Pi.le_def,← forall_and]
    refine forall_congr' fun k => ?_
    rw [abs_le]
    change _ ↔ c k - s/2 ≤ z k ∧ z k ≤ c k + s/2
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [measureReal_def,he,h,Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp only [add_sub_sub_cancel,add_halves,ENNReal.toReal_ofReal hs,Finset.prod_const]
  simp

end Ordered.Charts.Physical
end
