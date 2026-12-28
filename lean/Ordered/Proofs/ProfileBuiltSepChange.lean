-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepWindow
public import Ordered.Proofs.ProfileBuiltCubesGreen
public import Ordered.Proofs.LatitudeGeoCubicGreen

/-! The change of the local prescription as a bounded test of the inner sites, and the lattice coefficients at the base parameter. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Ordered.Surface Curvature
open Collars (dFlat Reference ratios)

/-- The exponent of one site in the local prescription with parameter q. -/
def sepDens (E : LocalRows) (lam mu q y : ℝ) : ℝ :=
  localVacuumDensity E (lam*q) - localInteractionDensity E (lam*q) (dFlat lam mu q/2) y
def sepDiff (E : LocalRows) (lam mu q y : ℝ) : ℝ := sepDens E lam mu q y - sepDens E lam mu 1 y

theorem sepDiff_one (E : LocalRows) (lam mu y : ℝ) : sepDiff E lam mu 1 y = 0 := sub_self _

theorem sepDiff_cont (E : LocalRows) (lam mu q : ℝ) : Continuous (sepDiff E lam mu q) := by
  unfold sepDiff sepDens localInteractionDensity wick4 wick2
  fun_prop

variable {E : LocalRows} {lam mu M : ℝ} {n : ℕ} {D : Finset QuarticField.Site}
  {S : QuarticField.Site → Prop} {q : QuarticField.Site → ℝ}

def sepPhi (E : LocalRows) (lam mu : ℝ) (n : ℕ) (D : Finset QuarticField.Site)
    (q : QuarticField.Site → ℝ) (x : ↥D → ℝ) : ℝ :=
  Real.exp (∑ i : ↥D, QuarticField.mesh n^3 * sepDiff E lam mu (q i.val) (x i))

theorem sepPhi_cont : Continuous (sepPhi E lam mu n D q) := by
  unfold sepPhi
  refine Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => continuous_const.mul ?_)
  exact (sepDiff_cont E lam mu _).comp (continuous_apply i)

theorem sepPhi_bounded (E : LocalRows) (lam mu : ℝ) (n : ℕ) (D : Finset QuarticField.Site)
    (q : QuarticField.Site → ℝ) : ∃ M, 0 < M ∧ ∀ x ∈ clip n ↥D, sepPhi E lam mu n D q x ≤ M := by
  have hc : IsCompact (clip n ↥D) := by
    have he : clip n ↥D = Set.pi univ fun _ => Icc (-(QuarticField.mesh n)⁻¹) (QuarticField.mesh n)⁻¹ := by
      ext x
      exact ⟨fun h i _ => abs_le.mp (h i),fun h i => abs_le.mpr (h i trivial)⟩
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (f := sepPhi E lam mu n D q) sepPhi_cont.continuousOn
  refine ⟨max M 1,lt_max_of_lt_right one_pos,fun x hx => ?_⟩
  exact ((le_abs_self _).trans (hM x hx)).trans (le_max_left _ _)

/-- The insertion divided by its maximum on the cut. -/
def sepTest (E : LocalRows) (lam mu : ℝ) (n : ℕ) (D : Finset QuarticField.Site)
    (q : QuarticField.Site → ℝ) (M : ℝ) (x : ↥D → ℝ) : ℝ := min (sepPhi E lam mu n D q x / M) 1

theorem sepTest_clip (hM : 0 < M) {x : ↥D → ℝ} (h : sepPhi E lam mu n D q x ≤ M) :
    M * sepTest E lam mu n D q M x = sepPhi E lam mu n D q x := by
  rw [sepTest,min_eq_left ((div_le_one hM).mpr h),mul_div_cancel₀ _ hM.ne']

theorem sepTest_reads (hM : 0 < M) (hq : ∀ i, ¬S i → q i = 1) :
    Surface.Reads D S (sepTest E lam mu n D q M) := by
  refine ⟨((sepPhi_cont.measurable).div_const M).min measurable_const,fun x => ⟨?_,min_le_right _ _⟩,
    fun x y h => ?_⟩
  · exact le_min (div_nonneg (Real.exp_pos _).le hM.le) zero_le_one
  · unfold sepTest sepPhi
    rw [Finset.sum_congr rfl fun i _ => ?_]
    by_cases hi : S i.val
    · rw [h i hi]
    · rw [hq _ hi,sepDiff_one,sepDiff_one]

/-- The lattice function of the model is the unique mass-one Green function. -/
theorem sep_green {g : QuarticField.Site → ℝ} (h : IsGreen (QuarticField.mesh n) g) :
    g = QuarticField.green n := by
  have hh := QuarticField.mesh_pos n
  rw [cubes_unique hh h,CubicWindow.green_eq]
  refine (Charts.Cubic.unique hh ⟨11664/QuarticField.mesh n,fun z => ?_⟩ (CubicWindow.E_equation hh)).symm
  rw [abs_of_nonneg (CubicWindow.E_nn hh z)]
  exact CubicWindow.E_mesh hh z

theorem sep_green_zero {g : QuarticField.Site → ℝ} (h : IsGreen (QuarticField.mesh n) g) :
    g 0 ≤ 11664/QuarticField.mesh n := by
  rw [sep_green h,CubicWindow.green_eq]
  exact CubicWindow.E_mesh (QuarticField.mesh_pos n) 0

/-- The local row of the flat prescription is the bare coefficient of the model. -/
theorem sep_diagonal (p : QuarticField.Parameters) {g : QuarticField.Site → ℝ}
    (h : IsGreen (QuarticField.mesh n) g) :
    QuarticField.mesh n^3 + 6*QuarticField.mesh n + QuarticField.mesh n^3 *
      (-12*(p.coupling*1)*(rowsOf (QuarticField.mesh n) g).γ + 2*(dFlat p.coupling p.mass 1/2) +
        96*(p.coupling*1)^2*(rowsOf (QuarticField.mesh n) g).j) = QuarticField.diagonal p n := by
  have hd : dFlat p.coupling p.mass 1 = p.mass := by
    unfold dFlat
    rw [Real.log_one]
    ring
  rw [hd,sep_green h]
  unfold QuarticField.diagonal QuarticField.Parameters.bare QuarticField.counterterm rowsOf
  ring

/-- A lower bound of the bare coefficients, uniform in the parameter. -/
theorem sep_coefficients {lam : ℝ} (hl : 0 < lam) (mu : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (n : ℕ) (g : QuarticField.Site → ℝ), IsGreen (QuarticField.mesh n) g → ∀ q ∈ ratios,
      12*(lam*q)*(rowsOf (QuarticField.mesh n) g).γ ≤ 2*(dFlat lam mu q/2) +
        96*(lam*q)^2*(rowsOf (QuarticField.mesh n) g).j + 4*(lam*q)*(K/QuarticField.mesh n) := by
  have hc : ContinuousOn (fun q => dFlat lam mu q) ratios := by
    have hp : ∀ a ∈ ratios, a ≠ (0:ℝ) := fun _ ha =>
      ((by norm_num : (0:ℝ)<1/5).trans_le ha.1).ne'
    unfold dFlat
    fun_prop (disch := exact hp)
  obtain ⟨B,hB⟩ := (show IsCompact ratios from isCompact_Icc).exists_bound_of_continuousOn hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 ⟨by norm_num,by norm_num⟩)
  refine ⟨34992 + 5*B/(4*lam),by positivity,fun n g h q hq => ?_⟩
  have hh := QuarticField.mesh_pos n
  have hh1 : QuarticField.mesh n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq0 : 1/5 ≤ q := hq.1
  have h1 : 12*(lam*q)*(rowsOf (QuarticField.mesh n) g).γ ≤ 4*(lam*q)*(34992/QuarticField.mesh n) := by
    have h2 := mul_le_mul_of_nonneg_left (sep_green_zero h) (show 0 ≤ 12*(lam*q) by positivity)
    refine h2.trans_eq ?_
    ring
  have h2 : 0 ≤ 96*(lam*q)^2*(rowsOf (QuarticField.mesh n) g).j :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg fun z => pow_nonneg (h.nonneg z) 3))
  have h3 : -B ≤ dFlat lam mu q := (abs_le.mp (hB q hq)).1
  have h4 : B ≤ 4*(lam*q)*(5*B/(4*lam)/QuarticField.mesh n) := by
    have h5 : 4*(lam*q)*(5*B/(4*lam)/QuarticField.mesh n) = 5*q*B/QuarticField.mesh n := by field_simp
    rw [h5,le_div_iff₀ hh]
    nlinarith [mul_le_mul_of_nonneg_left hh1 hB0]
  rw [add_div,mul_add]
  linarith

end Ordered.Profile.Built
end
