-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCubesGreen

/-! The free Gaussian of given volumes and conductances exists, and with it the cubic torus of every even size and every spacing. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars

variable {k : ℕ} {w : Fin k → ℝ} {J : Fin k → Fin k → ℝ}

theorem cubes_quadratic_cont (w : Fin k → ℝ) (J : Fin k → Fin k → ℝ) :
    Continuous (quadratic w J) := by unfold quadratic; fun_prop

theorem cubes_quadratic_lower (hJ : ∀ i j, 0 ≤ J i j) (x : Fin k → ℝ) :
    (∑ i, w i/2 * x i^2) ≤ quadratic w J x := by
  have h : 0 ≤ ∑ i, ∑ j, J i j * (x i - x j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hJ i j) (sq_nonneg _)
  have he : (∑ i, w i/2 * x i^2) = (∑ i, w i * x i^2)/2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  unfold quadratic
  linarith

theorem cubes_integrable (hw : ∀ i, 0 < w i) (hJ : ∀ i j, 0 ≤ J i j) :
    Integrable (fun x : Fin k → ℝ => exp (-quadratic w J x)) := by
  have h : Integrable (fun x : Fin k → ℝ => ∏ i, exp (-(w i/2) * x i^2)) :=
    Integrable.fintype_prod fun i => integrable_exp_neg_mul_sq (half_pos (hw i))
  refine h.mono' (continuous_exp.comp (cubes_quadratic_cont w J).neg).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le,← Real.exp_sum]
  apply exp_le_exp.mpr
  have := cubes_quadratic_lower (w := w) hJ x
  simp only [neg_mul,Finset.sum_neg_distrib]
  linarith

/-- The normalized Gaussian with its covariance is a grid. -/
theorem cubes_gauss (hw : ∀ i, 0 < w i) (hJ : ∀ i j, 0 ≤ J i j) (hs : ∀ i j, J j i = J i j) :
    ∃ G : Collars.Grid (Fin k), G.w = w ∧ Free G J := by
  let ρ := fun x : Fin k → ℝ => ENNReal.ofReal (exp (-quadratic w J x))
  have hi := cubes_integrable hw hJ
  have hp : 0 < ∫ x : Fin k → ℝ, exp (-quadratic w J x) := integral_exp_pos hi
  have he : (∫⁻ x, ρ x) = ENNReal.ofReal (∫ x : Fin k → ℝ, exp (-quadratic w J x)) :=
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)).symm
  let μ := (∫⁻ x, ρ x)⁻¹ • (volume : Measure (Fin k → ℝ)).withDensity ρ
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,smul_eq_mul]
    refine ENNReal.inv_mul_cancel ?_ ?_ <;> rw [he]
    · exact (ENNReal.ofReal_pos.mpr hp).ne'
    · exact ENNReal.ofReal_ne_top
  exact ⟨⟨μ,w,fun i => (hw i).le,fun i j => ∫ x, x i * x j ∂μ,
    fun i j => integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)⟩,rfl,
    ⟨hμ,hw,hs,hJ,⟨_,rfl⟩,fun _ _ => rfl⟩⟩

/-- Every integral against the free law is a normalized Lebesgue integral. -/
theorem Free.mean {G : Collars.Grid (Fin k)} (h : Free G J) :
    ∃ z : ℝ, 0 < z ∧ ∀ f : (Fin k → ℝ) → ℝ,
      (∫ x, f x ∂G.μ) = z * ∫ x, exp (-quadratic G.w J x) * f x := by
  obtain ⟨z,hz⟩ := h.density
  have hp := h.prob.measure_univ
  rw [hz,Measure.smul_apply,smul_eq_mul] at hp
  have h0 : z ≠ 0 := by rintro rfl; simp at hp
  have ht : z ≠ ∞ := by
    rintro rfl
    by_cases hv : (volume.withDensity (fun x => ENNReal.ofReal (exp (-quadratic G.w J x))))
        (univ : Set (Fin k → ℝ)) = 0
    · rw [hv,mul_zero] at hp; exact zero_ne_one hp
    · rw [ENNReal.top_mul hv] at hp; exact ENNReal.top_ne_one hp
  refine ⟨z.toReal,ENNReal.toReal_pos h0 ht,fun f => ?_⟩
  have hm : Measurable (fun x : Fin k → ℝ => ENNReal.ofReal (exp (-quadratic G.w J x))) :=
    (continuous_exp.comp (cubes_quadratic_cont G.w J).neg).measurable.ennreal_ofReal
  conv_lhs => rw [hz]
  rw [integral_smul_measure,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),smul_eq_mul]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

theorem cubes_near_symm {N : ℕ} (x y : Collars.Site N) : Near y x ↔ Near x y := by
  constructor <;> rintro ⟨d,h | h⟩
  · exact ⟨d,.inr (by rw [h]; simp)⟩
  · exact ⟨d,.inl (by rw [h]; simp)⟩
  · exact ⟨d,.inr (by rw [h]; simp)⟩
  · exact ⟨d,.inl (by rw [h]; simp)⟩

open scoped Classical in
/-- The cubic torus of every even size and every spacing, for given labels. -/
theorem cubes_torus {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (label : Fin k ≃ Collars.Site (2*m)) :
    ∃ G : Collars.Grid (Fin k),
      CubicTorus G (rowsOf ε (Charts.Cubic.reference hε).E) m label ε := by
  obtain ⟨G,hG,hF⟩ := cubes_gauss (w := fun _ : Fin k => ε^3)
    (J := fun i j => if Near (label i) (label j) then ε else 0) (fun _ => pow_pos hε 3)
    (fun i j => by split_ifs <;> [exact hε.le; exact le_rfl])
    (fun i j => by simp only [cubes_near_symm (label i) (label j)])
  exact ⟨G,hm,hε,fun i => congrFun hG i,hF,_,cubes_isGreen hε,rfl⟩

end Ordered.Profile.Built
end
