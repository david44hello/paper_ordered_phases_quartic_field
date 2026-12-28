-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinLebowitz
public import Ordered.Proofs.TruePairMean
public import Ordered.Proofs.TruePairConcavity
public import Ordered.Proofs.TruePairFKG
public import Ordered.Proofs.TruePairTilt

/-! Monotonicity in the bare mass, and continuity on upper orthants.
The comparison permits the same nonnegative field on both sides. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic
open scoped Classical ENNReal Topology
open Ordered.TruePair
namespace Mass

variable {I : Type} [Fintype I]
open Ordered.Parity Ordered.TruePair.Field
variable {J : I → I → ℝ} {r t h l : I → ℝ}

lemma compare_tilt (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (ht : ∀ i, t i ≤ r i) (hh : ∀ i, 0 ≤ h i)
    {F : Config I → ℝ} (hf : Integrable F
      ((gibbsMeasure J h t l).prod (gibbsMeasure J h r l)))
    (hs : ∀ z, SignPositive (fun s => F (orbit z s))) :
    0 ≤ ∫ z, F z ∂(gibbsMeasure J h t l).prod (gibbsMeasure J h r l) := by
  let D (z : Config I) := density J h t l z.1 * density J h r l z.2
  have he : (gibbsMeasure J h t l).prod (gibbsMeasure J h r l) =
      volume.withDensity (fun z => ENNReal.ofReal (D z)) := by
    rw [gibbsMeasure,gibbsMeasure,prod_withDensity (measurable_density _ _ _ _)
      (measurable_density _ _ _ _),Measure.volume_eq_prod]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (density_pos J h t l hl z.1).le).symm
  have hm : Measurable (fun z => ENNReal.ofReal (D z)) :=
    (((continuous_density J h t l).comp continuous_fst).mul
      ((continuous_density J h r l).comp continuous_snd)).measurable.ennreal_ofReal
  have hr (z) : (ENNReal.ofReal (D z)).toReal = D z :=
    ENNReal.toReal_ofReal (mul_nonneg (density_pos J h t l hl z.1).le (density_pos J h r l hl z.2).le)
  rw [he,integrable_withDensity_iff_integrable_smul' hm (by simp)] at hf
  rw [he,integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [hr,smul_eq_mul] at hf ⊢
  refine integral_nonneg_of_sign_sum hf fun z => ?_
  rw [← Equiv.sum_comp (Parity.shift (orientation z))]
  have hpos := div_nonneg (partitionFn_pos J 0 r l hl).le (partitionFn_pos J h t l hl).le
  have hpos' := div_nonneg (partitionFn_pos J 0 r l hl).le (partitionFn_pos J h r l hl).le
  have hs' : SignPositive (fun s => tilt r t h (orbit z s).1 + tilt r r h (orbit z s).2) := by
    have he (u : Config I) : tilt r t h u.1 + tilt r r h u.2 =
        (tilt r r h u.1 + tilt r r h u.2) + tilt r t 0 u.1 := by
      simp [tilt]; ring
    simp_rw [he]
    exact .add (linear_tilt hh _ z) (tilt_pos ht (fun _ => le_refl 0) z)
  refine (signs_exp hs' (.mul (.const (mul_nonneg hpos hpos'))
    (.mul (pairDensity_signPositive J r l hj z) (hs z)))).trans_eq ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  change _ = D (orbit z s) * F (orbit z s)
  unfold D pairDensity
  rw [Real.exp_add,density_eq hl J r t h (orbit z s).1,density_eq hl J r r h (orbit z s).2]
  ring


theorem mean_mono (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (ht : ∀ i, t i ≤ r i) (hh : ∀ i, 0 ≤ h i) (i : I) :
    m J r l h i ≤ m J t l h i := by
  let μ := gibbsMeasure J h t l
  let ν := gibbsMeasure J h r l
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure J h t l hl
  have : IsProbabilityMeasure ν := isProbabilityMeasure_gibbsMeasure J h r l hl
  have hx : Integrable (fun x => x i) μ := by
    simpa using integrable_eval J h t l hl (MvPolynomial.X i)
  have hy : Integrable (fun x => x i) ν := by
    simpa using integrable_eval J h r l hl (MvPolynomial.X i)
  have hs (z : Config I) : SignPositive (fun s => (orbit z s).1 i - (orbit z s).2 i) := by
    have he (u : Config I) : u.1 i - u.2 i = Real.sqrt 2 * V i u := by
      rw [V_eq,mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)]
    simp_rw [he,V,rot_orbit]
    exact .mul (.const (Real.sqrt_nonneg _)) (.mul (.const (abs_nonneg _)) (.coord _))
  have he := compare_tilt hj hl ht hh (F := fun z => z.1 i - z.2 i)
    ((hx.comp_fst ν).sub (hy.comp_snd μ)) hs
  change 0 ≤ ∫ z, z.1 i - z.2 i ∂μ.prod ν at he
  rw [integral_sub (hx.comp_fst ν) (hy.comp_snd μ),integral_fun_fst (fun x : I → ℝ => x i),
    integral_fun_snd (fun x : I → ℝ => x i),probReal_univ,probReal_univ,one_smul,one_smul] at he
  exact sub_nonneg.mp he

lemma mixed_pos (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (hh : ∀ i, 0 ≤ h i) (r : I → ℝ) (i j : I) :
    0 ≤ ∫ x, x i * (x j * x j) ∂gibbsMeasure J h r l := by
  have : IsProbabilityMeasure (gibbsMeasure J h r l) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have : IsProbabilityMeasure (gibbsMeasure J 0 r l) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have hi : Integrable (fun x => x i * (x j * x j)) (gibbsMeasure J h r l) := by
    simpa [Fin.prod_univ_three,mul_assoc] using integrable_coordProd J h r l hl Finset.univ ![i,j,j]
  have he := positive_tilt hj hl (r := r) (t := r) (fun _ => le_rfl) hh
    (F := fun z => z.1 i * (z.1 j * z.1 j))
    (hi.comp_fst _) (fun z => .mul (first_pos z i) (.mul (first_pos z j) (first_pos z j)))
  rw [integral_fun_fst (fun x : I → ℝ => x i * (x j * x j)),probReal_univ,one_smul] at he
  exact he

theorem mean_cont (J : I → I → ℝ) (h r : I → ℝ) (hl : ∀ i, 0 < l i)
    {f : (I → ℝ) → ℝ} (hf : Tilt.Poly f) :
    ContinuousOn (fun q => ∫ x, f x ∂gibbsMeasure J h q l) (Ici r) := by
  have hw (q) (hq : r ≤ q) (x) : weight J h q l x ≤ weight J h r l x := by
    unfold weight logWeight
    refine Real.exp_le_exp.mpr (add_le_add (Finset.sum_le_sum fun j _ => ?_) le_rfl)
    exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hq j) zero_le_two) (sq_nonneg _))) le_rfl
  have hint {F : (I → ℝ) → ℝ} (hp : Tilt.Poly F) :
      ContinuousOn (fun q => ∫ x, weight J h q l x * F x) (Ici r) := by
    refine continuousOn_of_dominated (bound := fun x => ‖weight J h r l x * F x‖)
      (fun q _ => (hp.integrable J h q l hl).aestronglyMeasurable) ?_
      (hp.integrable J h r l hl).norm ?_
    · intro q hq
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (weight_pos _ _ _ _ _),
        abs_of_pos (weight_pos J h r l x)]
      exact mul_le_mul_of_nonneg_right (hw q hq x) (abs_nonneg _)
    · refine ae_of_all _ fun x => ?_
      unfold weight logWeight; fun_prop
  have hz : ContinuousOn (fun q => partitionFn J h q l) (Ici r) := by
    simpa only [mul_one] using! hint (Tilt.Poly.const 1)
  simp_rw [integral_gibbsMeasure J h _ l hl,gibbsMean]
  exact (hint hf).div hz (fun _ _ => (partitionFn_pos _ _ _ _ hl).ne')

end Mass
end Ordered.PhysicalSpin
end
