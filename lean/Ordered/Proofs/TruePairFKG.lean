-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairModel

/-! Positive-field association of two spins. The common linear tilt
couples only to the sum coordinate. The product of the two differences
is a positive sign polynomial in the difference coordinates. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Parity Bulk.Four
variable {I : Type} [Fintype I] {J : I → I → ℝ} {r l h : I → ℝ}

lemma linear_tilt (hh : ∀ i, 0 ≤ h i) (r : I → ℝ) (z : Config I) :
    SignPositive (fun s => tilt r r h (orbit z s).1 + tilt r r h (orbit z s).2) := by
  have he (u : Config I) : tilt r r h u.1 + tilt r r h u.2 =
      ∑ i, (h i * Real.sqrt 2) * U i u := by
    simp only [tilt,sub_self,zero_div,zero_mul,Finset.sum_const_zero,add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [U_eq]; field_simp
  simp_rw [he,U,rot_orbit]
  exact signs_sum _ fun i => .mul (.const (mul_nonneg (hh i) (Real.sqrt_nonneg _)))
    (.mul (.const (abs_nonneg _)) (.coord _))

omit [Fintype I] in
lemma differences (i j : I) (z : Config I) :
    SignPositive (fun s => ((orbit z s).1 i * (orbit z s).1 j +
      (orbit z s).2 i * (orbit z s).2 j) - ((orbit z s).1 i * (orbit z s).2 j +
      (orbit z s).1 j * (orbit z s).2 i)) := by
  have he (u : Config I) : u.1 i * u.1 j + u.2 i * u.2 j -
      (u.1 i * u.2 j + u.1 j * u.2 i) = 2 * V i u * V j u := by
    rw [mul_assoc,V_eq,V_eq,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simp_rw [he,V,rot_orbit]
  exact .mul (.mul (.const (by norm_num)) (.mul (.const (abs_nonneg _)) (.coord _)))
    (.mul (.const (abs_nonneg _)) (.coord _))

lemma associate (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) (hh : ∀ i, 0 ≤ h i)
    {F : Config I → ℝ} (hf : Integrable F
      ((gibbsMeasure J h r l).prod (gibbsMeasure J h r l)))
    (hs : ∀ z, SignPositive (fun s => F (orbit z s))) :
    0 ≤ ∫ z, F z ∂(gibbsMeasure J h r l).prod (gibbsMeasure J h r l) := by
  let D (z : Config I) := density J h r l z.1 * density J h r l z.2
  have he : (gibbsMeasure J h r l).prod (gibbsMeasure J h r l) =
      volume.withDensity (fun z => ENNReal.ofReal (D z)) := by
    rw [gibbsMeasure,prod_withDensity (measurable_density _ _ _ _)
      (measurable_density _ _ _ _),Measure.volume_eq_prod]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (density_pos J h r l hl z.1).le).symm
  have hm : Measurable (fun z => ENNReal.ofReal (D z)) :=
    (((continuous_density J h r l).comp continuous_fst).mul
      ((continuous_density J h r l).comp continuous_snd)).measurable.ennreal_ofReal
  have hr (z) : (ENNReal.ofReal (D z)).toReal = D z :=
    ENNReal.toReal_ofReal (mul_nonneg (density_pos J h r l hl z.1).le (density_pos J h r l hl z.2).le)
  rw [he,integrable_withDensity_iff_integrable_smul' hm (by simp)] at hf
  rw [he,integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [hr,smul_eq_mul] at hf ⊢
  refine integral_nonneg_of_sign_sum hf fun z => ?_
  rw [← Equiv.sum_comp (Parity.shift (orientation z))]
  have hpos := sq_nonneg (partitionFn J 0 r l / partitionFn J h r l)
  refine (signs_exp (linear_tilt hh r z) (.mul (.const hpos)
    (.mul (pairDensity_signPositive J r l hj z) (hs z)))).trans_eq ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  change _ = D (orbit z s) * F (orbit z s)
  unfold D pairDensity
  rw [Real.exp_add,density_eq hl J r r h (orbit z s).1,density_eq hl J r r h (orbit z s).2]
  ring

theorem fkg (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (hh : ∀ i, 0 ≤ h i) (r : I → ℝ) (i j : I) :
    let μ := gibbsMeasure J h r l
    0 ≤ (∫ x, x i * x j ∂μ) - (∫ x, x i ∂μ) * ∫ x, x j ∂μ := by
  let μ := gibbsMeasure J h r l
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have h₁ (i : I) : Value μ (fun x => x i) (∫ x, x i ∂μ) := by
    refine ⟨?_,rfl⟩
    simpa using integrable_eval J h r l hl (MvPolynomial.X i)
  have h₂ : Value μ (fun x => x i * x j) (∫ x, x i * x j ∂μ) :=
    ⟨integrable_pair _ _ _ _ hl i j,rfl⟩
  have he := (h₂.left.add h₂.right).sub
    (((h₁ i).tensor (h₁ j)).add ((h₁ j).tensor (h₁ i)))
  have hk := (associate hj hl hh (r := r) he.1 (differences i j)).trans_eq he.2
  change 0 ≤ (∫ x, x i * x j ∂μ) - (∫ x, x i ∂μ) * ∫ x, x j ∂μ
  linarith only [hk]

theorem Model.cov_nonneg (g : Model I) (r₀ : I → ℝ) (A : ℝ) {h : ℝ}
    (hh : 0 ≤ h) (i j : I) : 0 ≤ g.cov r₀ A h i j :=
  fkg g.bonds g.quartic (fun k => mul_nonneg (g.volume k).le hh) _ _ _

end Ordered.TruePair
end
