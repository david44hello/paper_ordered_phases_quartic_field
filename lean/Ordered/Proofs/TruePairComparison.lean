-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Bulk
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Zero-field comparison to a lower quadratic coefficient and a
nonnegative external field. The two-copy sign expansion proves both
directions of the sandwich needed in Section 13. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Parity

variable {I : Type}

theorem signs_sum {α : Type} (u : Finset α) {f : α → (I → Bool) → ℝ}
    (h : ∀ i, SignPositive (f i)) : SignPositive (fun s => ∑ i ∈ u, f i s) := by
  induction u using Finset.induction_on with
  | empty => simpa using SignPositive.const (I := I) (le_refl (0:ℝ))
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i) ih

theorem signs_pow {f : (I → Bool) → ℝ} (h : SignPositive f) (n : ℕ) :
    SignPositive (fun s => (f s)^n) := by
  induction n with
  | zero => simpa using SignPositive.const (I := I) (show (0:ℝ) ≤ 1 by norm_num)
  | succ n ih => simp only [pow_succ]; exact .mul ih h

theorem first_pos (z : Config I) (i : I) : SignPositive (fun s => (orbit z s).1 i) := by
  have he (u : Config I) : u.1 i = (Real.sqrt 2 / 2) * (U i u + V i u) := by
    rw [U_eq,V_eq]; field_simp; ring
  have hr (k : Bool) : SignPositive (fun s => rot (i,k) (orbit z s)) := by
    simp_rw [rot_orbit]
    exact .mul (.const (abs_nonneg _)) (.coord _)
  simp_rw [he]
  exact .mul (.const (by positivity)) (.add (hr false) (hr true))

theorem diff_pos (z : Config I) (i j : I) :
    SignPositive (fun s => (orbit z s).1 i * (orbit z s).1 j -
      (orbit z s).2 i * (orbit z s).2 j) := by
  have he (u : Config I) : u.1 i * u.1 j - u.2 i * u.2 j = U i u * V j u + V i u * U j u := by
    simp only [U_eq,V_eq,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hr (a : I × Bool) : SignPositive (fun s => rot a (orbit z s)) := by
    simp_rw [rot_orbit]
    exact .mul (.const (abs_nonneg _)) (.coord _)
  simp_rw [he]
  exact .add (.mul (hr _) (hr _)) (.mul (hr _) (hr _))

variable [Fintype I] {J : I → I → ℝ} {r t h l : I → ℝ}

theorem signs_exp [DecidableEq I] {f g : (I → Bool) → ℝ} (hf : SignPositive f) (hg : SignPositive g) :
    0 ≤ ∑ s, Real.exp (f s) * g s := by
  have hl : Tendsto (fun n : ℕ => ∑ s, (1 + f s / (n:ℝ))^n * g s)
      atTop (𝓝 (∑ s, Real.exp (f s) * g s)) :=
    tendsto_finsetSum _ (fun s _ => (Real.tendsto_one_add_div_pow_exp _).mul_const _)
  refine ge_of_tendsto' hl fun n => ?_
  simp only [div_eq_mul_inv]
  exact ((signs_pow (.add (.const (by norm_num)) (.mul hf (.const (by positivity)))) n).mul
    hg).sum_nonneg

def tilt (r t h : I → ℝ) (x : I → ℝ) := ∑ i, h i * x i + ∑ i, ((r i - t i)/2) * x i ^ 2

theorem tilt_pos (ht : ∀ i, t i ≤ r i) (hh : ∀ i, 0 ≤ h i) (z : Config I) :
    SignPositive (fun s => tilt r t h (orbit z s).1) := by
  unfold tilt
  exact .add (signs_sum _ (fun i => .mul (.const (hh i)) (first_pos z i)))
    (signs_sum _ (fun i => .mul (.const (div_nonneg (sub_nonneg.mpr (ht i)) (by norm_num)))
      (signs_pow (first_pos z i) 2)))

theorem density_eq (hl : ∀ i, 0 < l i) (J : I → I → ℝ) (r t h : I → ℝ) (x : I → ℝ) :
    density J h t l x = Real.exp (tilt r t h x) *
      (partitionFn J 0 r l / partitionFn J h t l * density J 0 r l x) := by
  have he : logWeight J h t l x = tilt r t h x + logWeight J 0 r l x := by
    unfold logWeight tilt
    rw [← add_assoc,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]; ring
  unfold density weight
  rw [he, Real.exp_add]
  field_simp [(partitionFn_pos J 0 r l hl).ne',(partitionFn_pos J h t l hl).ne']

/-- Expectation of an observable with a positive sign expansion in two
copies, the first of which has an additional positive tilt. -/
theorem positive_tilt (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (ht : ∀ i, t i ≤ r i) (hh : ∀ i, 0 ≤ h i)
    {F : Config I → ℝ} (hf : Integrable F
      ((gibbsMeasure J h t l).prod (gibbsMeasure J 0 r l)))
    (hs : ∀ z, SignPositive (fun s => F (orbit z s))) :
    0 ≤ ∫ z, F z ∂(gibbsMeasure J h t l).prod (gibbsMeasure J 0 r l) := by
  let D (z : Config I) := density J h t l z.1 * density J 0 r l z.2
  have he : (gibbsMeasure J h t l).prod (gibbsMeasure J 0 r l) =
      volume.withDensity (fun z => ENNReal.ofReal (D z)) := by
    rw [gibbsMeasure,gibbsMeasure,prod_withDensity (measurable_density _ _ _ _)
      (measurable_density _ _ _ _),Measure.volume_eq_prod]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (density_pos J h t l hl z.1).le).symm
  have hm : Measurable (fun z => ENNReal.ofReal (D z)) :=
    (((continuous_density J h t l).comp continuous_fst).mul
      ((continuous_density J 0 r l).comp continuous_snd)).measurable.ennreal_ofReal
  have hr (z) : (ENNReal.ofReal (D z)).toReal = D z :=
    ENNReal.toReal_ofReal (mul_nonneg (density_pos J h t l hl z.1).le (density_pos J 0 r l hl z.2).le)
  rw [he,integrable_withDensity_iff_integrable_smul' hm (by simp)] at hf
  rw [he,integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [hr,smul_eq_mul] at hf ⊢
  refine integral_nonneg_of_sign_sum hf fun z => ?_
  rw [← Equiv.sum_comp (Parity.shift (orientation z))]
  have hpos := div_nonneg (partitionFn_pos J 0 r l hl).le (partitionFn_pos J h t l hl).le
  refine (signs_exp (tilt_pos ht hh z) (.mul (.const hpos)
    (.mul (pairDensity_signPositive J r l hj z) (hs z)))).trans_eq ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  change _ = D (orbit z s) * F (orbit z s)
  unfold D pairDensity
  rw [density_eq hl J r t h]; ring

theorem monotone_pair (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (ht : ∀ i, t i ≤ r i) (hh : ∀ i, 0 ≤ h i) (i j : I) :
    Pair.G J r l i j ≤ ∫ x, x i * x j ∂gibbsMeasure J h t l := by
  let μ := gibbsMeasure J h t l
  let ν := gibbsMeasure J 0 r l
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure J h t l hl
  have : IsProbabilityMeasure ν := isProbabilityMeasure_gibbsMeasure J 0 r l hl
  have hx := (integrable_pair J h t l hl i j).comp_fst ν
  have hy := (integrable_pair J 0 r l hl i j).comp_snd μ
  have he := positive_tilt hj hl ht hh (F := fun z => z.1 i * z.1 j - z.2 i * z.2 j)
    (hx.sub hy) (fun z => diff_pos z i j)
  change 0 ≤ ∫ z, z.1 i * z.1 j - z.2 i * z.2 j ∂μ.prod ν at he
  rw [integral_sub hx hy,integral_fun_fst (fun x : I → ℝ => x i * x j),
    integral_fun_snd (fun x : I → ℝ => x i * x j),probReal_univ,probReal_univ,
    one_smul,one_smul] at he
  exact sub_nonneg.mp he

theorem nonneg_pair (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) (r : I → ℝ) (i j : I) :
    0 ≤ Pair.G J r l i j := by
  have : IsProbabilityMeasure (gibbsMeasure J 0 r l) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have he := positive_tilt hj hl (r := r) (t := r) (h := 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (F := fun z => z.1 i * z.1 j)
    ((integrable_pair J 0 r l hl i j).comp_fst _) (fun z => .mul (first_pos z i) (first_pos z j))
  rw [integral_fun_fst (fun x : I → ℝ => x i * x j),probReal_univ,one_smul] at he
  exact he

end Ordered.TruePair
end
