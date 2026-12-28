-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairConcavity
public import Ordered.Proofs.TruePairModel

/-! The field derivative, and the row estimate for connected correlations.
Differentiate the finite Gibbs integrals between two fixed tilts. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Field
variable {I : Type} [Fintype I] (J : I → I → ℝ) (r l w : I → ℝ)

def field (w : I → ℝ) (s : ℝ) (i : I) := w i * s
def W (s : ℝ) := weight J (field w s) r l
def integral (f : (I → ℝ) → ℝ) (s : ℝ) := ∫ x, W J r l w s x * f x

lemma rearrange (s : ℝ) (x : I → ℝ) :
    W J r l w s x = Real.exp (s * row w x + logWeight J 0 r l x) := by
  rw [W,weight,logWeight,logWeight,row,← add_assoc]
  apply congrArg Real.exp
  rw [add_left_inj,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [field,Pi.zero_apply]; ring

lemma W_deriv (s : ℝ) (x : I → ℝ) :
    HasDerivAt (fun t => W J r l w t x) (W J r l w s x * row w x) s := by
  simp_rw [rearrange]
  simpa using (((hasDerivAt_id' s).mul_const (row w x)).add_const (logWeight J 0 r l x)).exp

lemma W_between (s : ℝ) (x : I → ℝ) {t : ℝ} (ht : t ∈ Ioo (s-1) (s+1)) :
    W J r l w t x ≤ W J r l w (s-1) x + W J r l w (s+1) x := by
  simp_rw [rearrange]
  rcases le_total (row w x) 0 with hu | hu
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonpos_right ht.1.le hu) le_rfl)) (Real.exp_pos _).le
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_right ht.2.le hu) le_rfl))

lemma int_deriv (f : (I → ℝ) → ℝ) (hc : Continuous f)
    (hi : ∀ t, Integrable (fun x => W J r l w t x * f x))
    (hj : ∀ t j, Integrable (fun x => W J r l w t x * (x j * f x))) (s : ℝ) :
    HasDerivAt (integral J r l w f)
      (∑ j, w j * integral J r l w (fun x => x j * f x) s) s := by
  let d (t : ℝ) (x : I → ℝ) := W J r l w t x * (row w x * f x)
  have he (t x) : d t x = ∑ j, w j * (W J r l w t x * (x j * f x)) := by
    simp only [d,row,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hd (t) : Integrable (d t) := by
    rw [funext (he t)]
    exact integrable_finsetSum _ fun j _ => (hj t j).const_mul _
  have hm (t) : Continuous (fun x => W J r l w t x * f x) :=
    (continuous_weight _ _ _ _).mul hc
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun t x => W J r l w t x * f x) (F' := d)
    (Ioo_mem_nhds (by linarith : s-1 < s) (by linarith : s < s+1))
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) (hi s)
    (hd s).aestronglyMeasurable (bound := fun x => |d (s-1) x| + |d (s+1) x|)
    (ae_of_all _ fun x t ht => by
      have hp (u) : 0 < W J r l w u x := weight_pos _ _ _ _ _
      simp only [Real.norm_eq_abs,d,abs_mul,abs_of_pos (hp _),← add_mul]
      exact mul_le_mul_of_nonneg_right (W_between J r l w s x ht)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    ((hd _).abs.add (hd _).abs)
    (ae_of_all _ fun x t _ => by
      unfold d
      rw [← mul_assoc]
      exact (W_deriv J r l w t x).mul_const _)
  have hsum : (∫ x, d s x) = ∑ j, w j * integral J r l w (fun x => x j * f x) s := by
    rw [funext (he s),integral_finsetSum _ (fun j _ => (hj s j).const_mul (w j))]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  rw [← hsum]
  exact h.2

lemma field_integrable (hl : ∀ i, 0 < l i) (s : ℝ) (i : I) :
    Integrable (fun x => W J r l w s x * x i) := by
  simpa [W] using integrable_weight_mul_eval J (field w s) r l hl (MvPolynomial.X i)

lemma pair_integrable (hl : ∀ i, 0 < l i) (s : ℝ) (i j : I) :
    Integrable (fun x => W J r l w s x * (x i * x j)) := by
  have hh := integrable_weight_mul_eval J (field w s) r l hl (MvPolynomial.X i * MvPolynomial.X j)
  have he (x : I → ℝ) :
      MvPolynomial.eval x (MvPolynomial.X i * MvPolynomial.X j) = x i * x j := by
    rw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_X]
  simp_rw [he] at hh
  exact hh

theorem derivative (hl : ∀ i, 0 < l i) (i : I) (s : ℝ) :
    HasDerivAt (fun t => m J r l (field w t) i) (row w (c J r l (field w s) i)) s := by
  let Z := fun t => partitionFn J (field w t) r l
  let F := fun k t => integral J r l w (fun x => x k) t
  let G := fun j => integral J r l w (fun x => x j * x i) s
  have hz (t : ℝ) : Z t ≠ 0 := (partitionFn_pos _ _ _ _ hl).ne'
  have hZ : HasDerivAt Z (∑ k, w k * F k s) s := by
    have he := int_deriv J r l w (fun _ => 1) continuous_const
      (fun t => by simpa only [W,mul_one] using integrable_weight J (field w t) r l hl)
      (fun t j => by simpa only [mul_one] using field_integrable J r l w hl t j) s
    have heq : integral J r l w (fun _ => 1) = Z := by
      funext t; simp only [integral,mul_one]; rfl
    rw [heq] at he
    simp only [mul_one] at he
    exact he
  have hF : HasDerivAt (F i) (∑ j, w j * G j) s :=
    int_deriv J r l w _ (continuous_apply i) (fun t => field_integrable J r l w hl t i)
      (fun t j => pair_integrable J r l w hl t j i) s
  have hm (u) (j : I) : m J r l (field w u) j = F j u / Z u :=
    integral_gibbsMeasure J (field w u) r l hl (fun x => x j)
  have he (j : I) : e J r l (field w s) i j = G j / Z s := by
    rw [e,integral_gibbsMeasure J (field w s) r l hl]
    rw [show (fun x : I → ℝ => x i * x j) = (fun x => x j * x i) by funext x; ring]
    rfl
  have hs : row w (c J r l (field w s) i) =
      ((∑ j, w j * G j) * Z s - F i s * (∑ k, w k * F k s)) / Z s ^ 2 := by
    simp only [row,c,he,hm,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hz s]
  simp_rw [hm,hs]
  exact hF.div hZ (hz s)

/-- GHS in the uniform positive field used for the thermal interpolation.
The factor of site volume is in the row sum. -/
theorem susceptibility (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (hw : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 0 < s) (i : I) :
    row w (c J r l (field w s) i) ≤ m J r l (field w s) i / s := by
  have hzero : m J r l (field w 0) i = 0 := by
    have h := m_neg J r l hl 0 i
    rw [neg_zero] at h
    rw [show field w 0 = 0 by funext j; simp [field]]
    linarith
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (fun t => m J r l (field w t) i)
    (fun t => row w (c J r l (field w t) i)) hs
    (fun t _ => (derivative J r l w hl i t).continuousAt.continuousWithinAt)
    (fun t _ => derivative J r l w hl i t)
  rw [hzero,sub_zero,sub_zero] at h
  refine le_trans ?_ h.le
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (decreasing J r l hj hl (fun k => mul_nonneg (hw k) ht.1.le)
      (fun k => mul_le_mul_of_nonneg_left ht.2.le (hw k)) i j) (hw j)


end Field
end Ordered.TruePair
end
