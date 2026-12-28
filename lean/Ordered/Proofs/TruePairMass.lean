-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairLebowitz
public import Ordered.Proofs.BulkIBP

/-! Uniform mass interpolation. The Lebowitz bound controls the derivative
of the *uncentered* pair along the zero-field family. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Interpolate

variable {I : Type} [Fintype I] (J : I → I → ℝ) (r l w : I → ℝ)

def coeff (r w : I → ℝ) (s : ℝ) (i : I) := r i - s * w i
def W (s : ℝ) := weight J 0 (coeff r w s) l
def moment (w x : I → ℝ) := ∑ i, (w i / 2) * (x i * x i)
def integral (f : (I → ℝ) → ℝ) (s : ℝ) := ∫ x, W J r l w s x * f x

lemma rearrange (s : ℝ) (x : I → ℝ) :
    W J r l w s x = Real.exp (s * moment w x + logWeight J 0 r l x) := by
  rw [W,weight,logWeight,logWeight,moment,← add_assoc]
  apply congrArg Real.exp
  rw [add_left_inj,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coeff,Pi.zero_apply]; ring

lemma W_deriv (s : ℝ) (x : I → ℝ) :
    HasDerivAt (fun t => W J r l w t x) (W J r l w s x * moment w x) s := by
  simp_rw [rearrange]
  simpa using (((hasDerivAt_id' s).mul_const (moment w x)).add_const (logWeight J 0 r l x)).exp

lemma W_between (s : ℝ) (x : I → ℝ) {t : ℝ} (ht : t ∈ Ioo (s-1) (s+1)) :
    W J r l w t x ≤ W J r l w (s-1) x + W J r l w (s+1) x := by
  simp_rw [rearrange]
  rcases le_total (moment w x) 0 with hu | hu
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonpos_right ht.1.le hu) le_rfl)) (Real.exp_pos _).le
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_right ht.2.le hu) le_rfl))

lemma int_deriv (f : (I → ℝ) → ℝ) (hc : Continuous f)
    (hi : ∀ t, Integrable (fun x => W J r l w t x * f x))
    (hj : ∀ t j, Integrable (fun x => W J r l w t x * (x j * x j * f x))) (s : ℝ) :
    HasDerivAt (integral J r l w f)
      (∑ j, (w j/2) * integral J r l w (fun x => x j * x j * f x) s) s := by
  let d (t : ℝ) (x : I → ℝ) := W J r l w t x * (moment w x * f x)
  have he (t x) : d t x = ∑ j, (w j/2) * (W J r l w t x * (x j * x j * f x)) := by
    simp only [d,moment,Finset.sum_mul,Finset.mul_sum]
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
  have hsum : (∫ x, d s x) = ∑ j, (w j/2) * integral J r l w (fun x => x j * x j * f x) s := by
    rw [funext (he s),integral_finsetSum _ (fun j _ => (hj s j).const_mul (w j/2))]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  rw [← hsum]
  exact h.2


lemma to_volume (hl : ∀ i, 0 < l i) (s : ℝ) {f : (I → ℝ) → ℝ}
    (hi : Integrable f (gibbsMeasure J 0 (coeff r w s) l)) :
    Integrable (fun x => W J r l w s x * f x) := by
  have hs := Pair.times_density J (coeff r w s) l hl hi
  have h := hs.const_mul (partitionFn J 0 (coeff r w s) l)
  simpa only [density,← mul_assoc,mul_inv_cancel₀ (partitionFn_pos J 0 (coeff r w s) l hl).ne',
    one_mul] using! h

def pair (s : ℝ) := Pair.G J (coeff r w s) l

def rate (s : ℝ) (i j : I) := ∑ k, (w k/2) *
  (Lebowitz.fourth J (coeff r w s) l i j k - pair J r l w s i j * pair J r l w s k k)

theorem derivative (hl : ∀ i, 0 < l i) (i j : I) (s : ℝ) :
    HasDerivAt (fun t => pair J r l w t i j) (rate J r l w s i j) s := by
  let Z := fun t => partitionFn J 0 (coeff r w t) l
  let F := fun i j t => integral J r l w (fun x => x i * x j) t
  let G := fun k => integral J r l w (fun x => x k * x k * (x i * x j)) s
  have hz (t : ℝ) : Z t ≠ 0 := (partitionFn_pos _ _ _ _ hl).ne'
  have hi (i j t) := to_volume J r l w hl t (integrable_pair J 0 (coeff r w t) l hl i j)
  have hZ : HasDerivAt Z (∑ k, (w k/2) * F k k s) s := by
    have he := int_deriv J r l w (fun _ => 1) continuous_const
      (fun t => by simpa only [W,mul_one] using integrable_weight J 0 (coeff r w t) l hl)
      (fun t k => by simpa only [mul_one] using hi k k t) s
    have heq : integral J r l w (fun _ => 1) = Z := by
      funext t; simp only [integral,mul_one]; rfl
    rw [heq] at he
    simp only [mul_one] at he
    exact he
  have hF : HasDerivAt (F i j) (∑ k, (w k/2) * G k) s := by
    refine int_deriv J r l w (fun x => x i * x j) (by fun_prop) (hi i j) ?_ s
    intro t k
    rw [show (fun x : I → ℝ => W J r l w t x * (x k * x k * (x i * x j))) =
      (fun x => W J r l w t x * (x i * x j * (x k * x k))) by funext x; ring]
    exact to_volume J r l w hl t (Lebowitz.int4 J (coeff r w t) l hl i j k)
  have hm (t) (u v : I) : pair J r l w t u v = F u v t / Z t :=
    integral_gibbsMeasure J 0 (coeff r w t) l hl (fun x => x u * x v)
  have he (k : I) : Lebowitz.fourth J (coeff r w s) l i j k = G k / Z s := by
    rw [Lebowitz.fourth,integral_gibbsMeasure J 0 (coeff r w s) l hl]
    rw [show (fun x : I → ℝ => x i*x j*(x k*x k)) = (fun x => x k*x k*(x i*x j)) by funext x; ring]
    rfl
  have hs : rate J r l w s i j =
      ((∑ k, (w k/2) * G k) * Z s - F i j s * (∑ k, (w k/2) * F k k s)) / Z s ^ 2 := by
    simp only [rate,he,hm,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hz s]
  simp_rw [hm,hs]
  exact hF.div hZ (hz s)

theorem rate_le (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (hw : ∀ k, 0 ≤ w k) (i j : I) (s : ℝ) :
    rate J r l w s i j ≤ ∑ k, w k * pair J r l w s i k * pair J r l w s j k := by
  refine Finset.sum_le_sum fun k _ => ?_
  exact (mul_le_mul_of_nonneg_left (Lebowitz.fourth_le J (coeff r w s) l hj hl i j k)
    (div_nonneg (hw k) (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by unfold pair; ring)

end Interpolate
end Ordered.TruePair
end
