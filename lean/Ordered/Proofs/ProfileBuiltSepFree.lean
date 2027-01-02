-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame
public import Ordered.Proofs.BulkDiagonal

/-! The Gaussian of given volumes and conductances: its exponent as a Gibbs weight, and the resolvent equation of its covariance by one integration by parts. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open LatticeGibbs.Quartic

variable {k : ℕ} {G : Collars.Grid (Fin k)} {J : Fin k → Fin k → ℝ}

/-- The conductances without the diagonal, which does not enter the kinetic energy. -/
def sepBond (J : Fin k → Fin k → ℝ) (i j : Fin k) : ℝ := if i = j then 0 else J i j
def sepRow (w : Fin k → ℝ) (J : Fin k → Fin k → ℝ) (i : Fin k) : ℝ := w i + ∑ j, sepBond J i j

theorem sepBond_symm (h : Free G J) (i j : Fin k) : sepBond J i j = sepBond J j i := by
  unfold sepBond
  by_cases hij : i = j
  · subst hij; rfl
  · rw [ite_eq_right hij,ite_eq_right (Ne.symm hij),h.symm j i]

theorem sepBond_nonneg (h : Free G J) (i j : Fin k) : 0 ≤ sepBond J i j := by
  unfold sepBond
  split
  · exact le_rfl
  · exact h.nonneg i j

theorem sep_quadratic (h : Free G J) (x : Fin k → ℝ) :
    -quadratic G.w J x = logWeight (sepBond J) 0 (sepRow G.w J) 0 x := by
  have h1 : (∑ i, ∑ j, J i j*(x i - x j)^2) =
      ∑ i, ∑ j, sepBond J i j * (x i^2 + x j^2 - 2*(x i * x j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [sepBond]
    · rw [sepBond,ite_eq_right hij]; ring
  have h2 : (∑ i, ∑ j, sepBond J i j * x j^2) = ∑ i, ∑ j, sepBond J i j * x i^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sepBond_symm h]
  have h3 : (∑ i, ∑ j, sepBond J i j * (x i^2 + x j^2 - 2*(x i * x j))) =
      2 * (∑ i, ∑ j, sepBond J i j * x i^2) - 2 * ∑ i, ∑ j, sepBond J i j * x i * x j := by
    have he (i j) : sepBond J i j * (x i^2+x j^2-2*(x i*x j)) =
        sepBond J i j * x i^2 + sepBond J i j * x j^2 - 2*(sepBond J i j * x i * x j) := by ring
    simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,h2,← Finset.mul_sum]
    ring
  have h4 : (∑ i, sepRow G.w J i * x i^2) =
      (∑ i, G.w i * x i^2) + ∑ i, ∑ j, sepBond J i j * x i^2 := by
    simp only [sepRow,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  have h5 : (∑ i, ((0:Fin k → ℝ) i * x i - sepRow G.w J i/2 * x i^2 -
      (0:Fin k → ℝ) i * x i^4)) = -(∑ i, sepRow G.w J i * x i^2)/2 := by
    rw [neg_div,Finset.sum_div,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  unfold quadratic logWeight
  rw [h1,h3,h5,h4]
  ring

/-- The Gaussian weight. -/
def sepWeight (w : Fin k → ℝ) (J : Fin k → Fin k → ℝ) (x : Fin k → ℝ) : ℝ :=
  Real.exp (-quadratic w J x)

theorem sepWeight_cont (w : Fin k → ℝ) (J : Fin k → Fin k → ℝ) : Continuous (sepWeight w J) := by
  unfold sepWeight quadratic
  fun_prop

theorem sep_integrable (h : Free G J) {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) {K : ℝ}
    (hK : ∀ x, |F x| ≤ K * Real.exp (∑ i, G.w i/4 * x i^2)) :
    Integrable (fun x => sepWeight G.w J x * F x) := by
  have hg : Integrable (fun x : Fin k → ℝ => ∏ i, Real.exp (-(G.w i/4) * x i^2)) := by
    exact Integrable.fintype_prod (μ := fun _ => (volume : Measure ℝ))
      (f := fun i (y : ℝ) => Real.exp (-(G.w i/4) * y^2))
      fun i => integrable_exp_neg_mul_sq (by linarith [h.positive i])
  refine (hg.const_mul K).mono' ((sepWeight_cont _ _).mul hF).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hq : (∑ i, G.w i * x i^2)/2 ≤ quadratic G.w J x := by
    have h0 : 0 ≤ ∑ i, ∑ j, J i j * (x i - x j)^2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (h.nonneg i j) (sq_nonneg _)
    unfold quadratic
    linarith
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,sepWeight,abs_of_pos (Real.exp_pos _),← Real.exp_sum]
  have hs : (∑ i, -(G.w i/4) * x i^2) = -(∑ i, G.w i * x i^2)/4 := by
    rw [neg_div,Finset.sum_div,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs' : (∑ i, G.w i/4 * x i^2) = (∑ i, G.w i * x i^2)/4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK x)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  calc _ ≤ Real.exp (-quadratic G.w J x) * (K * Real.exp (∑ i, G.w i/4 * x i^2)) :=
        mul_le_mul_of_nonneg_left (hK x) (Real.exp_pos _).le
    _ = K * Real.exp (-quadratic G.w J x + ∑ i, G.w i/4 * x i^2) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [hs,hs']; linarith)) hK0

theorem sep_square (h : Free G J) (x : Fin k → ℝ) (a : Fin k) :
    x a^2 ≤ 4/G.w a * Real.exp (∑ i, G.w i/4 * x i^2) ∧
      1 ≤ Real.exp (∑ i, G.w i/4 * x i^2) := by
  have hw := h.positive a
  have hn : ∀ i ∈ Finset.univ, 0 ≤ G.w i/4 * x i^2 := fun i _ =>
    mul_nonneg (by linarith [h.positive i]) (sq_nonneg _)
  have h1 := Finset.single_le_sum hn (Finset.mem_univ a)
  have h2 := Real.add_one_le_exp (∑ i, G.w i/4 * x i^2)
  refine ⟨?_,Real.one_le_exp (Finset.sum_nonneg hn)⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hw]
  linarith

theorem sep_integrable_pair (h : Free G J) (a b : Fin k) :
    Integrable (fun x => sepWeight G.w J x * (x a * x b)) := by
  refine sep_integrable h (by fun_prop) (K := 4/G.w a + 4/G.w b) fun x => ?_
  have h1 := (sep_square h x a).1
  have h2 := (sep_square h x b).1
  rw [add_mul,abs_le]
  constructor <;> nlinarith [sq_nonneg (x a - x b),sq_nonneg (x a + x b),sq_nonneg (x a),sq_nonneg (x b)]

theorem sep_integrable_one (h : Free G J) (a : Fin k) :
    Integrable (fun x => sepWeight G.w J x * x a) := by
  refine sep_integrable h (by fun_prop) (K := 4/G.w a + 1) fun x => ?_
  obtain ⟨h1,h2⟩ := sep_square h x a
  rw [add_mul,abs_le]
  constructor <;> nlinarith [sq_nonneg (x a - 1),sq_nonneg (x a + 1)]

theorem sep_integrable_weight (h : Free G J) : Integrable (sepWeight G.w J) := by
  have hi := sep_integrable h (F := fun _ => 1) continuous_const (K := 1) fun x => by
    rw [abs_one,one_mul]
    exact Real.one_le_exp (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by linarith [h.positive i]) (sq_nonneg _))
  simpa using hi

/-- The free law against the weight. -/
theorem sep_free (h : Free G J) : ∃ z : ℝ, 0 < z ∧ ∀ F : (Fin k → ℝ) → ℝ,
    (∫ x, F x ∂G.μ) = z * ∫ x, sepWeight G.w J x * F x := by
  obtain ⟨z,hz⟩ := h.density
  have hp := h.prob
  have hm : Measurable (fun x : Fin k → ℝ => ENNReal.ofReal (Real.exp (-quadratic G.w J x))) :=
    (sepWeight_cont G.w J).measurable.ennreal_ofReal
  have hi (F : (Fin k → ℝ) → ℝ) : (∫ x, F x ∂G.μ) = z.toReal * ∫ x, sepWeight G.w J x * F x := by
    rw [hz,integral_smul_measure,integral_withDensity_eq_integral_toReal_smul hm (by simp)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,sepWeight]
  refine ⟨z.toReal,lt_of_le_of_ne ENNReal.toReal_nonneg fun he => ?_,hi⟩
  have h1 := hi (fun _ => 1)
  rw [← he,zero_mul] at h1
  simp at h1

theorem sep_line (h : Free G J) (x : Fin k → ℝ) (a : Fin k) :
    HasLineDerivAt ℝ (sepWeight G.w J)
      (-(sepWeight G.w J x * (sepRow G.w J a * x a - ∑ j, sepBond J a j * x j)))
      x (Bulk.Pair.delta a) := by
  have h1 : HasLineDerivAt ℝ (logWeight (sepBond J) 0 (sepRow G.w J) 0)
      (-(sepRow G.w J a * x a + 4*(0:Fin k → ℝ) a*x a^3) + ∑ j, sepBond J a j * x j)
      x (Bulk.Pair.delta a) :=
    (Bulk.Pair.onsite_deriv (sepRow G.w J) 0 x a).add
      (Bulk.Pair.edge_deriv (sepBond J) (sepBond_symm h) x a)
  have he : sepWeight G.w J = fun y => Real.exp (logWeight (sepBond J) 0 (sepRow G.w J) 0 y) :=
    funext fun y => congrArg Real.exp (sep_quadratic h y)
  rw [he]
  unfold HasLineDerivAt at h1 ⊢
  refine h1.exp.congr_deriv ?_
  simp only [zero_smul,add_zero,Pi.zero_apply]
  ring

/-- The covariance is the resolvent of the conductances. -/
theorem sep_resolvent (h : Free G J) : Bulk.Pair.Resolvent (sepBond J) G.w G.C := by
  intro a i
  obtain ⟨z,hz,hF⟩ := sep_free h
  have hp := h.prob
  have hv : Integrable (fun x => sepWeight G.w J x *
      (sepRow G.w J a * x a - ∑ j, sepBond J a j * x j) * x i) ∧
      (∫ x, sepWeight G.w J x * (sepRow G.w J a * x a - ∑ j, sepBond J a j * x j) * x i) =
      sepRow G.w J a * (∫ x, sepWeight G.w J x * (x a * x i)) -
        ∑ j, sepBond J a j * ∫ x, sepWeight G.w J x * (x j * x i) := by
    have he : (fun x : Fin k → ℝ => sepWeight G.w J x *
        (sepRow G.w J a * x a - ∑ j, sepBond J a j * x j) * x i) = fun x =>
        sepRow G.w J a * (sepWeight G.w J x * (x a * x i)) -
          ∑ j, sepBond J a j * (sepWeight G.w J x * (x j * x i)) := by
      funext x
      rw [mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have i1 := (sep_integrable_pair h a i).const_mul (sepRow G.w J a)
    have i2 : Integrable (fun x : Fin k → ℝ => ∑ j, sepBond J a j * (sepWeight G.w J x * (x j * x i))) :=
      integrable_finsetSum _ fun j _ => (sep_integrable_pair h j i).const_mul _
    rw [he]
    refine ⟨i1.sub i2,?_⟩
    rw [integral_sub i1 i2,integral_const_mul,
      integral_finsetSum _ fun j _ => (sep_integrable_pair h j i).const_mul _]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => integral_const_mul _ _)
  have hpart := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure (Fin k → ℝ)))
    (f := sepWeight G.w J)
    (f' := fun x => -(sepWeight G.w J x * (sepRow G.w J a * x a - ∑ j, sepBond J a j * x j)))
    (g := fun x => x i) (g' := fun _ => Bulk.Pair.delta a i) (v := Bulk.Pair.delta a)
    (hv.1.neg.congr (ae_of_all _ fun x => (neg_mul _ _).symm))
    ((sep_integrable_weight h).mul_const (Bulk.Pair.delta a i)) (sep_integrable_one h i)
    (fun x _ => sep_line h x a) (fun x _ => Bulk.Pair.coordinate x a i)
  change (∫ x, sepWeight G.w J x * Bulk.Pair.delta a i) =
    - ∫ x, -(sepWeight G.w J x * (sepRow G.w J a * x a - ∑ j, sepBond J a j * x j)) * x i at hpart
  simp only [neg_mul,integral_neg,neg_neg] at hpart
  rw [hv.2,integral_mul_const] at hpart
  have h1 : z * (∫ x, sepWeight G.w J x) = 1 := by
    have h2 := hF (fun _ => 1)
    simp only [mul_one,integral_const,probReal_univ,one_smul] at h2
    exact h2.symm
  have hc (b : Fin k) : G.C b i = z * ∫ x, sepWeight G.w J x * (x b * x i) := by rw [h.cov,hF]
  change sepRow G.w J a * G.C a i - ∑ j, sepBond J a j * G.C j i = _
  simp only [hc]
  have hs : (∑ j, sepBond J a j * (z * ∫ x, sepWeight G.w J x * (x j * x i))) =
      z * ∑ j, sepBond J a j * ∫ x, sepWeight G.w J x * (x j * x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  calc _ = z * (sepRow G.w J a * (∫ x, sepWeight G.w J x * (x a * x i)) -
        ∑ j, sepBond J a j * ∫ x, sepWeight G.w J x * (x j * x i)) := by ring
    _ = z * ((∫ x, sepWeight G.w J x) * Bulk.Pair.delta a i) := by rw [hpart]
    _ = _ := by rw [← mul_assoc,h1,one_mul]

end Ordered.Profile.Built
end
