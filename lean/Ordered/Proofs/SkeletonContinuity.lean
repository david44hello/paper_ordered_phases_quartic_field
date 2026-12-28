-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonIBP

/-!
# Uniform Gaussian domination on the interpolation including zero

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

variable {ι : Type} [Fintype ι]

def quad (a X : ι → ℝ) := ∑ i, a i * X i ^ 2

theorem gaussian_integrable {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    Integrable (fun X => Real.exp (-quad a X)) := by
  let f := fun i t => Real.exp (-(a i)*t^2)
  have hp : 0 < (∫ X : ι → ℝ, (∏ i, f i (X i))
      ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ)))) := by
    rw [integral_fintype_prod_eq_prod]
    refine Finset.prod_pos fun i _ => ?_
    unfold f
    rw [integral_gaussian]
    have := ha i
    positivity
  change 0 < (∫ X : ι → ℝ, ∏ i, f i (X i)) at hp
  simp only [f,← Real.exp_sum,neg_mul,Finset.sum_neg_distrib] at hp
  by_contra hn
  exact hp.ne' (integral_undef hn)

theorem quad_nonneg {a : ι → ℝ} (ha : ∀ i, 0 < a i) (X : ι → ℝ) :
    0 ≤ quad a X := Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)

theorem coord_bound {a : ι → ℝ} (ha : ∀ i, 0 < a i) (X : ι → ℝ) (i : ι) :
    |X i| ≤ Real.exp (quad a X + (4*a i)⁻¹) := by
  have h₁ : |X i| ≤ a i * X i^2 + (4*a i)⁻¹ := by
    have hp := ha i
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*a i)).mp
    rw [mul_add, mul_inv_cancel₀ (by positivity)]
    rw [← sq_abs (X i)]
    linarith only [sq_nonneg (2*a i*|X i|-1)]
  have h₂ : a i * X i^2 ≤ quad a X :=
    Finset.single_le_sum (f := fun j => a j * X j ^ 2)
      (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (Finset.mem_univ i)
  exact le_trans (by linarith) (Real.add_one_le_exp _)

variable {w : ι → ℝ} {L : ι → ι → ℝ} {r k : ℝ → ι → ℝ}

/-- Uniform fixed-graph coercivity. The constants can depend on the graph.
Five shares of the quadratic bound suffice for all four marked fields
and leave one share to integrate. -/
structure Envelope (w : ι → ℝ) (L : ι → ι → ℝ) (r k : ℝ → ι → ℝ) where
  a : ι → ℝ
  positive : ∀ i, 0 < a i
  c : ℝ
  bound : ∀ t ∈ Icc (0:ℝ) 1, ∀ X, exponent w L (r t) (k t) X ≤ c - 5 * quad a X
  mass : ∀ i, ContinuousOn (fun t => r t i) (Icc 0 1)
  quartic : ∀ i, ContinuousOn (fun t => k t i) (Icc 0 1)

namespace Envelope

variable (P : Envelope w L r k)

def major (d : ℝ) (X : ι → ℝ) := Real.exp (P.c+d) * Real.exp (-quad P.a X)

theorem major_int (d : ℝ) : Integrable (P.major d) :=
  (gaussian_integrable P.positive).const_mul _

theorem bound_mark {f : (ι → ℝ) → ℝ} {d : ℝ}
    (hf : ∀ X, |f X| ≤ Real.exp (4 * quad P.a X + d))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (X : ι → ℝ) :
    ‖weight w L (r t) (k t) X * f X‖ ≤ P.major d X := by
  rw [Real.norm_eq_abs,abs_mul,weight,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (hf X) (Real.exp_pos _).le).trans ?_
  rw [major,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [P.bound t ht X]

theorem mark {f : (ι → ℝ) → ℝ} {d : ℝ} (hc : Continuous f)
    (hf : ∀ X, |f X| ≤ Real.exp (4 * quad P.a X + d)) :
    (∀ t ∈ Icc (0:ℝ) 1, Integrable (fun X => weight w L (r t) (k t) X * f X)) ∧
      ContinuousOn (fun t => ∫ X, weight w L (r t) (k t) X * f X) (Icc 0 1) := by
  have hm (t) : AEStronglyMeasurable (fun X => weight w L (r t) (k t) X * f X) volume := by
    apply Continuous.aestronglyMeasurable
    unfold weight exponent kinetic matAct
    fun_prop
  refine ⟨fun t ht => (P.major_int d).mono' (hm t) (.of_forall (P.bound_mark hf ht)),
    continuousOn_of_dominated (fun t _ => hm t) (fun t ht => .of_forall (P.bound_mark hf ht))
    (P.major_int d) (.of_forall fun X => ?_)⟩
  have hr := P.mass
  have hk := P.quartic
  unfold weight exponent
  fun_prop

include P in
theorem base :
    (∀ t ∈ Icc (0:ℝ) 1, Integrable (weight w L (r t) (k t))) ∧
    ContinuousOn (fun t => Z w L (r t) (k t)) (Icc 0 1) := by
  have h := P.mark (f := fun _ => 1) (d := 0) continuous_const fun X => by
    rw [abs_one,Real.one_le_exp_iff]
    linarith [quad_nonneg P.positive X]
  simpa only [mul_one,Z] using! h

include P in
theorem two (i j : ι) :
    (∀ t ∈ Icc (0:ℝ) 1, Integrable (fun X => weight w L (r t) (k t) X * (X i * X j))) ∧
    ContinuousOn (fun t => ∫ X, weight w L (r t) (k t) X * (X i * X j)) (Icc 0 1) := by
  refine P.mark (d := (4*P.a i)⁻¹ + (4*P.a j)⁻¹) (by fun_prop) (fun X => ?_)
  rw [abs_mul]
  refine (mul_le_mul (coord_bound P.positive X i) (coord_bound P.positive X j)
    (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [quad_nonneg P.positive X]

include P in
theorem regular {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Regular w L (r t) (k t) := by
  refine ⟨P.base.1 t ht,fun i => ?_,fun i j => (P.two i j).1 t ht,fun i j => ?_⟩
  · refine (P.mark (f := fun X => X i) (d := (4*P.a i)⁻¹) (continuous_apply _) ?_).1 t ht
    intro X
    apply (coord_bound P.positive X i).trans
    rw [Real.exp_le_exp]
    linarith [quad_nonneg P.positive X]
  · refine (P.mark (f := fun X => X i^3 * X j)
      (d := 3 * (4*P.a i)⁻¹ + (4*P.a j)⁻¹) (by fun_prop) ?_).1 t ht
    intro X
    rw [abs_mul,abs_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (coord_bound P.positive X i) 3)
      (coord_bound P.positive X j) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.exp_natCast_mul,← Real.exp_add]
    congr 1
    push_cast
    ring

include P in
theorem continuous (i j : ι) :
    ContinuousOn (fun t => pair w L (r t) (k t) i j) (Icc 0 1) :=
  (P.two i j).2.div P.base.2 fun _ ht => (P.regular ht).pos.ne'

end Envelope

def scale (f : ι → ℝ) (t : ℝ) (i : ι) := t*f i

def path (w : ι → ℝ) (C : ι → ι → ℝ) (v : ℝ) (lam d : ι → ℝ) (t : ℝ) :=
  refBareMass w C v (scale lam t) (scale d t)

def family (w : ι → ℝ) (L C : ι → ι → ℝ) (v : ℝ) (lam d : ι → ℝ) (t : ℝ) :=
  pair w L (path w C v lam d t) (scale lam t)

/-- Complete the square in X² before multiplying by t. Thus the constant
does not blow up even as t goes to zero. -/
theorem site_floor {l v a b t : ℝ} (hl : 0 < l) (hb : 0 ≤ b)
    (ht : t ∈ Icc (0:ℝ) 1) (X : ℝ) :
    v/2 * X^2 - a^2/(16*l) ≤ t*l*X^4 + (v+t*a+b)*X^2/2 := by
  have hp : -(a^2/(16*l)) ≤ l*X^4 + a*X^2/2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 16*l by positivity)).mp
    rw [mul_neg,mul_div_cancel₀ _ (by positivity)]
    linarith only [sq_nonneg (4*l*X^2 + a)]
  have hh := mul_le_mul_of_nonneg_left hp ht.1
  linarith only [hh, mul_le_of_le_one_right
    (show 0 ≤ a^2/(16*l) by positivity) ht.2, mul_nonneg hb (sq_nonneg X)]

def envelope {C : ι → ι → ℝ} {v : ℝ} {lam : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hc : ∀ i j, 0 ≤ C i j)
    (hv : 0 < v) (hl : ∀ i, 0 < lam i) (d : ι → ℝ) :
    Envelope w L (path w C v lam d) (scale lam) where
  a i := w i*v/10
  positive i := by have := hw i; positivity
  c := ∑ i, w i*((d i-12*lam i*C i i)^2/(16*lam i))
  mass i := by unfold path refBareMass scale; fun_prop
  quartic i := by unfold scale; fun_prop
  bound t ht X := by
    have he : 0 ≤ kinetic w L X := (Kinetic.nonneg hw hL X).trans_eq (Kinetic.quadratic hL X)
    unfold exponent quad
    have hs (i : ι) :
        w i*(v/2 * X i^2 - (d i-12*lam i*C i i)^2/(16*lam i)) ≤
          w i*(scale lam t i*X i^4+path w C v lam d t i*X i^2/2) := by
      apply mul_le_mul_of_nonneg_left _ (hw i).le
      let b := 96 * scale lam t i * (∑ j, w j * scale lam t j * C i j ^ 3)
      have ht' := ht.1
      have hq (j) := mul_nonneg ht' (hl j).le
      have hb : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num) (hq i))
        (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw j).le (hq j))
          (pow_nonneg (hc i j) _))
      have hi : path w C v lam d t i = v + t*(d i - 12*lam i*C i i) + b := by
        unfold path refBareMass b scale; ring
      rw [hi]
      exact site_floor (hl i) hb ht (X i)
    have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i
    have heq : (∑ i, w i*(v/2 * X i^2 - (d i-12*lam i*C i i)^2/(16*lam i))) =
        5*(∑ i, w i*v/10 * X i^2) - ∑ i, w i*((d i-12*lam i*C i i)^2/(16*lam i)) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith only [he,hi,heq]

end Ordered.Skeleton
