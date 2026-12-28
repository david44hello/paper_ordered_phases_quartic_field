-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.

-- Modified to use Mathlib modules directly for a standalone build.

@[expose] public section

open MeasureTheory
open scoped Classical

noncomputable section

namespace LatticeGibbs.Quartic

variable {V : Type} [Fintype V]

def sqSum (x : V → ℝ) : ℝ := ∑ i, x i ^ 2

variable (J : V → V → ℝ) (h r lam : V → ℝ)

def logWeight (x : V → ℝ) : ℝ :=
  (∑ i, (h i * x i - (r i / 2) * x i ^ 2 - lam i * x i ^ 4)) +
    (1 / 2) * ∑ i, ∑ j, J i j * x i * x j

def weight (x : V → ℝ) : ℝ := Real.exp (logWeight J h r lam x)

def partitionFn : ℝ := ∫ x, weight J h r lam x

def gibbsMean (F : (V → ℝ) → ℝ) : ℝ :=
  (∫ x, weight J h r lam x * F x) / partitionFn J h r lam

def pairMean (i j : V) : ℝ :=
  gibbsMean J h r lam (fun x => x i * x j)

theorem weight_pos (x : V → ℝ) : 0 < weight J h r lam x :=
  Real.exp_pos _

theorem continuous_logWeight : Continuous (logWeight J h r lam) := by
  unfold logWeight
  fun_prop

theorem continuous_weight : Continuous (weight J h r lam) :=
  (continuous_logWeight J h r lam).rexp

theorem quartic_bound (a l t : ℝ) (hl : 0 < l) :
    a * t ^ 2 - l * t ^ 4 ≤ a ^ 2 / (4 * l) := by
  rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hl)]
  linear_combination sq_nonneg (a - 2 * l * t ^ 2)

theorem interaction_le (x : V → ℝ) :
    (1 / 2) * (∑ i, ∑ j, J i j * x i * x j) ≤
      ∑ i, (∑ j, (J i j ^ 2 / 4 + 1 / 4)) * x i ^ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, (J i j ^ 2 / 4 * x i ^ 2 + (1 / 4) * x j ^ 2) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      linear_combination (1 / 4) * sq_nonneg (J i j * x i - x j)
    _ = ∑ i, (∑ j, (J i j ^ 2 / 4 + 1 / 4)) * x i ^ 2 := by
      simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm

theorem logWeight_le (hlam : ∀ i, 0 < lam i) (a : ℝ) :
    ∃ C : ℝ, ∀ x : V → ℝ, logWeight J h r lam x ≤ C - a * sqSum x := by
  let A (i : V) := 1 - r i / 2 + (∑ j, (J i j ^ 2 / 4 + 1 / 4)) + a
  refine ⟨∑ i, (h i ^ 2 / 4 + A i ^ 2 / (4 * lam i)), fun x => ?_⟩
  unfold logWeight sqSum
  refine (add_le_add le_rfl (interaction_le J x)).trans ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := quartic_bound (A i) (lam i) (x i) (hlam i)
  simp only [A] at hi ⊢
  linear_combination hi + (1 / 4) * sq_nonneg (h i - 2 * x i)

theorem logWeight_le_const_sub_sqSum (hlam : ∀ i, 0 < lam i) :
    ∃ C : ℝ, ∀ x : V → ℝ, logWeight J h r lam x ≤ C - sqSum x := by
  simpa only [one_mul] using logWeight_le J h r lam hlam 1

theorem integral_exp_neg_sqSum_pos :
    0 < ∫ x : V → ℝ, Real.exp (-sqSum x) := by
  let f : V → ℝ → ℝ := fun _ t => Real.exp (-(1 : ℝ) * t ^ 2)
  have hp : 0 < (∫ x : V → ℝ, (∏ i, f i (x i))
      ∂(Measure.pi (fun _ : V => (volume : Measure ℝ)))) := by
    rw [integral_fintype_prod_eq_prod]
    refine Finset.prod_pos fun i _ => ?_
    change 0 < ∫ t : ℝ, Real.exp (-(1 : ℝ) * t ^ 2)
    rw [integral_gaussian]
    positivity
  change 0 < (∫ x : V → ℝ, ∏ i, f i (x i)) at hp
  simpa only [f, ← Real.exp_sum, neg_one_mul, Finset.sum_neg_distrib, sqSum] using hp

theorem integrable_exp_neg_sqSum :
    Integrable (fun x : V → ℝ => Real.exp (-sqSum x)) := by
  by_contra hn
  exact (integral_exp_neg_sqSum_pos (V := V)).ne' (integral_undef hn)

theorem integrable_weight_mul_exp_sqSum (hlam : ∀ i, 0 < lam i) (t : ℝ) :
    Integrable (fun x => weight J h r lam x * Real.exp (t * sqSum x)) := by
  obtain ⟨C, hC⟩ := logWeight_le J h r lam hlam (t + 1)
  refine ((integrable_exp_neg_sqSum (V := V)).const_mul (Real.exp C)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold weight logWeight sqSum
    fun_prop
  · filter_upwards with x
    rw [Real.norm_eq_abs,
      abs_of_pos (mul_pos (weight_pos J h r lam x) (Real.exp_pos _)),
      weight, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linear_combination hC x

theorem integrable_weight (hlam : ∀ i, 0 < lam i) :
    Integrable (weight J h r lam) := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    integrable_weight_mul_exp_sqSum J h r lam hlam 0

theorem partitionFn_pos (hlam : ∀ i, 0 < lam i) :
    0 < partitionFn J h r lam := by
  unfold partitionFn
  refine (integral_pos_iff_support_of_nonneg
    (fun x => (weight_pos J h r lam x).le) (integrable_weight J h r lam hlam)).2 ?_
  have hs : Function.support (weight J h r lam) = Set.univ :=
    Set.eq_univ_of_forall fun x => (weight_pos J h r lam x).ne'
  rw [hs]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

theorem abs_coord_le_exp_sqSum (x : V → ℝ) (i : V) :
    |x i| ≤ Real.exp (sqSum x) := by
  calc
    |x i| ≤ x i ^ 2 + 1 := by
      apply abs_le.mpr
      constructor
      · nlinarith only [sq_nonneg (2 * x i + 1)]
      · nlinarith only [sq_nonneg (2 * x i - 1)]
    _ ≤ sqSum x + 1 := by
      refine add_le_add ?_ le_rfl
      exact Finset.single_le_sum (f := fun j => x j ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    _ ≤ Real.exp (sqSum x) := Real.add_one_le_exp _

theorem integrable_weight_mul_exp_mul_eval (hlam : ∀ i, 0 < lam i)
    (p : MvPolynomial V ℝ) (t : ℝ) :
    Integrable (fun x : V → ℝ =>
      weight J h r lam x * Real.exp (t * sqSum x) * MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on generalizing t with
  | C c =>
    simpa only [MvPolynomial.eval_C] using
      (integrable_weight_mul_exp_sqSum J h r lam hlam t).mul_const c
  | add p q hp hq =>
    simp only [map_add, mul_add]
    exact (hp t).add (hq t)
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, ← mul_assoc]
    have hc : Continuous (fun x : V → ℝ => x i) := continuous_apply i
    refine (hp (t + 1)).mono
      ((hp t).aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards with x
    have hshift :
        weight J h r lam x * Real.exp ((t + 1) * sqSum x) * MvPolynomial.eval x p =
          weight J h r lam x * Real.exp (t * sqSum x) * MvPolynomial.eval x p *
            Real.exp (sqSum x) := by
      rw [add_mul, one_mul, Real.exp_add]
      ring
    rw [hshift, norm_mul _ (x i), norm_mul _ (Real.exp (sqSum x)),
      Real.norm_eq_abs (x i), Real.norm_eq_abs (Real.exp (sqSum x)),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_exp_sqSum x i) (norm_nonneg _)

theorem integrable_weight_mul_eval (hlam : ∀ i, 0 < lam i)
    (p : MvPolynomial V ℝ) :
    Integrable (fun x : V → ℝ => weight J h r lam x * MvPolynomial.eval x p) := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    integrable_weight_mul_exp_mul_eval J h r lam hlam p 0

theorem integrable_weight_mul_abs_eval (hlam : ∀ i, 0 < lam i)
    (p : MvPolynomial V ℝ) :
    Integrable (fun x : V → ℝ => weight J h r lam x * |MvPolynomial.eval x p|) := by
  have hw (x : V → ℝ) : |weight J h r lam x| = weight J h r lam x :=
    abs_of_pos (weight_pos J h r lam x)
  simpa only [abs_mul, hw] using (integrable_weight_mul_eval J h r lam hlam p).abs

def density (x : V → ℝ) : ℝ :=
  (partitionFn J h r lam)⁻¹ * weight J h r lam x

def gibbsMeasure : Measure (V → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (density J h r lam x))

theorem density_pos (hlam : ∀ i, 0 < lam i) (x : V → ℝ) :
    0 < density J h r lam x :=
  mul_pos (inv_pos.mpr (partitionFn_pos J h r lam hlam)) (weight_pos J h r lam x)

theorem continuous_density : Continuous (density J h r lam) := by
  unfold density
  exact continuous_const.mul (continuous_weight J h r lam)

theorem measurable_density :
    Measurable (fun x => ENNReal.ofReal (density J h r lam x)) :=
  (continuous_density J h r lam).measurable.ennreal_ofReal

theorem toReal_density (hlam : ∀ i, 0 < lam i) (x : V → ℝ) :
    (ENNReal.ofReal (density J h r lam x)).toReal =
      (partitionFn J h r lam)⁻¹ * weight J h r lam x :=
  ENNReal.toReal_ofReal (density_pos J h r lam hlam x).le

theorem integrable_density (hlam : ∀ i, 0 < lam i) :
    Integrable (density J h r lam) :=
  (integrable_weight J h r lam hlam).const_mul (partitionFn J h r lam)⁻¹

theorem integral_density (hlam : ∀ i, 0 < lam i) :
    (∫ x, density J h r lam x) = 1 := by
  unfold density
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (partitionFn_pos J h r lam hlam).ne'

theorem isProbabilityMeasure_gibbsMeasure (hlam : ∀ i, 0 < lam i) :
    IsProbabilityMeasure (gibbsMeasure J h r lam) := by
  constructor
  rw [gibbsMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_density J h r lam hlam)
      (ae_of_all _ fun x => (density_pos J h r lam hlam x).le),
    integral_density J h r lam hlam, ENNReal.ofReal_one]

def gibbsLaw (hlam : ∀ i, 0 < lam i) : ProbabilityMeasure (V → ℝ) :=
  ⟨gibbsMeasure J h r lam, isProbabilityMeasure_gibbsMeasure J h r lam hlam⟩

@[simp] theorem coe_gibbsLaw (hlam : ∀ i, 0 < lam i) :
    (gibbsLaw J h r lam hlam : Measure (V → ℝ)) = gibbsMeasure J h r lam :=
  rfl

theorem integral_gibbsMeasure (hlam : ∀ i, 0 < lam i) (F : (V → ℝ) → ℝ) :
    (∫ x, F x ∂gibbsMeasure J h r lam) = gibbsMean J h r lam F := by
  rw [gibbsMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_density J h r lam) (by simp)]
  simp only [toReal_density J h r lam hlam, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, gibbsMean, div_eq_mul_inv, mul_comm]

theorem integrable_gibbsMeasure (hlam : ∀ i, 0 < lam i)
    {F : (V → ℝ) → ℝ}
    (hF : Integrable (fun x => weight J h r lam x * F x)) :
    Integrable F (gibbsMeasure J h r lam) := by
  rw [gibbsMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_density J h r lam) (by simp)]
  simp only [toReal_density J h r lam hlam, smul_eq_mul, mul_assoc]
  exact hF.const_mul (partitionFn J h r lam)⁻¹

theorem integrable_exp_sqSum (hlam : ∀ i, 0 < lam i) (t : ℝ) :
    Integrable (fun x => Real.exp (t * sqSum x)) (gibbsMeasure J h r lam) :=
  integrable_gibbsMeasure J h r lam hlam
    (integrable_weight_mul_exp_sqSum J h r lam hlam t)

theorem integrable_eval (hlam : ∀ i, 0 < lam i) (p : MvPolynomial V ℝ) :
    Integrable (fun x : V → ℝ => MvPolynomial.eval x p) (gibbsMeasure J h r lam) :=
  integrable_gibbsMeasure J h r lam hlam
    (integrable_weight_mul_eval J h r lam hlam p)

theorem integrable_abs_eval (hlam : ∀ i, 0 < lam i) (p : MvPolynomial V ℝ) :
    Integrable (fun x : V → ℝ => |MvPolynomial.eval x p|) (gibbsMeasure J h r lam) :=
  (integrable_eval J h r lam hlam p).abs

theorem integrable_abs_monomial (hlam : ∀ i, 0 < lam i) (n : V → ℕ) :
    Integrable (fun x : V → ℝ => |∏ i, x i ^ n i|) (gibbsMeasure J h r lam) := by
  simpa only [map_prod, map_pow, MvPolynomial.eval_X] using
    integrable_abs_eval J h r lam hlam (∏ i : V, MvPolynomial.X i ^ n i)

theorem integrable_coordProd (hlam : ∀ i, 0 < lam i)
    {ι : Type*} (s : Finset ι) (z : ι → V) :
    Integrable (fun x : V → ℝ => ∏ k ∈ s, x (z k)) (gibbsMeasure J h r lam) := by
  simpa only [map_prod, MvPolynomial.eval_X] using
    integrable_eval J h r lam hlam (∏ k ∈ s, MvPolynomial.X (z k))

theorem integrable_abs_coordProd (hlam : ∀ i, 0 < lam i)
    {ι : Type*} (s : Finset ι) (z : ι → V) :
    Integrable (fun x : V → ℝ => |∏ k ∈ s, x (z k)|) (gibbsMeasure J h r lam) :=
  (integrable_coordProd J h r lam hlam s z).abs

theorem integrable_pair (hlam : ∀ i, 0 < lam i) (i j : V) :
    Integrable (fun x : V → ℝ => x i * x j) (gibbsMeasure J h r lam) := by
  have hmul : (fun x : V → ℝ => x i * x j) =
      (fun x => MvPolynomial.eval x (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial V ℝ)) := by
    funext x
    rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
  rw [hmul]
  exact integrable_eval J h r lam hlam _

theorem pairMean_eq (i j : V) :
    pairMean J h r lam i j =
      (∫ x, weight J h r lam x * (x i * x j)) / partitionFn J h r lam :=
  rfl

theorem pairMean_eq_integral (hlam : ∀ i, 0 < lam i) (i j : V) :
    pairMean J h r lam i j =
      ∫ x : V → ℝ, x i * x j ∂(gibbsLaw J h r lam hlam : Measure (V → ℝ)) :=
  (integral_gibbsMeasure J h r lam hlam (fun x => x i * x j)).symm

theorem pairMean_comm (i j : V) :
    pairMean J h r lam i j = pairMean J h r lam j i := by
  unfold pairMean
  congr 1
  funext x
  exact mul_comm _ _

theorem integral_comp_perm (e : Equiv.Perm V) (F : (V → ℝ) → ℝ) :
    (∫ x : V → ℝ, F (fun i => x (e i))) = ∫ x, F x := by
  let L : (V → ℝ) →L[ℝ] (V → ℝ) :=
    { toFun := fun x i => x (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_pi fun i => continuous_apply (e i) }
  have hi : Function.Injective L := by
    intro x y hxy
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun hxy j
  have hs : Function.Surjective L := by
    intro y
    refine ⟨fun i => y (e.symm i), ?_⟩
    funext i
    change y (e.symm (e i)) = y i
    rw [Equiv.symm_apply_apply]
  have hchange (G : (V → ℝ) → ℝ) :
      (∫ y, G y) = |L.det| * (∫ x, G (L x)) := by
    have hd : ∀ x ∈ (Set.univ : Set (V → ℝ)),
        HasFDerivWithinAt L L Set.univ x :=
      fun _ _ => L.hasFDerivAt.hasFDerivWithinAt
    have hinj : Set.InjOn L Set.univ := hi.injOn
    have hu : MeasurableSet (Set.univ : Set (V → ℝ)) := MeasurableSet.univ
    have himage : (∫ y in L '' Set.univ, G y) =
        ∫ x in Set.univ, |L.det| • G (L x) := by
      apply integral_image_eq_integral_abs_det_fderiv_smul (f' := fun _ => L) <;>
        assumption
    simpa only [Set.image_univ, hs.range_eq, setIntegral_univ, smul_eq_mul,
      integral_const_mul] using himage
  have hsq (x : V → ℝ) : sqSum (L x) = sqSum x :=
    Equiv.sum_comp e (fun i => x i ^ 2)
  have hdet : |L.det| = 1 := by
    have hg := hchange (fun x => Real.exp (-sqSum x))
    simp only [hsq] at hg
    apply mul_right_cancel₀ (integral_exp_neg_sqSum_pos (V := V)).ne'
    rw [one_mul]
    exact hg.symm
  have hf := hchange F
  rw [hdet, one_mul] at hf
  exact hf.symm

theorem logWeight_perm (e : Equiv.Perm V)
    (hJ : ∀ i j, J (e i) (e j) = J i j)
    (hh : ∀ i, h (e i) = h i)
    (hr : ∀ i, r (e i) = r i)
    (hl : ∀ i, lam (e i) = lam i)
    (x : V → ℝ) :
    logWeight J h r lam (fun i => x (e i)) = logWeight J h r lam x := by
  unfold logWeight
  congr 1
  · simpa only [hh, hr, hl] using
      Equiv.sum_comp e (fun i => h i * x i - (r i / 2) * x i ^ 2 - lam i * x i ^ 4)
  · congr 1
    refine Eq.trans ?_ (Equiv.sum_comp e (fun i => ∑ j, J i j * x i * x j))
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [hJ] using
      Equiv.sum_comp e (fun j => J (e i) j * x (e i) * x j)

theorem weight_perm (e : Equiv.Perm V)
    (hJ : ∀ i j, J (e i) (e j) = J i j)
    (hh : ∀ i, h (e i) = h i)
    (hr : ∀ i, r (e i) = r i)
    (hl : ∀ i, lam (e i) = lam i)
    (x : V → ℝ) :
    weight J h r lam (fun i => x (e i)) = weight J h r lam x :=
  congrArg Real.exp (logWeight_perm J h r lam e hJ hh hr hl x)

theorem gibbsMean_perm (e : Equiv.Perm V)
    (hJ : ∀ i j, J (e i) (e j) = J i j)
    (hh : ∀ i, h (e i) = h i)
    (hr : ∀ i, r (e i) = r i)
    (hl : ∀ i, lam (e i) = lam i)
    (F : (V → ℝ) → ℝ) :
    gibbsMean J h r lam (fun x => F (fun i => x (e i))) =
      gibbsMean J h r lam F := by
  unfold gibbsMean
  refine congrArg (fun z : ℝ => z / partitionFn J h r lam) ?_
  refine Eq.trans ?_ (integral_comp_perm e (fun x => weight J h r lam x * F x))
  apply integral_congr_ae
  filter_upwards with x
  rw [weight_perm J h r lam e hJ hh hr hl x]

theorem integral_gibbsMeasure_perm (hlam : ∀ i, 0 < lam i) (e : Equiv.Perm V)
    (hJ : ∀ i j, J (e i) (e j) = J i j)
    (hh : ∀ i, h (e i) = h i)
    (hr : ∀ i, r (e i) = r i)
    (hl : ∀ i, lam (e i) = lam i)
    (F : (V → ℝ) → ℝ) :
    (∫ x : V → ℝ, F (fun i => x (e i)) ∂gibbsMeasure J h r lam) =
      ∫ x, F x ∂gibbsMeasure J h r lam := by
  rw [integral_gibbsMeasure J h r lam hlam, integral_gibbsMeasure J h r lam hlam]
  exact gibbsMean_perm J h r lam e hJ hh hr hl F

theorem pairMean_perm (e : Equiv.Perm V)
    (hJ : ∀ i j, J (e i) (e j) = J i j)
    (hh : ∀ i, h (e i) = h i)
    (hr : ∀ i, r (e i) = r i)
    (hl : ∀ i, lam (e i) = lam i)
    (i j : V) :
    pairMean J h r lam (e i) (e j) = pairMean J h r lam i j :=
  gibbsMean_perm J h r lam e hJ hh hr hl (fun x => x i * x j)

end LatticeGibbs.Quartic

end
