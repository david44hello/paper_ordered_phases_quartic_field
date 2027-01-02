-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop

/-! Section 22. Scalar tools for the chaos isometry: the polarization
formula, uniqueness of a power series, and the coefficients of the
Wick exponential exp(ty - t²β/2). -/
@[expose] public section
noncomputable section
open Filter Finset
open scoped Topology
namespace Ordered.RingLoop.Wiener

/-- The sign of a subset, given by its indicator. -/
def sign {m : ℕ} (ε : Fin m → Fin 2) : ℂ := ∏ j, (-1:ℂ)^(1 - (ε j).val)

/-- Symmetrized products are combinations of pure powers. -/
theorem polarize {m : ℕ} (a : Fin m → Fin m → ℂ) :
    ∑ ε : Fin m → Fin 2, sign ε * ∏ i, ∑ j, ((ε j).val : ℂ) * a j i =
      ∑ σ : Equiv.Perm (Fin m), ∏ i, a (σ i) i := by
  classical
  have h (g : Fin m → Fin m) :
      ∑ ε : Fin m → Fin 2, sign ε * ∏ i, ((ε (g i)).val : ℂ) =
        if Function.Surjective g then 1 else 0 := by
    have hp (ε : Fin m → Fin 2) : sign ε * ∏ i, ((ε (g i)).val : ℂ) =
        ∏ j, ((-1:ℂ)^(1 - (ε j).val) * ((ε j).val : ℂ)^(#{i | g i = j})) := by
      rw [prod_mul_distrib,sign]
      congr 1
      rw [← prod_fiberwise_of_maps_to' (g := g) (t := univ) (fun i _ => mem_univ _)
        (fun j => ((ε j).val : ℂ))]
      exact prod_congr rfl fun j _ => by rw [prod_const]
    simp_rw [hp]
    rw [← Fintype.prod_sum (fun j (x : Fin 2) => (-1:ℂ)^(1 - x.val) * (x.val : ℂ)^(#{i | g i = j}))]
    simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,one_pow,
      Nat.sub_zero,Nat.sub_self,pow_one,pow_zero,mul_one]
    split_ifs with hs
    · refine prod_eq_one fun j _ => ?_
      obtain ⟨i,hi⟩ := hs j
      have hn : #{i | g i = j} ≠ 0 := card_ne_zero_of_mem (mem_filter.mpr ⟨mem_univ i,hi⟩)
      rw [zero_pow hn]
      ring
    · obtain ⟨j,hj⟩ := not_forall.mp hs
      refine prod_eq_zero (mem_univ j) ?_
      have hn : #{i | g i = j} = 0 := card_eq_zero.mpr
        (filter_eq_empty_iff.mpr fun i _ hi => hj ⟨i,hi⟩)
      rw [hn]
      norm_num
  have hl (ε : Fin m → Fin 2) : sign ε * ∏ i, ∑ j, ((ε j).val : ℂ) * a j i =
      ∑ g : Fin m → Fin m, (∏ i, a (g i) i) * (sign ε * ∏ i, ((ε (g i)).val : ℂ)) := by
    rw [Fintype.prod_sum (fun i j => ((ε j).val : ℂ) * a j i),mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [prod_mul_distrib]
    ring
  simp_rw [hl]
  rw [sum_comm]
  simp_rw [← mul_sum,h]
  symm
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m))
    DFunLike.coe_injective _ _ ?_ ?_
  · intro g hg
    rw [ite_eq_right,mul_zero]
    intro hs
    exact hg ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hs),rfl⟩
  · intro σ
    rw [ite_eq_left σ.surjective,mul_one]

/-- A sequence of real parameters decreasing to zero. -/
def node (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

theorem node_pos (j : ℕ) : 0 < node j := by unfold node; positivity

theorem node_le (j : ℕ) : node j ≤ 1 := by
  unfold node
  rw [div_le_iff₀ (by positivity)]
  simp

theorem node_norm (j : ℕ) : ‖(node j : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (node_pos j)]
  exact node_le j

theorem node_ne (j : ℕ) : (node j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (node_pos j).ne'

theorem node_tendsto : Tendsto (fun j => (node j : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Complex.ofReal_zero] at h
  exact h

theorem term_norm (c : ℕ → ℂ) (j m k : ℕ) :
    ‖c m * (node j : ℂ)^k‖ ≤ ‖c m‖ := by
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (node_norm j))

theorem coefficients_zero {c : ℕ → ℂ} (hc : Summable fun m => ‖c m‖)
    (h : ∀ j : ℕ, ∑' m, c m * (node j : ℂ)^m = 0) (m : ℕ) : c m = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hz (j : ℕ) : ∑' i, c (i+m) * (node j : ℂ)^i = 0 := by
      have hs : Summable (fun i => c i * (node j : ℂ)^i) :=
        Summable.of_norm_bounded hc (fun i => term_norm c j i i)
      have he := hs.sum_add_tsum_nat_add m
      rw [h j,sum_eq_zero (fun i hi => by rw [ih i (mem_range.mp hi),zero_mul]),zero_add] at he
      have hp : ∑' i, c (i+m) * (node j : ℂ)^(i+m) =
          (∑' i, c (i+m) * (node j : ℂ)^i) * (node j : ℂ)^m := by
        rw [← tsum_mul_right]
        exact tsum_congr fun i => by rw [pow_add,mul_assoc]
      rw [hp] at he
      exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (node_ne j))
    have ht : Tendsto (fun j => ∑' i, c (i+m) * (node j : ℂ)^i) atTop
        (𝓝 (∑' i, c (i+m) * (0:ℂ)^i)) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun i => ‖c (i+m)‖)
        ((summable_nat_add_iff m).mpr hc) (fun i => ?_) ?_
      · exact (node_tendsto.pow i).const_mul _
      · exact Eventually.of_forall fun j i => term_norm c j (i+m) i
    simp_rw [hz] at ht
    rw [tsum_eq_single 0 (fun i hi => by rw [zero_pow hi,mul_zero]),pow_zero,mul_one,
      zero_add] at ht
    exact (tendsto_nhds_unique ht tendsto_const_nhds)

theorem coefficients_eq {a b : ℕ → ℂ} (ha : Summable fun m => ‖a m‖)
    (hb : Summable fun m => ‖b m‖)
    (h : ∀ j : ℕ, ∑' m, a m * (node j : ℂ)^m = ∑' m, b m * (node j : ℂ)^m) (m : ℕ) :
    a m = b m := by
  refine sub_eq_zero.mp (coefficients_zero (c := fun m => a m - b m)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_sub_le _ _) (ha.add hb))
    (fun j => ?_) m)
  simp_rw [sub_mul]
  rw [Summable.tsum_sub (Summable.of_norm_bounded ha fun i => term_norm a j i i)
    (Summable.of_norm_bounded hb fun i => term_norm b j i i),h j,sub_self]

def quadratic (β : ℂ) (j : ℕ) : ℂ := if Even j then (-β/2)^(j/2) / (Nat.factorial (j/2) : ℂ) else 0

/-- The Wick power divided by m!, as a polynomial in y. -/
def wickCoeff (β : ℂ) (m : ℕ) (y : ℂ) : ℂ :=
  ∑ p ∈ antidiagonal m, (y^p.1 / (Nat.factorial p.1 : ℂ)) * quadratic β p.2

theorem exp_norm (y : ℂ) : Summable (fun m : ℕ => ‖y^m / (Nat.factorial m : ℂ)‖) := by
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  exact Real.summable_pow_div_factorial _

theorem exp_series (y : ℂ) : ∑' m : ℕ, y^m / (Nat.factorial m : ℂ) = Complex.exp y := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp y).tsum_eq

theorem double_injective : Function.Injective (fun k : ℕ => 2*k) := fun i j h => by
  simpa using h

theorem quadratic_double (β : ℂ) (k : ℕ) : quadratic β (2*k) = (-β/2)^k / (Nat.factorial k : ℂ) := by
  rw [quadratic,ite_eq_left (even_two_mul k),Nat.mul_div_cancel_left _ (by norm_num)]

theorem quadratic_off (β : ℂ) (j : ℕ) (h : j ∉ Set.range (fun k : ℕ => 2*k)) :
    quadratic β j = 0 := by
  rw [quadratic,ite_eq_right]
  rintro ⟨k,hk⟩
  exact h ⟨k,by dsimp only; omega⟩

theorem quadratic_norm (β : ℂ) : Summable (fun j => ‖quadratic β j‖) := by
  rw [← double_injective.summable_iff (fun j hj => by rw [quadratic_off β j hj,norm_zero])]
  change Summable fun k => ‖quadratic β (2*k)‖
  simp_rw [quadratic_double]
  exact exp_norm _

theorem quadratic_series (β : ℂ) : ∑' j, quadratic β j = Complex.exp (-β/2) := by
  rw [← double_injective.tsum_eq (fun j hj => by
    by_contra h
    exact hj (quadratic_off β j h))]
  simp_rw [quadratic_double]
  exact exp_series _

theorem wickCoeff_norm (β y : ℂ) : Summable (fun m => ‖wickCoeff β m y‖) :=
  summable_norm_sum_mul_antidiagonal_of_summable_norm
    (f := fun m => y^m / (Nat.factorial m : ℂ)) (g := quadratic β) (exp_norm y) (quadratic_norm β)

theorem wickCoeff_series (β y : ℂ) : ∑' m, wickCoeff β m y = Complex.exp (y - β/2) := by
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun m => y^m / (Nat.factorial m : ℂ)) (g := quadratic β) (exp_norm y) (quadratic_norm β)
  rw [exp_series,quadratic_series,← Complex.exp_add] at h
  refine Eq.trans h.symm ?_
  congr 1
  ring

theorem quadratic_scale (β t : ℂ) (j : ℕ) : quadratic (t^2*β) j = t^j * quadratic β j := by
  by_cases h : Even j
  · obtain ⟨k,hk⟩ := h
    have he : j = 2*k := by omega
    subst he
    rw [quadratic_double,quadratic_double,pow_mul,show -(t^2*β)/2 = t^2*(-β/2) by ring,mul_pow]
    ring
  · simp [quadratic,h]

theorem wickCoeff_scale (β y t : ℂ) (m : ℕ) :
    wickCoeff (t^2*β) m (t*y) = wickCoeff β m y * t^m := by
  rw [wickCoeff,wickCoeff,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [quadratic_scale,mul_pow,← mem_antidiagonal.mp hp,pow_add]
  ring

theorem wickCoeff_one (β y : ℂ) : wickCoeff β 1 y = y := by
  have h : antidiagonal 1 = {(0,1),(1,0)} := rfl
  rw [wickCoeff,h,sum_pair (by decide)]
  simp [quadratic]

theorem wickCoeff_mem {Ω : Type} (A : Subalgebra ℂ (Ω → ℂ)) {Y : Ω → ℂ} (hY : Y ∈ A)
    (β : ℂ) (m : ℕ) : (fun ω => wickCoeff β m (Y ω)) ∈ A := by
  have he : (fun ω => wickCoeff β m (Y ω)) =
      ∑ p ∈ antidiagonal m, (quadratic β p.2 / (Nat.factorial p.1 : ℂ)) • Y^p.1 := by
    funext ω
    rw [Finset.sum_apply,wickCoeff]
    refine sum_congr rfl fun p _ => ?_
    simp only [Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
    ring
  rw [he]
  exact Subalgebra.sum_mem _ fun p _ => A.smul_mem (A.pow_mem hY _) _

theorem wickCoeff_continuous (m : ℕ) : Continuous (fun p : ℂ × ℂ => wickCoeff p.1 m p.2) := by
  unfold wickCoeff quadratic
  refine continuous_finsetSum _ fun p _ => ?_
  split_ifs <;> fun_prop

/-- Reading off the coefficients of exp(ty - t²β/2). -/
theorem wick_unique {a : ℕ → ℂ} {β y : ℂ} (ha : Summable fun m => ‖a m‖)
    (h : ∀ j : ℕ, ∑' m, a m * (node j : ℂ)^m =
      Complex.exp ((node j : ℂ)*y - (node j : ℂ)^2*β/2)) (m : ℕ) :
    a m = wickCoeff β m y := by
  refine coefficients_eq ha (wickCoeff_norm β y) (fun j => ?_) m
  rw [h j]
  simp_rw [← wickCoeff_scale]
  exact (wickCoeff_series _ _).symm

end Ordered.RingLoop.Wiener
end
