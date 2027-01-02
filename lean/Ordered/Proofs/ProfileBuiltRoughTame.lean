-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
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

/-! Random variables with moments of all orders at a given size. Closure under
sums, averages, conditional expectation, and the Gaussian case. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Ordered.Profile.Built.RoughPath

/-- All moments of f are bounded at size σ, with constants K. -/
def Tame {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) (σ : ℝ) (K : ℕ → ℝ) : Prop :=
  AEStronglyMeasurable f P ∧ ∀ q : ℕ, Integrable (fun x => |f x|^q) P ∧
    (∫ x, |f x|^q ∂P) ≤ K q * σ^q

namespace Tame
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ} {σ τ : ℝ} {K N : ℕ → ℝ}

theorem congr (h : Tame P f σ K) (he : f =ᵐ[P] g) : Tame P g σ K := by
  refine ⟨h.1.congr he,fun q => ?_⟩
  have hq : (fun x => |f x|^q) =ᵐ[P] fun x => |g x|^q := by
    filter_upwards [he] with x hx
    rw [hx]
  exact ⟨(h.2 q).1.congr hq,by rw [← integral_congr_ae hq]; exact (h.2 q).2⟩

theorem mono (h : Tame P f σ K) (hσ : 0 ≤ σ) (hs : σ ≤ τ) (hK : ∀ q, K q ≤ N q)
    (hN : ∀ q, 0 ≤ N q) : Tame P f τ N :=
  ⟨h.1,fun q => ⟨(h.2 q).1,(h.2 q).2.trans (mul_le_mul (hK q) (pow_le_pow_left₀ hσ hs q)
    (by positivity) (hN q))⟩⟩

theorem memLp (h : Tame P f σ K) : MemLp f 2 P :=
  (memLp_two_iff_integrable_sq h.1).mpr (by simpa only [sq_abs] using (h.2 2).1)

theorem of_even [IsProbabilityMeasure P] (hm : AEStronglyMeasurable f P) (hσ : 0 < σ)
    (h : ∀ n : ℕ, Integrable (fun x => f x^(2*2^n)) P ∧
      (∫ x, f x^(2*2^n) ∂P) ≤ K n * (σ^2)^(2^n)) : Tame P f σ (fun q => 1 + K q) := by
  refine ⟨hm,fun q => ?_⟩
  have hq : q ≤ 2*2^q := (Nat.lt_two_pow_self (n := q)).le.trans (by omega)
  have hb (x) : |f x|^q ≤ σ^q * (1 + f x^(2*2^q)/(σ^2)^(2^q)) := by
    have hu : 0 ≤ |f x|/σ := by positivity
    have h₁ : (|f x|/σ)^q ≤ 1 + (|f x|/σ)^(2*2^q) := by
      rcases le_total (|f x|/σ) 1 with hle | hle
      · exact (pow_le_one₀ hu hle).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ hle hq).trans (by linarith)
    rw [div_pow,div_pow,(even_two_mul _).pow_abs,pow_mul σ 2,div_le_iff₀ (by positivity)] at h₁
    linarith
  have hi : Integrable (fun x => σ^q * (1 + f x^(2*2^q)/(σ^2)^(2^q))) P :=
    ((integrable_const _).add ((h q).1.div_const _)).const_mul _
  refine ⟨hi.mono' (hm.norm.pow q) (ae_of_all _ fun x => ?_),?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hb x
  · refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hi
      (ae_of_all _ hb)).trans ?_
    rw [integral_const_mul,integral_add (integrable_const _) ((h q).1.div_const _),integral_const,
      probReal_univ,one_smul,integral_div,mul_comm]
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    exact (h q).2

theorem scale (h : Tame P f σ K) (c : ℝ) : Tame P (fun x => c * f x) (|c| * σ) K := by
  refine ⟨h.1.const_mul c,fun q => ?_⟩
  have he : (fun x => |c * f x|^q) = fun x => |c|^q * |f x|^q := by
    funext x
    rw [abs_mul,mul_pow]
  rw [he]
  refine ⟨(h.2 q).1.const_mul _,?_⟩
  rw [integral_const_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_left (h.2 q).2 (by positivity)).trans_eq (by ring)

theorem add (h : Tame P f σ K) (hg : Tame P g σ N) :
    Tame P (fun x => f x + g x) σ (fun q => 2^q * (K q + N q)) := by
  refine ⟨h.1.add hg.1,fun q => ?_⟩
  have hb (x) : |f x + g x|^q ≤ 2^q * (|f x|^q + |g x|^q) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) q).trans
      ((add_pow_le (abs_nonneg _) (abs_nonneg _) q).trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
  have hi : Integrable (fun x => 2^q * (|f x|^q + |g x|^q)) P := ((h.2 q).1.add (hg.2 q).1).const_mul _
  refine ⟨hi.mono' ((h.1.add hg.1).norm.pow q) (ae_of_all _ fun x => ?_),?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hb x
  · refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hi (ae_of_all _ hb)).trans ?_
    rw [integral_const_mul,integral_add (h.2 q).1 (hg.2 q).1]
    refine (mul_le_mul_of_nonneg_left (add_le_add (h.2 q).2 (hg.2 q).2) (by positivity)).trans_eq
      (by ring)

theorem segment (h : Tame P f σ K) (hg : Tame P g σ N) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    Tame P (fun x => f x + u*(g x - f x)) σ (fun q => K q + N q) := by
  have hm : AEStronglyMeasurable (fun x => f x + u*(g x - f x)) P :=
    h.1.add ((hg.1.sub h.1).const_mul u)
  refine ⟨hm,fun q => ?_⟩
  have hb (x) : |f x + u*(g x - f x)|^q ≤ |f x|^q + |g x|^q := by
    have h₁ : |f x + u*(g x-f x)| ≤ max |f x| |g x| := by
      have he : f x + u*(g x-f x) = (1-u)*f x + u*g x := by ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_nonneg (sub_nonneg.mpr hu.2)]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left |f x| |g x|) (sub_nonneg.mpr hu.2),
        mul_le_mul_of_nonneg_left (le_max_right |f x| |g x|) hu.1]
    refine (pow_le_pow_left₀ (abs_nonneg _) h₁ q).trans ?_
    rcases max_choice |f x| |g x| with he | he <;> rw [he]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  have hi := (h.2 q).1.add (hg.2 q).1
  refine ⟨hi.mono' (hm.norm.pow q) (ae_of_all _ fun x => ?_),?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hb x
  · refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hi (ae_of_all _ hb)).trans ?_
    refine (integral_add (h.2 q).1 (hg.2 q).1).trans_le ?_
    refine (add_le_add (h.2 q).2 (hg.2 q).2).trans_eq (by ring)

theorem average {I : Type} [Fintype I] {f : I → Ω → ℝ} (h : ∀ i, Tame P (f i) σ K)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) {m : ℝ} (hm : 0 < m) (hs : ∑ i, a i = m) :
    Tame P (fun x => ∑ i, a i * f i x) (m*σ) K := by
  have hM : AEStronglyMeasurable (fun x => ∑ i, a i * f i x) P := by
    have := Finset.aestronglyMeasurable_sum (μ := P) Finset.univ fun i _ => (h i).1.const_mul (a i)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp
  refine ⟨hM,fun q => ?_⟩
  have hb (x) : |∑ i, a i * f i x|^q ≤ m^q * ∑ i, a i/m * |f i x|^q := by
    have h₁ : |∑ i, a i * f i x| ≤ m * ∑ i, a i/m * |f i x| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (ha i)]
      field_simp
    refine (pow_le_pow_left₀ (abs_nonneg _) h₁ q).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left (Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ _
      (fun i _ => div_nonneg (ha i) hm.le) ?_ (fun i _ => abs_nonneg _) q) (by positivity)
    rw [← Finset.sum_div,hs,div_self hm.ne']
  have hi : Integrable (fun x => m^q * ∑ i, a i/m * |f i x|^q) P :=
    (integrable_finsetSum _ fun i _ => ((h i).2 q).1.const_mul _).const_mul _
  refine ⟨hi.mono' (hM.norm.pow q) (ae_of_all _ fun x => ?_),?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hb x
  · refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hi (ae_of_all _ hb)).trans ?_
    rw [integral_const_mul,integral_finsetSum _ fun i _ => ((h i).2 q).1.const_mul _]
    simp_rw [integral_const_mul]
    rw [mul_pow,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h i).2 q).2
      (div_nonneg (ha i) hm.le)).trans_eq ?_
    rw [← Finset.sum_mul,← Finset.sum_div,hs,div_self hm.ne',one_mul]


end Tame

theorem Tame.conditional {Ω : Type} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {σ : ℝ} {K : ℕ → ℝ} (h : Tame P f σ K)
    (hm : m ≤ mΩ) : Tame P (P[f | m]) σ K := by
  have hM : AEStronglyMeasurable (P[f | m]) P := (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
  refine ⟨hM,fun q => ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using h.2 0
  have hq₀ : (q:ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have ht : (q:ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top q
  have hr (u : Ω → ℝ) : (fun x => ‖u x‖^(q:ℝ≥0∞).toReal) = fun x => |u x|^q := by
    funext x
    rw [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs]
  have hf : MemLp f q P := (integrable_norm_rpow_iff h.1 hq₀ ht).mp (by rw [hr]; exact (h.2 q).1)
  have hc : MemLp (P[f | m]) q P := hf.condExp (by exact_mod_cast hq)
  have hle : eLpNorm (P[f | m]) q P ≤ eLpNorm f q P :=
    eLpNorm_condExp_le_eLpNorm f (by exact_mod_cast hq)
  rw [hc.eLpNorm_eq_integral_rpow_norm hq₀ ht,hf.eLpNorm_eq_integral_rpow_norm hq₀ ht,hr,hr] at hle
  have hp (u : Ω → ℝ) : 0 ≤ ∫ x, |u x|^q ∂P := integral_nonneg fun _ => by positivity
  have h₁ := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (hp _) _)).mp hle
  rw [ENNReal.toReal_natCast,Real.rpow_le_rpow_iff (hp _) (hp _) (by positivity)] at h₁
  refine ⟨?_,h₁.trans (h.2 q).2⟩
  rw [← hr]
  exact (integrable_norm_rpow_iff hM hq₀ ht).mpr hc


/-- The absolute moments of a standard normal variable. -/
def normalMoment (q : ℕ) : ℝ := ∫ x, |x|^q ∂gaussianReal 0 1

theorem normalMoment_nonneg (q : ℕ) : 0 ≤ normalMoment q := integral_nonneg fun _ => by positivity

theorem gaussian_tame {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (h : HasGaussianLaw f P) (h0 : (∫ x, f x ∂P) = 0) {σ : ℝ} (hσ : 0 < σ)
    (h2 : (∫ x, f x^2 ∂P) ≤ σ^2) : Tame P f σ normalMoment := by
  have := h.isProbabilityMeasure
  have hm : AEMeasurable f P := h.aemeasurable
  refine ⟨hm.aestronglyMeasurable,fun q => ?_⟩
  let v := Var[f; P].toNNReal
  have hv : Var[f; P] ≤ σ^2 := by
    rw [variance_of_integral_eq_zero hm h0]
    exact h2
  have hl : P.map f = (gaussianReal 0 1).map (fun x => √v * x) := by
    rw [h.map_eq_gaussianReal,h0,gaussianReal_map_const_mul,mul_zero]
    congr 1
    ext
    simp [v]
  have hx : Measurable (fun x : ℝ => |x|^q) := by fun_prop
  have hc : Measurable (fun x : ℝ => √v * x) := by fun_prop
  have hi : Integrable (fun x : ℝ => |x|^q) (gaussianReal 0 1) := by
    have h₁ : MemLp id (q:ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal _
    have h₂ := h₁.integrable_norm_rpow'
    refine h₂.congr (ae_of_all _ fun x => ?_)
    simp
  have he (x : ℝ) : |√v * x|^q = √v^q * |x|^q := by
    rw [abs_mul,mul_pow,abs_of_nonneg (Real.sqrt_nonneg _)]
  constructor
  · have : Integrable (fun x : ℝ => |x|^q) (P.map f) := by
      rw [hl,integrable_map_measure hx.aestronglyMeasurable hc.aemeasurable]
      change Integrable (fun x : ℝ => |√v*x|^q) _
      simp_rw [he]
      exact hi.const_mul _
    exact (integrable_map_measure hx.aestronglyMeasurable hm).mp this
  · have h₁ : (∫ x, |f x|^q ∂P) = √v^q * normalMoment q := by
      rw [← integral_map hm hx.aestronglyMeasurable,hl,
        integral_map hc.aemeasurable hx.aestronglyMeasurable]
      simp_rw [he]
      exact integral_const_mul _ _
    rw [h₁,mul_comm]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ q)
      (integral_nonneg fun _ => by positivity)
    refine Real.sqrt_le_iff.mpr ⟨hσ.le,?_⟩
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
    exact hv

end Ordered.Profile.Built.RoughPath
end
