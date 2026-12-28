-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxRegression
public import Mathlib.Probability.Moments.MGFAnalytic
public import Ordered.Proofs.MeridianDensityHolomorphic

/-! Section 22. Mixed moments of two real centered Gaussian coordinates. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open ProbabilityTheory
open scoped Nat

namespace Moments
variable {Λ : Type} [MeasurableSpace Λ] {ν : Measure Λ} {X Y f : Λ → ℝ}

def weight (ν : Measure Λ) (f : Λ → ℝ) := ν.withDensity (fun s => ENNReal.ofReal (f s))

theorem weighted_int (hf : Measurable f) {g : Λ → ℝ} (hg : Integrable (fun s => f s * g s) ν) :
    Integrable g (weight ν f) := by
  rw [weight,integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hg.norm.mono' ?_ (ae_of_all _ fun x => ?_)
  · have h : (fun s => (ENNReal.ofReal (f s)).toReal • g s) =
        fun s => {x | 0 ≤ f x}.indicator (fun x => f x * g x) s := by
      funext s
      by_cases hs : 0 ≤ f s
      · simp [hs,ENNReal.toReal_ofReal hs]
      · simp [hs,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hs)]
    rw [h]
    exact hg.aestronglyMeasurable.indicator (measurableSet_le measurable_const hf)
  · by_cases hx : 0 ≤ f x
    · simp [ENNReal.toReal_ofReal hx]
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]
      positivity

theorem integrable_split (hf : Measurable f) {g : Λ → ℝ}
    (hp : Integrable g (weight ν f)) (hn : Integrable g (weight ν (-f))) :
    Integrable (fun x => f x * g x) ν ∧
    (∫ x, f x * g x ∂ν) = (∫ x, g x ∂weight ν f) - ∫ x, g x ∂weight ν (-f) := by
  rw [weight,integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hp
  rw [weight,integrable_withDensity_iff_integrable_smul' hf.neg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hn
  have he : (fun x => f x * g x) = fun x =>
      (ENNReal.ofReal (f x)).toReal • g x - (ENNReal.ofReal ((-f) x)).toReal • g x := by
    funext s
    rw [← sub_smul,Pi.neg_apply]
    by_cases hs : 0 ≤ f s
    · simp [ENNReal.toReal_ofReal hs, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hs)]
    · have h := le_of_not_ge hs
      simp [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_ofReal (neg_nonneg.mpr h)]
  rw [he,weight,weight,integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hf.neg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact ⟨hp.sub hn,integral_sub hp hn⟩

/-- Differentiate an exponential generating function with a possibly
signed density by splitting the density before applying the MGF theorem. -/
theorem weighted_deriv (hf : Measurable f)
    (h : ∀ t : ℝ, Integrable (fun x => f x * Real.exp (t * X x)) ν) (n : ℕ) :
    Integrable (fun x => f x * X x ^ n) ν ∧
    iteratedDeriv n (fun t => ∫ x, f x * Real.exp (t * X x) ∂ν) 0 =
      ∫ x, f x * X x ^ n ∂ν := by
  have hp (t) : t ∈ integrableExpSet X (weight ν f) := weighted_int hf (h t)
  have hn (t) : t ∈ integrableExpSet X (weight ν (-f)) :=
    weighted_int hf.neg ((h t).neg.congr (ae_of_all _ fun x => by simp))
  have ip : 0 ∈ interior (integrableExpSet X (weight ν f)) :=
    mem_interior_iff_mem_nhds.mpr (Eventually.of_forall hp)
  have ineg : 0 ∈ interior (integrableExpSet X (weight ν (-f))) :=
    mem_interior_iff_mem_nhds.mpr (Eventually.of_forall hn)
  have eq : (fun t => ∫ x, f x * Real.exp (t * X x) ∂ν) =
      mgf X (weight ν f) - mgf X (weight ν (-f)) := by
    funext t
    exact (integrable_split hf (g := fun x => Real.exp (t * X x)) (hp t) (hn t)).2
  obtain ⟨hi,he⟩ := integrable_split hf
    (integrable_pow_of_mem_interior_integrableExpSet ip n)
    (integrable_pow_of_mem_interior_integrableExpSet ineg n)
  rw [eq, iteratedDeriv_sub (analyticAt_mgf ip).contDiffAt (analyticAt_mgf ineg).contDiffAt,
    iteratedDeriv_mgf_zero ip,iteratedDeriv_mgf_zero ineg]
  exact ⟨hi,he.symm⟩

/-- The only probabilistic identity needed for each pair of linear forms. -/
structure Normal (ν : Measure Λ) (X Y : Λ → ℝ) (A B C : ℝ) : Prop where
  left : Measurable X
  right : Measurable Y
  mgf : ∀ s t : ℝ, (∫ x, Real.exp (s * X x + t * Y x) ∂ν) =
    Real.exp (A * s^2 / 2 + C*s*t + B*t^2/2)

variable {A B C : ℝ}

theorem Normal.mixed (h : Normal ν X Y A B C) (m n : ℕ) :
    Integrable (fun x => X x ^ m * Y x ^ n) ν ∧
    (∫ x, X x ^ m * Y x ^ n ∂ν) =
      iteratedDeriv n (fun t => iteratedDeriv m
        (fun s => Real.exp (A*s^2/2 + C*s*t + B*t^2/2)) 0) 0 := by
  have hi (t s : ℝ) :
      Integrable (fun x => Real.exp (t * Y x) * Real.exp (s * X x)) ν := by
    apply Integrable.of_integral_ne_zero
    simp_rw [mul_comm (Real.exp (t * Y _)), ← Real.exp_add]
    rw [h.mgf]
    exact (Real.exp_pos _).ne'
  have hl (t : ℝ) := weighted_deriv (X := X) (measurable_const.mul h.right).exp (hi t) m
  have h' := weighted_deriv (ν := ν) (X := Y) (f := fun x => X x ^ m)
    (h.left.pow_const m) (fun t => ((hl t).1).congr (ae_of_all _ fun _ => mul_comm _ _)) n
  refine ⟨h'.1, h'.2.symm.trans ?_⟩
  congr 2
  funext t
  refine Eq.trans ?_ ((hl t).2.symm.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  · congr 2
    funext s
    change (∫ x, Real.exp (t * Y x) * Real.exp (s * X x) ∂ν) = _
    simp_rw [mul_comm (Real.exp (t * Y _)), ← Real.exp_add]
    exact h.mgf s t

end Moments

open scoped Nat
namespace Moments

def scalar (A x : ℝ) := Real.exp (A*x^2/2)
def rawMoment (A : ℝ) (n : ℕ) := iteratedDeriv n (scalar A) 0

theorem scalar_smooth (A : ℝ) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n (scalar A) x := by unfold scalar; fun_prop

theorem powers (A : ℝ) (m k : ℕ) :
    iteratedDeriv m (fun x : ℝ => x^k * scalar A x) 0 =
      m.choose k * (k ! : ℝ) * rawMoment A (m-k) := by
  rw [iteratedDeriv_fun_mul (f := fun x : ℝ => x^k) (g := scalar A)
    (by fun_prop) (scalar_smooth _ _ _)]
  simp_rw [iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single k]
  · simp [rawMoment]
  · intro b _ hb
    simp [hb]
  · intro hk
    have h : m < k := by simp at hk; omega
    simp [Nat.choose_eq_zero_of_lt h]

theorem scalar_deriv (A : ℝ) :
    deriv (scalar A) = fun x => A * (x^1 * scalar A x) := by
  funext x
  have h := (((hasDerivAt_id' x).pow 2).const_mul A |>.div_const (2:ℝ)).exp
  unfold scalar
  simp only [Pi.pow_apply] at h
  rw [h.deriv]
  ring

/-- Polynomial extension of the centered moments in the variance variable. -/
def mpoly (A : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | n+2 => A * (n+1) * mpoly A n

theorem raw_eq (A : ℝ) (n : ℕ) : (rawMoment A n : ℂ) = mpoly A n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [rawMoment,scalar,mpoly]
    | 1 => simp [rawMoment,scalar_deriv,mpoly]
    | m+2 =>
      rw [rawMoment, iteratedDeriv_succ',scalar_deriv,iteratedDeriv_const_mul_field,powers]
      simp only [Nat.choose_one_right, Nat.add_sub_cancel,Nat.factorial_one,Nat.cast_one,mul_one,
        Complex.ofReal_mul,ih m (by omega),mpoly]
      push_cast
      ring

def coefficient (n k : ℕ) (A : ℂ) : ℂ := (n.choose k : ℂ) * mpoly A (n-k)

theorem coeff_analytic {A : ℂ → ℂ} (ha : AnalyticOnNhd ℂ A (band 1)) (n k : ℕ) :
    AnalyticOnNhd ℂ (fun z => coefficient n k (A z)) (band 1) := by
  have h (m) : AnalyticOnNhd ℂ (fun z => mpoly (A z) m) (band 1) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 => exact analyticOnNhd_const
      | 1 => exact analyticOnNhd_const
      | j+2 => exact (ha.mul analyticOnNhd_const).mul (ih j (by omega))
  exact analyticOnNhd_const.mul (h _)

theorem first_deriv (A B C t : ℝ) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ => Real.exp (A*s^2/2 + C*s*t + B*t^2/2)) 0 =
      ∑ k ∈ Finset.range (m+1), ((m.choose k : ℝ) * rawMoment A (m-k) * C^k) *
        (t^k * scalar B t) := by
  have he : (fun s => Real.exp (A*s^2/2 + C*s*t + B*t^2/2)) =
      fun s => (Real.exp ((C*t)*s) * scalar A s) * scalar B t := by
    funext s
    unfold scalar
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he,iteratedDeriv_mul_const_field,
    iteratedDeriv_fun_mul (f := fun s => Real.exp ((C*t)*s)) (g := scalar A)
      (by fun_prop) (scalar_smooth _ _ _),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_exp_const_mul]
  simp only [mul_zero,Real.exp_zero,mul_one,rawMoment,mul_pow]
  ring

theorem second_deriv (A B C : ℝ) (m n : ℕ) :
    iteratedDeriv n (fun t => iteratedDeriv m
      (fun s : ℝ => Real.exp (A*s^2/2 + C*s*t + B*t^2/2)) 0) 0 =
    ∑ k ∈ Finset.range (m+1), ((m.choose k : ℝ) * rawMoment A (m-k) * C^k) *
      ((n.choose k : ℝ) * (k ! : ℝ) * rawMoment B (n-k)) := by
  simp_rw [first_deriv]
  rw [iteratedDeriv_fun_sum (by intros; unfold scalar; fun_prop)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul_field, powers]

variable {Λ : Type} [MeasurableSpace Λ] {ν : Measure Λ} {X Y : Λ → ℝ} {A B C : ℝ}

/-- Two-power Wick formula from the two-variable moment generating
function. The variance factors collect all within-half contractions. -/
theorem Normal.wick (h : Normal ν X Y A B C) {m n d : ℕ} (hm : m ≤ d) :
    ((∫ x, X x^m * Y x^n ∂ν : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (d+1), (k ! : ℂ) * coefficient m k A *
        (C:ℂ)^k * coefficient n k B := by
  rw [(h.mixed m n).2,second_deriv, Complex.ofReal_sum]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) ?_)
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,raw_eq,coefficient]
    push_cast
    ring
  · intro k _ hk
    have hmk : m < k := by simp at hk; omega
    simp [coefficient,Nat.choose_eq_zero_of_lt hmk]

end Moments

end Ordered.MeridianApprox
end
