-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesContinuous
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Ordered.Proofs.LongitudeCovariance

/-!
# Scalar loop covariance from the Brownian covariance min(s,t)
On [0,T] use the same
Brownian endpoint in every evaluation. This produces the periodic loop
without any assumption about an oscillator spectrum.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Longitude Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Oscillator

def clock (ω t : ℝ) := exp (2*ω*t) - 1
def gain (ω t : ℝ) := exp (-(ω*t)) / sqrt (2*ω)
def wrap (T ω : ℝ) := exp (-(T*ω)) / (1 - exp (-(T*ω)))

variable {T ω t u : ℝ}

theorem clock_mono (hω : 0 < ω) : Monotone (clock ω) := by
  intro x y h
  exact sub_le_sub (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*ω))) le_rfl

theorem clock_nn (hω : 0 < ω) (ht : 0 ≤ t) : 0 ≤ clock ω t :=
  sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))

private theorem factor {q : ℝ} (hq : 0 < q) (h1 : q < 1) (x y : ℝ) :
    x - 1 + q / (1-q) * (x-1) + q / (1-q) * (y-1) +
      (q / (1-q))^2 * ((q^2)⁻¹-1) = (x+q*y)/(1-q) := by
  have hd := sub_pos.mpr h1
  field_simp
  ring

def pair (T ω t u : ℝ) :=
  gain ω t * gain ω u *
    (min (clock ω t) (clock ω u) + wrap T ω * clock ω t +
      wrap T ω * clock ω u + wrap T ω ^ 2 * clock ω T)

theorem ordered_pair (hT : 0 < T) (hω : 0 < ω) (h : t ≤ u) :
    pair T ω t u = loop ω (2*ω) T |t-u| := by
  have hq : exp (-(T*ω)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hT hω))
  have hclock : clock ω T = (exp (-(T*ω))^2)⁻¹ - 1 := by
    rw [clock, sq, ← exp_add, ← exp_neg]
    congr 2
    ring
  have he : exp (-(ω*t)) * exp (-(ω*u)) *
      (exp (2*ω*t) + exp (-(T*ω))*exp (2*ω*u)) =
      exp (-(ω*(u-t))) + exp (-(ω*(T-(u-t)))) := by
    rw [mul_add]
    simp only [← exp_add]
    congr 2 <;> ring
  rw [pair, min_eq_left (clock_mono hω h), hclock]
  unfold clock wrap gain
  rw [factor (exp_pos _) hq, div_mul_div_comm, mul_self_sqrt (by positivity),
    loop, abs_of_nonpos (sub_nonpos.mpr h), neg_sub, ← he]
  ring

theorem pair_eq (hT : 0 < T) (hω : 0 < ω) (t u : ℝ) :
    pair T ω t u = loop ω (2*ω) T |t-u| := by
  rcases le_total t u with h | h
  · exact ordered_pair hT hω h
  · rw [abs_sub_comm, ← ordered_pair hT hω h]
    unfold pair
    rw [min_comm]
    ring

/-- A single standard Brownian motion with its defining finite projection
laws and a jointly measurable version. Times are nonnegative reals. -/
structure Brownian where
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  W : Ω → ℝ → ℝ
  joint : Measurable (Function.uncurry W)
  law : ∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i, 0 ≤ s i) → ∀ a : I → ℝ,
    ∃ v : ℝ≥0, (v:ℝ) = ∑ i, ∑ j, a i * a j * min (s i) (s j) ∧
      HasLaw (fun z => ∑ i, a i * W z (s i)) (gaussianReal 0 v) μ

attribute [instance] Brownian.ms Brownian.prob

namespace Brownian

variable (W : Brownian)

def path (T ω : ℝ) (z : W.Ω) (t : ℝ) :=
  gain ω t * (W.W z (clock ω t) + wrap T ω * W.W z (clock ω T))

theorem path_meas (T ω : ℝ) : Measurable (Function.uncurry (W.path T ω)) := by
  have ht : Measurable (clock ω) := by unfold clock; fun_prop
  have hg : Measurable (gain ω) := by unfold gain; fun_prop
  have h1 : Measurable (fun z : W.Ω × ℝ => W.W z.1 (clock ω z.2)) :=
    W.joint.comp (measurable_fst.prodMk (ht.comp measurable_snd))
  have h2 : Measurable (fun z : W.Ω × ℝ => W.W z.1 (clock ω T)) :=
    W.joint.comp (measurable_fst.prodMk measurable_const)
  exact (hg.comp measurable_snd).mul (h1.add (measurable_const.mul h2))

theorem path_law (hT : 0 < T) (hω : 0 < ω)
    (r : ℕ) (s : Fin r → ℝ) (hs : ∀ i, s i ∈ Set.Icc 0 T) (a : Fin r → ℝ) :
    ∃ v : ℝ≥0, (v:ℝ) = ∑ i, ∑ j, a i * a j * loop ω (2*ω) T |s i - s j| ∧
      HasLaw (fun z => ∑ i, a i * W.path T ω z (s i)) (gaussianReal 0 v) W.μ := by
  let t (p : Fin r × Bool) := if p.2 then clock ω T else clock ω (s p.1)
  let c (p : Fin r × Bool) := a p.1 * gain ω (s p.1) * (if p.2 then wrap T ω else 1)
  have hp : ∀ p, 0 ≤ t p := by
    intro p; unfold t; split
    · exact clock_nn hω hT.le
    · exact clock_nn hω (hs _).1
  obtain ⟨v,hv,hl⟩ := W.law _ t hp c
  refine ⟨v,?_,?_⟩
  · rw [hv, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hi := clock_mono hω (hs i).2
    have hj := clock_mono hω (hs j).2
    simp only [c,t,ite_true,Bool.false_eq_true,ite_false,min_self,min_eq_left hi,
      min_eq_right hj]
    rw [← pair_eq hT hω, pair]
    ring
  · have he : (fun z => ∑ i, a i * W.path T ω z (s i)) =
        fun z => ∑ p, c p * W.W z (t p) := by
      funext z
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      simp only [Fintype.sum_bool,c,t,path,ite_true,Bool.false_eq_true,ite_false]
      ring
    rw [he]
    exact hl

end Brownian
end Oscillator

end Ordered.RingModes
