-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWindowSize

/-! The squared increment of a mass-one resolvent row on a heat-time window. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

namespace Windows
variable {I : Type} [Fintype I] [DecidableEq I]
  {w : I → ℝ} {L : I → I → ℝ} {p : ℝ → I → I → ℝ} {A : ℝ}

namespace Jump

lemma energy (h : Thermal.MarkovHeatSemigroup w L p A) {t : ℝ} (ht : 0 ≤ t)
    (f : I → ℝ) :
    Scale.pair w (fun j k => p t j k * (f j - f k)^2) =
      2 * Thermal.wInner w f (fun j => f j - Thermal.kAct w (p t) f j) := by
  let F (j k : I) := p t j k * f j * (f j - f k)
  have hf : Scale.pair w F =
      Thermal.wInner w f (fun j => f j - Thermal.kAct w (p t) f j) := by
    unfold Scale.pair Thermal.wInner Thermal.kAct
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      _ = w j * f j * (f j * (∑ k, w k * p t j k) -
          ∑ k, w k * p t j k * f k) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold F
        ring
      _ = _ := by rw [h.markov t ht j,mul_one]
  calc
    _ = Scale.pair w (fun j k => F j k + F k j) := by
      refine Scale.pair_congr w fun j k => ?_
      unfold F
      rw [h.symm t ht k j]
      ring
    _ = _ := by
      rw [Scale.pair_add w F (fun j k => F k j),Scale.pair_swap w F,hf,two_mul]

lemma increment_le (h : Thermal.MarkovHeatSemigroup w L p A) {t : ℝ} (ht : 0 ≤ t)
    (f : I → ℝ) (hf : ∀ j, 0 ≤ f j) :
    Thermal.wInner w f (fun j => f j - Thermal.kAct w (p t) f j) ≤
      Thermal.wL2Sq w f := by
  rw [← Thermal.wInner_self_eq_wL2Sq]
  unfold Thermal.wInner
  refine Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (mul_nonneg (h.hω j).le (hf j))
  unfold Thermal.kAct
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (h.hω k).le (h.nonneg t ht j k)) (hf k)

lemma time_bound {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht : t ∈ window n) :
    t + 4 * Real.sqrt t ≤ 12 * Scale.radius n := by
  have hr := Scale.radius_pos n
  rw [window,ite_eq_right hn] at ht
  have hu : t ≤ 4 * Scale.radius n ^ 2 := ht.2
  have hr2 : Scale.radius n ^ 2 ≤ Scale.radius n := by
    rw [sq]
    exact mul_le_of_le_one_right hr.le (Scale.radius_le_one n)
  have hs : Real.sqrt t ≤ 2 * Scale.radius n :=
    Real.sqrt_le_iff.mpr ⟨by positivity,hu.trans_eq (by ring)⟩
  linarith only [hu,hr2,hs]

lemma fixed_time (h : Thermal.MarkovHeatSemigroup w L p A) (n : ℕ) (x : I)
    (t : ℝ) (ht : t ∈ window n) :
    Scale.pair w (fun j k => p t j k *
      (Thermal.freeResolvent p 1 x j - Thermal.freeResolvent p 1 x k)^2) ≤
        24 * A * Scale.radius n := by
  have ht0 := mem_Ioi.mp (subset n ht)
  have ha := h.hA₀
  have hb := Thermal.freeResolvent_row_L2_and_increment h (v := 1) le_rfl x
  rw [energy h ht0.le (Thermal.freeResolvent p 1 x)]
  by_cases hn : n = 0
  · subst n
    have h2 := hb.1
    rw [Real.sqrt_one,inv_one,mul_one] at h2
    have hi := increment_le h ht0.le (Thermal.freeResolvent p 1 x)
      (fun j => Thermal.freeResolvent_nonneg h x j)
    refine (mul_le_mul_of_nonneg_left (hi.trans h2) zero_le_two).trans ?_
    rw [show Scale.radius 0 = 1 by simp [Scale.radius],mul_one]
    linarith only [ha]
  · have hi := hb.2 t ht0
    rw [div_one] at hi
    have hs := time_bound hn ht
    refine (mul_le_mul_of_nonneg_left
      (hi.trans (mul_le_mul_of_nonneg_left hs ha.le)) zero_le_two).trans_eq ?_
    ring

lemma integrate (h : Thermal.MarkovHeatSemigroup w L p A) (n : ℕ)
    (g : I → I → ℝ) {B : ℝ}
    (hb : ∀ t ∈ window n, Scale.pair w (fun j k => p t j k * g j k) ≤ B) :
    Scale.pair w (fun j k => slice p n j k * g j k) ≤
      (∫ t in window n, Real.exp (-t)) * B := by
  let F (j k : I) (t : ℝ) := w j * w k * (Real.exp (-t) * p t j k * g j k)
  have hi (j k : I) : IntegrableOn (F j k) (window n) :=
    ((integrable h n j k).mul_const (g j k)).const_mul (w j * w k)
  have hr (j : I) : IntegrableOn (fun t => ∑ k, F j k t) (window n) :=
    Thermal.integrableOn_finset_sum_fn Finset.univ (f := F j) fun k _ => hi j k
  have hs : IntegrableOn (fun t => ∑ j, ∑ k, F j k t) (window n) :=
    Thermal.integrableOn_finset_sum_fn Finset.univ
      (f := fun j t => ∑ k, F j k t) fun j _ => hr j
  calc
    _ = ∫ t in window n, ∑ j, ∑ k, F j k t := by
      rw [Thermal.setIntegral_finset_sum_fn Finset.univ
        (f := fun j t => ∑ k, F j k t) (fun j _ => hr j)]
      unfold Scale.pair
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Thermal.setIntegral_finset_sum_fn Finset.univ (f := F j) (fun k _ => hi j k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold F slice
      rw [integral_const_mul,integral_mul_const]
    _ ≤ ∫ t in window n, Real.exp (-t) * B := by
      refine setIntegral_mono_on hs ((Size.exp_integrable n).mul_const B) (measurable n) fun t ht => ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le)
      unfold Scale.pair F
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = _ := integral_mul_const _ _

end Jump

theorem jump (h : Thermal.MarkovHeatSemigroup w L p A) (n : ℕ) (x : I) :
    Scale.pair w (fun j k => slice p n j k *
      (Thermal.freeResolvent p 1 x j - Thermal.freeResolvent p 1 x k)^2) ≤
        100 * A * Scale.radius n ^ 3 := by
  have ha := h.hA₀
  have hr := Scale.radius_pos n
  refine (Jump.integrate h n (fun j k =>
    (Thermal.freeResolvent p 1 x j - Thermal.freeResolvent p 1 x k)^2)
      (Jump.fixed_time h n x)).trans ?_
  calc
    _ ≤ 4 * Scale.radius n ^ 2 * (24 * A * Scale.radius n) :=
      mul_le_mul_of_nonneg_right (Size.mass n) (by positivity)
    _ = 96 * A * Scale.radius n ^ 3 := by ring
    _ ≤ 100 * A * Scale.radius n ^ 3 := by gcongr; norm_num

end Windows

end Ordered.ScaleEvolution
end
