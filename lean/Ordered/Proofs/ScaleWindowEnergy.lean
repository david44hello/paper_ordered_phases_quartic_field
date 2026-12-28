-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWindow
public import Ordered.Proofs.LatitudeHeatBounds
public import Aesop.Main
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf

/-! The Dirichlet energy estimate for the dyadic heat slices in graph volume. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution

namespace Windows

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
  {p : ℝ → I → I → ℝ} {A : ℝ} {G : Charts.Mesh I}

namespace Dirichlet

lemma weighted (h : Thermal.MarkovHeatSemigroup w L p A) (n : ℕ) (f : I → I → ℝ) :
    IntegrableOn (fun t => Real.exp (-t) * Scale.pair w (fun i j => p t i j * f i j))
      (window n) ∧
    Scale.pair w (fun i j => slice p n i j * f i j) =
      ∫ t in window n, Real.exp (-t) * Scale.pair w (fun i j => p t i j * f i j) := by
  have he (t : ℝ) : Real.exp (-t) * Scale.pair w (fun i j => p t i j * f i j) =
      ∑ i, ∑ j, (w i * w j * f i j) * (Real.exp (-t) * p t i j) := by
    simp only [Scale.pair,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hi (i j : I) := (integrable h n i j).const_mul (w i * w j * f i j)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j,?_⟩
  rw [Scale.pair,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,slice]
  ring

lemma heat (hG : G.Valid) (h : Thermal.MarkovHeatSemigroup G.w G.matrix G.kernel A)
    {t : ℝ} (ht : 0 ≤ t) (x : I → ℝ) :
    Scale.pair G.w (fun i j => G.kernel t i j * (x i-x j)^2) ≤
      2 * (t * G.energy x) := by
  let f (i j : I) := G.kernel t i j * x i * (x i-x j)
  have hf : Scale.pair G.w f = G.L2sq x - G.pair x (G.flow t x) := by
    unfold Scale.pair Charts.Mesh.L2sq Charts.Mesh.mass Charts.Mesh.pair
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hG.kernel_action t x i,Thermal.kAct,← mul_one (G.w i * x i ^ 2),
      ← h.markov t ht i,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    ring
  calc
    _ = Scale.pair G.w (fun i j => f i j + f j i) := by
      refine Scale.pair_congr G.w fun i j => ?_
      unfold f
      rw [h.symm t ht j i]
      ring
    _ = 2 * (G.L2sq x - G.pair x (G.flow t x)) := by
      rw [Scale.pair_add,Scale.pair_swap G.w f,hf,two_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) zero_le_two
      rcases ht.eq_or_lt with he | hp
      · rw [← he,G.flow_zero,zero_mul,zero_add]
        simp only [Charts.Mesh.L2sq,Charts.Mesh.mass,Charts.Mesh.pair,sq,mul_assoc,le_refl]
      · exact hG.split_low x hp

lemma first_moment :
    IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), t * Real.exp (-t)) = 1 := by
  let F := fun t : ℝ => -(t * Real.exp (-t) + Real.exp (-t))
  have hd (t : ℝ) (_ht : t ∈ Ici (0:ℝ)) : HasDerivAt F (t * Real.exp (-t)) t := by
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def,mul_neg_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    refine (((hasDerivAt_id' t).mul he).add he).neg.congr_deriv ?_
    ring
  have hn (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : 0 ≤ t * Real.exp (-t) :=
    mul_nonneg (mem_Ioi.mp ht).le (Real.exp_pos _).le
  have hl : Tendsto F atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,neg_one_mul,one_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) 1 zero_lt_one
    simpa only [F,add_zero,neg_zero] using
      (ht.add Real.tendsto_exp_neg_atTop_nhds_zero).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl]
  simp [F]

lemma moment (n : ℕ) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (window n) ∧
      (∫ t in window n, t * Real.exp (-t)) ≤ 16 * Scale.radius n ^ 4 := by
  have hi := first_moment.1.mono_set (subset n)
  refine ⟨hi,?_⟩
  by_cases hn : n = 0
  · have hm : (∫ t in window n, t * Real.exp (-t)) ≤
        ∫ t in Ioi (0:ℝ), t * Real.exp (-t) := by
      refine setIntegral_mono_set first_moment.1 ?_ (subset n).eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (mem_Ioi.mp ht).le (Real.exp_pos _).le
    rw [first_moment.2] at hm
    exact hm.trans (by norm_num [hn,Scale.radius])
  · have hr := Scale.radius_pos n
    have hu : 4 * Scale.radius n ^ 2 ≤ 4 :=
      mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hr.le (Scale.radius_le_one n))
    have hs : window n ⊆ Ioc (0:ℝ) 4 := by
      rw [window,ite_eq_right hn]
      exact fun _ ht => ⟨(sq_pos_of_pos hr).trans ht.1,ht.2.trans hu⟩
    have hc : IntegrableOn (fun _ : ℝ => 4 * Scale.radius n ^ 2) (Ioc 0 4) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hl : Scale.radius n ^ 2 ≤ 4 * Scale.radius n ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
    calc
      _ ≤ ∫ _ in window n, 4 * Scale.radius n ^ 2 := by
        refine setIntegral_mono_on hi (hc.mono_set hs) (measurable n) fun t ht => ?_
        have ht0 := (hs ht).1.le
        rw [window,ite_eq_right hn] at ht
        exact (mul_le_of_le_one_right ht0
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0))).trans ht.2
      _ = 12 * Scale.radius n ^ 4 := by
        rw [window,ite_eq_right hn,setIntegral_const,smul_eq_mul,
          Real.volume_real_Ioc_of_le hl]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Dirichlet

theorem energy (hG : G.Valid) (h : Thermal.MarkovHeatSemigroup G.w G.matrix G.kernel A)
    (n : ℕ) (x : I → ℝ) :
    Scale.pair G.w (fun i j => slice G.kernel n i j * (x i-x j)^2) ≤
      32 * G.energy x * Scale.radius n ^ 4 := by
  obtain ⟨hi,he⟩ := Dirichlet.weighted h n (fun i j => (x i-x j)^2)
  obtain ⟨ht,hb⟩ := Dirichlet.moment n
  rw [he]
  calc
    _ ≤ ∫ t in window n, (2 * G.energy x) * (t * Real.exp (-t)) := by
      refine setIntegral_mono_on hi (ht.const_mul (2 * G.energy x)) (measurable n)
        fun t hmem => ?_
      have hp := (mem_Ioi.mp (subset n hmem)).le
      refine (mul_le_mul_of_nonneg_left (Dirichlet.heat hG h hp x)
        (Real.exp_pos _).le).trans_eq ?_
      ring
    _ ≤ (2 * G.energy x) * (16 * Scale.radius n ^ 4) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (mul_nonneg zero_le_two (hG.energy_nn x))
    _ = _ := by ring

end Windows

end Ordered.ScaleEvolution
end
