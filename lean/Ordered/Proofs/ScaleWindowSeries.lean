-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWindow

/-! The heat-time windows partition the positive half-line and their
integrals sum to the mass-one free resolvent. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution

namespace Windows
namespace Series

lemma window_succ (n : ℕ) :
    window (n+1) = Ioc (Scale.radius (n+1) ^ 2) (Scale.radius n ^ 2) := by
  have he : 4 * Scale.radius (n+1) ^ 2 = Scale.radius n ^ 2 := by
    unfold Scale.radius
    rw [pow_succ (1/2:ℝ) n]
    ring
  rw [window,ite_eq_right (show n+1 ≠ 0 by omega),he]

/-- The window index is the first scale whose squared radius is below the time. -/
lemma mem_iff {n : ℕ} {t : ℝ} :
    t ∈ window n ↔ Scale.radius n ^ 2 < t ∧ ∀ m < n, t ≤ Scale.radius m ^ 2 := by
  cases n with
  | zero => simp [window,Scale.radius]
  | succ n =>
    rw [window_succ,mem_Ioc]
    refine ⟨fun ht => ⟨ht.1,?_⟩,fun ht => ⟨ht.1,ht.2 n (Nat.lt_succ_self n)⟩⟩
    intro m hm
    have hr : Scale.radius n ≤ Scale.radius m := by
      unfold Scale.radius
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt_succ hm)
    exact ht.2.trans (pow_le_pow_left₀ (Scale.radius_pos n).le hr 2)

lemma pairwise_disjoint : Pairwise (fun m n => Disjoint (window m) (window n)) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro t hm hn
  rw [mem_iff] at hm hn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hm.1.not_ge (hn.2 m h)
  · exact hn.1.not_ge (hm.2 n h)

lemma cover : (⋃ n, window n) = Ioi (0:ℝ) := by
  ext t
  rw [mem_iUnion,mem_Ioi]
  constructor
  · rintro ⟨n,ht⟩
    exact mem_Ioi.mp (Windows.subset n ht)
  · intro ht
    have he : ∃ n : ℕ, Scale.radius n ^ 2 < t := by
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1/2:ℝ) < 1)
      have hr : Scale.radius n ^ 2 ≤ Scale.radius n := by
        rw [pow_two]
        exact mul_le_of_le_one_right (Scale.radius_pos n).le (Scale.radius_le_one n)
      exact ⟨n,hr.trans_lt hn⟩
    exact ⟨Nat.find he,mem_iff.mpr ⟨Nat.find_spec he,
      fun m hm => le_of_not_gt (Nat.find_min he hm)⟩⟩

lemma ae_indicator_sum (f : ℝ → ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      HasSum (fun n => (window n).indicator f t) (f t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← cover] at ht
  obtain ⟨n,hn⟩ := mem_iUnion.mp ht
  apply (hasSum_ite_eq n (f t)).congr_fun
  intro m
  by_cases h : m = n
  · subst m
    simp [hn]
  · have hm : t ∉ window m := fun hm =>
      Set.disjoint_left.mp (pairwise_disjoint h) hm hn
    simp [hm,h]

lemma integral_windows {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi (0:ℝ))) :
    HasSum (fun n => ∫ t in window n, f t) (∫ t in Ioi (0:ℝ), f t) := by
  let F (n : ℕ) := (window n).indicator f
  let B (n : ℕ) := (window n).indicator (fun t => ‖f t‖)
  have he (n : ℕ) : (∫ t in window n, f t) = ∫ t in Ioi (0:ℝ), F n t := by
    unfold F
    rw [integral_indicator (Windows.measurable n),
      Measure.restrict_restrict_of_subset (Windows.subset n)]
  simp_rw [he]
  unfold IntegrableOn at hi
  have hb := ae_indicator_sum (fun t => ‖f t‖)
  refine hasSum_integral_of_dominated_convergence (F := F) (f := f) B
    (fun n => hi.aestronglyMeasurable.indicator (Windows.measurable n)) ?_
    (hb.mono fun _ ht => ht.summable)
    (hi.norm.congr (hb.mono fun _ ht => ht.tsum_eq.symm)) (ae_indicator_sum f)
  intro n
  exact ae_of_all _ fun t => by
    by_cases ht : t ∈ window n <;> simp [F,B,ht]

end Series

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
  {p : ℝ → I → I → ℝ} {A : ℝ}

theorem series (h : Thermal.MarkovHeatSemigroup w L p A) (i j : I) :
    HasSum (fun n => slice p n i j) (Thermal.freeResolvent p 1 i j) := by
  simpa only [slice,Thermal.freeResolvent,neg_one_mul] using
    Series.integral_windows (h.integrableOn_exp_p (v := 1) zero_lt_one i j
      (le_refl (0:ℝ)))

end Windows

end Ordered.ScaleEvolution
end
