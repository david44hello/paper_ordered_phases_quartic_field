-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatCubes
public import Ordered.Proofs.ScaleAveraged

/-! Section 17. Convergence of the weighted cubic row from a small error in the mean over the first vertex. No estimate uniform in that vertex is needed on cells of unit density. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Ordered.Charts.Cells

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

section
variable {ι : Type*} [Fintype ι] {G : Mesh ι} (Q : Cells μ G)

theorem integrand_mean (hd : ∀ i, Q.density i = 1) (F : ι → ι → ℝ) :
    (∫ p, ‖Q.integrand F p‖ ∂μ.prod μ) = Scale.pair G.w (fun i j => |F i j|) := by
  rw [integral_prod _ (Q.integrand_int F).norm]
  have hrow (x : X) : (∫ y, ‖Q.integrand F (x,y)‖ ∂μ) = ∑ j, G.w j * |F (Q.site x) j| := by
    rw [← Q.sum_eq (fun j => |F (Q.site x) j|)]
    simp only [integrand,hd,one_mul,Real.norm_eq_abs]
  simp only [hrow]
  have h := Q.sum_eq (fun i => ∑ j, G.w j * |F i j|)
  simp only [hd,one_mul] at h
  rw [h,Scale.pair]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end

variable {I : ℕ → Type} [∀ n, Fintype (I n)] {G : ∀ n, Mesh (I n)} (Q : ∀ n, Cells μ (G n))

theorem weighted_mean_limit (hd : ∀ n i, (Q n).density i = 1)
    (a U : ∀ n, I n → I n → ℝ) {b K : X × X → ℝ}
    (ha : Converges (μ.prod μ) (fun n => (Q n).integrand (a n)) b)
    (hK : Strong (μ.prod μ) 2 (kernel Q U) K)
    (hcut : ∀ δ > (0:ℝ), ∃ (T : ∀ n, I n → I n → ℝ) (M : ℝ), 0 ≤ M ∧
      ∀ n, (∀ i j, |a n i j * T n i j ^ 3| ≤ M) ∧
        Scale.pair (G n).w (fun i j => |a n i j * (U n i j ^ 3 - T n i j ^ 3)|) ≤ δ) :
    Strong μ 1 (fun n x => ∑ j, (G n).w j * a n ((Q n).site x) j *
      U n ((Q n).site x) j ^ 3) (fun x => ∫ y, b (x,y) * K (x,y)^3 ∂μ) := by
  let W (T : ∀ n, I n → I n → ℝ) (n : ℕ) (i j : I n) := a n i j * T n i j ^ 3
  let F (T : ∀ n, I n → I n → ℝ) (n : ℕ) := (Q n).integrand (W T n)
  have hs := hK.conv (by norm_num)
  have hu : Converges (μ.prod μ) (F U) (fun p => b p * K p^3) := by
    refine (ha.mul (hs.sq.mul hs)).congr ?_ (by intros; ring)
    intro n x
    unfold F W integrand kernel
    ring
  have hl : Strong (μ.prod μ) 1 (F U) (fun p => b p * K p^3) := by
    apply hu.strong_of_approx (fun n => (Q n).integrand_int _)
    intro δ hδ
    obtain ⟨T,M,hM,ht⟩ := hcut δ hδ
    refine ⟨M, F T, hM, fun n => ⟨?_, (Q n).integrand_int _, ?_⟩⟩
    · intro x
      unfold F integrand W
      rw [Real.norm_eq_abs,hd,one_mul]
      exact (ht n).1 _ _
    · let V (i j : I n) := a n i j * (U n i j ^ 3 - T n i j ^ 3)
      have he : (fun x => F U n x - F T n x) = (Q n).integrand V := by
        funext x
        simp only [F,W,V,integrand,mul_sub]
      have hh := (Q n).integrand_mean (hd n) V
      rw [← he] at hh
      exact hh.trans_le (ht n).2
  have he : (fun n x => ∑ j, (G n).w j * a n ((Q n).site x) j * U n ((Q n).site x) j ^ 3) =
      (fun n x => ∫ y, F U n (x,y) ∂μ) := by
    funext n x
    rw [show F U n = (Q n).integrand (W U n) from rfl, integrate_row]
    simp only [W,mul_assoc]
  rw [he]
  exact hl.rows

/-- The increment row for graphs with the common dyadic heat blocks. -/
theorem increment_mean_limit (hd : ∀ n i, (Q n).density i = 1) {d : ℝ}
    {g : ∀ n, Scale.Graph (I n)} (H : ∀ n, (g n).HeatBlocks d)
    (hw : ∀ n, (g n).w = (G n).w) {a : X → ℝ} {K : X × X → ℝ}
    (hk : ∀ x, Tendsto (fun n => (g n).lam ((Q n).site x)) atTop (𝓝 (a x)))
    (hK : Strong (μ.prod μ) 2 (kernel Q fun n => (g n).C) K) :
    Strong μ 1 (fun n x => (G n).increment (g n).C (g n).lam ((Q n).site x))
      (fun x => ∫ y, (a x - a y) * K (x,y)^3 ∂μ) := by
  let v := fun (n : ℕ) (i j : I n) => (g n).lam i - (g n).lam j
  have hd0 : 0 ≤ d := (H 0).sizes.nonneg
  have ha : Converges (μ.prod μ) (fun n => (Q n).integrand (v n)) (fun p => a p.1 - a p.2) := by
    apply Converges.ae (fun n => (Q n).measurable_pair
      (fun i j => (Q n).density j * v n i j))
    filter_upwards with p
    simp only [integrand,hd,one_mul]
    exact (hk p.1).sub (hk p.2)
  refine weighted_mean_limit Q hd v (fun n => (g n).C) ha hK ?_
  intro δ hδ
  let c := Scale.Graph.sliceBound d * (d+d*d) * 2
  have hr : Tendsto (fun n => c * Scale.radius n) atTop (𝓝 0) := by
    have h : Tendsto Scale.radius atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h.const_mul c
  obtain ⟨m,hm⟩ := (hr.eventually (gt_mem_nhds hδ)).exists
  have hp := Scale.radius_pos m
  refine ⟨fun n i j => Scale.prefixSum (fun l => (H n).C₁ l i j) m,
    (d+d)*(d/Scale.radius m)^3,by positivity,fun n => ⟨fun i j => ?_,?_⟩⟩
  · have h0 := Scale.prefix_nonneg (fun l => (H n).nonneg l i j) m
    have h1 := Scale.prefix_bound hd0 (fun l => (H n).sup l i j) m
    rw [abs_mul,abs_of_nonneg (pow_nonneg h0 3)]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add ((H n).sizes.lam i) ((H n).sizes.lam j)))
      (pow_le_pow_left₀ h0 h1 3) (pow_nonneg h0 _) (by positivity)
  · have h := (H n).averaged_error m
    rw [hw n] at h
    refine h.trans (le_trans (le_of_eq ?_) hm.le)
    unfold c
    ring

end Ordered.Charts.Cells
end
