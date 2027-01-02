-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ComparisonGeometry
public import Ordered.Proofs.TransportGeometry
public import Ordered.Proofs.Slabs

/-! Placement of the shifted balls and the open trace slabs. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
namespace Ordered
open Comparison Transport

variable {c : E} {R r H : ℝ} {n j : ℕ}

theorem ball_domain (c : E) (hr : 0 < r) : BoundedDomain (ball c r) := by
  have eq : ball c r = move (LinearIsometryEquiv.refl ℝ E) (-c) ⁻¹' B r := by
    ext x
    simp [ball,move_apply,Metric.mem_ball,dist_eq_norm,sub_eq_add_neg]
  rw [eq]
  exact (source _ _ ⟨B r,boundedDomain_B hr⟩).property

theorem frontier_dist {x : Space} (hr : 0 < r) (hx : x ∈ frontier (ball c r)) :
    dist (coord.symm x) c = r := by
  change x ∈ frontier (coord.symm.toHomeomorph ⁻¹' Metric.ball c r) at hx
  rw [← Homeomorph.preimage_frontier, frontier_ball c hr.ne'] at hx
  exact Metric.mem_sphere.mp hx

theorem rotated_dist (c : E) (g : O) (x : Space) :
    dist (coord.symm (move g (c-g c) x)) c = dist (coord.symm x) c := by
  rw [move_apply,coord.symm_apply_apply,dist_eq_norm,dist_eq_norm,
    show g (coord.symm x) + (c-g c) - c = g (coord.symm x - c) by rw [map_sub]; abel,
    g.norm_map]

theorem preimage_ball (c : E) (g : O) (r : ℝ) :
    move g (c-g c) ⁻¹' ball c r = ball c r := by
  ext x
  simp only [ball,mem_preimage,Metric.mem_ball,rotated_dist]

theorem preimage_slab (c : E) (g : O) (R : ℝ) (n j : ℕ) :
    move g (c-g c) ⁻¹' slab c R n j = slab c R n j := by
  ext x
  simp only [slab,mem_preimage,mem_ofPred_eq,rotated_dist]

theorem annulus_subset (hc : ‖c‖ ≤ R) (hr : 0 < R) : annulus c R ⊆ B (5*R) := by
  intro x hx
  rw [mem_B]
  have h := dist_triangle (coord.symm x) c 0
  rw [dist_zero_right,dist_zero_right] at h
  linarith [hx.2]

theorem isOpen_slab (c : E) (R : ℝ) (n j : ℕ) : IsOpen (slab c R n j) :=
  isOpen_Ioo.preimage (coord.symm.continuous.dist continuous_const)

theorem angle_bounds (hn : 0 < n) : 0 < angle n ∧ angle n ≤ 1/2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  refine ⟨div_pos width_pos hp,(div_le_iff₀ hp).mpr ?_⟩
  unfold width
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)]

theorem sphere_bounds (hr : 0 < R) (hn : 0 < n) (hj : j ≤ n) :
    2*R ≤ sphereRadius R n j ∧ sphereRadius R n j ≤ 3*R := by
  constructor
  · simpa only [radius_zero] using radius_mono hr n (Nat.zero_le j)
  · simpa only [radius_final R hn] using radius_mono hr n hj

theorem slab_frontier (hr : 0 < R) (hn : 0 < n) (hj : j ≤ n) :
    frontier (ball c (sphereRadius R n j)) ⊆ slab c R n j := by
  intro x hx
  have h := (sphere_bounds hr hn hj).1
  have hp : 0 < sphereRadius R n j := by linarith
  have ha := (angle_bounds hn).1
  change dist (coord.symm x) c ∈ Ioo _ _
  rw [frontier_dist hp hx]
  exact ⟨mul_lt_of_lt_one_right hp (Real.exp_lt_one_iff.mpr (by linarith)),
    lt_mul_of_one_lt_right hp (Real.one_lt_exp_iff.mpr (by linarith))⟩

theorem slab_subset (hr : 0 < R) (hn : 0 < n) (hj : j ≤ n) :
    slab c R n j ⊆ annulus c R := by
  have h := (angle_bounds hn).2
  have hl : 63/64 ≤ Real.exp (-(angle n/32)) := by
    linarith [Real.add_one_le_exp (-(angle n/32))]
  have hu : Real.exp (angle n / 32) ≤ 64/63 := by
    rw [Real.exp_neg] at hl
    exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp hl |>.trans (by norm_num)
  obtain ⟨lo,hi⟩ := sphere_bounds hr hn hj
  intro x hx
  constructor
  · refine lt_of_le_of_lt ?_ hx.1
    nlinarith [mul_le_mul lo hl (by norm_num) (by linarith)]
  · refine lt_of_lt_of_le hx.2 ?_
    nlinarith [mul_le_mul hi hu (Real.exp_pos _).le (by positivity)]

theorem sphere_placement (hr : 0 < R) (hn : 0 < n) (hj : j ≤ n)
    (hc : ‖c‖ ≤ R) (hh : 8*R ≤ H) :
    B R ⊆ ball c (sphereRadius R n j) ∧
    closure (ball c (sphereRadius R n j)) ⊆ B H ∧
    closure (slab c R n j) ⊆ B H ∧ Bornology.IsBounded (slab c R n j) := by
  obtain ⟨lo,hi⟩ := sphere_bounds hr hn hj
  have hcl : closure (B (5*R)) ⊆ B H := fun x hx =>
    mem_B.mpr (((mem_closure_B (by positivity)).mp hx).trans_lt (by linarith))
  have hs := (slab_subset hr hn hj).trans (annulus_subset hc hr)
  refine ⟨preimage_mono (Metric.ball_subset_ball' (by rw [dist_zero_left]; linarith)),
    (closure_mono ?_).trans hcl, (closure_mono hs).trans hcl,
    (boundedDomain_B (by positivity : 0 < 5*R)).2.subset hs⟩
  exact preimage_mono (Metric.ball_subset_ball' (by rw [dist_zero_right]; linarith))

end Ordered
end
