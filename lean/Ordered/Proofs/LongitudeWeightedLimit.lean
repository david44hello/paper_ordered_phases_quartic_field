-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeWeighted

/-! The weighted cubic counterterm converges uniformly on compact
time intervals. The circle expression is the limit of the actual
truncated angular integrals. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real Finset Set
open scoped Topology
namespace Ordered.Longitude.Meridian
open Cube Module

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (M : Meridian E)
    {b R : ℝ} (a : Weight)
    {g : ℕ → Grid b R} (hm : Tendsto (fun i => (g i).m) atTop atTop)

theorem weighted_grid_eq (u : ℝ) (G : Grid b R) (x : ι → E) (w : ι → ℝ) (i : ι) :
    M.gridWeighted a G x w i u = 2*π * ∑ j, w j *
      ∑' p : ℤ, G.e * (a.k (u+p*G.e) * gridAverage G.m
        (fun k => M.gridLine G k (p*G.e) (x i) (x j))) := by
  have hs := M.decay_pos G.R_pos
  unfold gridWeighted
  refine congrArg (fun z => 2*π*z) (sum_congr rfl fun j _ => congrArg (w j * ·) ?_)
  rw [gridCube_average G _ hs (cell_envelope G hs (M.size_nn a G.R_pos _ _)
    (M.weighted_bound a G _ _ u))]
  exact tsum_congr fun p => congrArg (G.e * ·) (a.grid_average G.hm _ _)

theorem line_meas (x y : E) (u : ℝ) (k : ℤ) : Measurable (M.weightedLine a x y u k) :=
  (a.continuous.measurable.comp (measurable_const.add measurable_id)).mul
    (M.contLine_measurable x y k)

include hm

theorem line_envelope (x y : E) (u : ℝ) :
    Envelope (M.weightedLine a x y u) (M.weightedSize a R x y) (M.decay R) := by
  intro k t
  have hl : Tendsto (fun n => M.weightedGrid a (g n) x y u k t) atTop
      (𝓝 (M.weightedLine a x y u k t)) :=
    (M.tendsto_line hm k (tendsto_const_nhds (x := t)) x y).const_mul _
  exact le_of_tendsto hl.norm
    ((eventually_basic hm k).mono fun n hn => M.weighted_bound a (g n) x y u k hn t)

theorem weighted_quad (u : ℝ) (x : ι → E) (w : ι → ℝ) (i : ι) :
    Tendsto (fun l : ℕ => 2*π * ∑ j, w j *
      ∫ t, a.k (u+t) * circleAverage (basic (2*l+1))
        (fun k => M.contLine k t (x i) (x j))) atTop
      (𝓝 (M.lineWeighted a x w i u)) := by
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_)
  have h := circle_limit (M.decay_pos (g 0).R_pos) (M.line_envelope a hm (x i) (x j) u)
    (M.line_meas a _ _ _)
  exact h.congr' (Eventually.of_forall fun l => integral_congr_ae
    (ae_of_all _ fun t => a.circle_average _ _ _))

theorem weighted_continuous (x : ι → E) (w : ι → ℝ) (i : ι) :
    Continuous (M.lineWeighted a x w i) := by
  rw [continuous_iff_continuousAt]
  intro u
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro t ht
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_)
  refine Cube.tendsto_cube (K := fun n => M.weightedLine a (x i) (x j) (t n))
    (mark := fun _ r => total r = 0) (M.decay_pos (g 0).R_pos)
    (fun n => M.line_envelope a hm _ _ (t n)) (fun _ => M.line_meas a _ _ _)
    (fun k s => ?_) (fun _ => Eventually.of_forall fun _ => Iff.rfl)
  exact (a.continuous.continuousAt.tendsto.comp (ht.add_const s)).mul_const _

theorem weighted_uniform (x : ι → E) (w : ι → ℝ) (i : ι) {S : Set ℝ} (hc : IsCompact S) :
    TendstoUniformlyOn (fun n => M.gridWeighted a (g n) x w i) (M.lineWeighted a x w i)
      atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hbad
  choose t ht hv using hbad
  obtain ⟨u,_,ψ,hψ,hu⟩ := hc.tendsto_subseq ht
  have ha := (M.weighted_continuous a hm x w i).continuousAt.tendsto.comp hu
  have he := M.weighted_limit a (g := g ∘ (φ ∘ ψ))
    (hm.comp (hφ.comp hψ).tendsto_atTop) x w i hu
  obtain ⟨n,h⟩ := ((ha.dist he).eventually (gt_mem_nhds (by rwa [dist_self] :
    dist (M.lineWeighted a x w i u) (M.lineWeighted a x w i u) < ε))).exists
  exact (hv (ψ n)).not_gt h

end Ordered.Longitude.Meridian
end
