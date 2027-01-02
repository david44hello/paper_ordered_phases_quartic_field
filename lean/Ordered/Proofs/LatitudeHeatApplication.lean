-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatDiameter

/-!
# Physical cell applications
The common space is
the cylinder coordinate box with metric volume f³ times cylinder volume.
The graphs here are the original ring models with their sampled factors.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Ordered.Charts

namespace Factor

variable {P : Physical} (F : Factor P)

theorem potential_cont : Continuous F.potential := by
  unfold potential
  have hf : Continuous F.f := F.continuous.pow 2
  exact (F.continuous.sub F.cont).div ((hf.pow 2).mul F.continuous)
    (fun t => (mul_pos (sq_pos_of_pos (F.positive t)) (F.pos t)).ne')

end Factor

namespace Physical

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]

theorem coordinate_potential (hN : Tendsto N atTop atTop) (n m : ℕ → ℕ)
    [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] :
    let F := P.smoothFactor ℓ hℓ hT
    let R := fun r => P.ringModel F (n r) (m r) (N r)
    Converges (P.coordMeasure F) (fun r x => (R r).V (P.label (n r) (m r) (N r) x))
      (fun x => F.potential (P.clock x)) := by
  intro F R
  apply Converges.ae (fun r => (P.partition hℓ hT (n r) (m r) (N r)).step (R r).V)
  apply ae_of_all
  intro x
  have ht := P.sampled_time (n' := n) (m' := m) hN x
  apply (F.potential_cont.continuousAt.tendsto.comp ht).congr_dist
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨K,hK⟩ := F.ring_uniform hδ
  filter_upwards [hN.eventually (eventually_ge_atTop K)] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
  exact hK (N r) hr (n r) (m r) (P.label (n r) (m r) (N r) x)

omit [∀ r, NeZero (m r)] in
theorem profile_sampling (n m : ℕ → ℕ) [∀ r, NeZero (n r)] (hN : Tendsto N atTop atTop)
    {a : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hc : ContinuousOn a (Icc 0 P.period))
    (ha : TendstoUniformlyOn u a atTop (Icc 0 P.period)) (x : Coordinates) :
    Tendsto (fun r => u r (P.instant (P.label (n r) (m r) (N r) x).1)) atTop (𝓝 (a (P.clock x))) :=
  ha.tendsto_comp (hc _ (Ico_subset_Icc_self (AxisCells.rep_mem P.period_pos x.1)))
    (tendsto_nhdsWithin_iff.mpr ⟨P.sampled_time hN x,
      Eventually.of_forall (fun _ => P.instant_mem _)⟩)

/-- This is the same hypothesis as in the operator-to-kernel step,
written on the concrete cell embedding. -/
def HeatApproximation (n m N : ℕ → ℕ) [∀ r, NeZero (n r)] [∀ r, NeZero (m r)]
    [∀ r, NeZero (N r)] (H : ℝ → Heat.Kernel Coordinates) :=
  ∀ t > 0, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ r, (((P.partition hℓ hT (n r) (m r) (N r)).embedded t).diff (H t)).Small
      (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) (δ r)

/-- The operator-to-kernel conclusion on the physical partition.
This removes both the trace bound and the cell-density hypotheses. -/
theorem coordinate_heat (hn : ∀ r, 2 ≤ n r) (hN : Tendsto N atTop atTop)
    (H : ℝ → Heat.Kernel Coordinates)
    (hsemi : ∀ s > 0, ((H s).mix (H s) (P.coordMeasure (P.smoothFactor ℓ hℓ hT))).val =
      (H (s+s)).val)
    (hop : P.HeatApproximation hℓ hT n m N H) :
    let F := P.smoothFactor ℓ hℓ hT
    let μ := P.coordMeasure F
    let R := fun r => P.ringModel F (n r) (m r) (N r)
    let Q := fun r => P.partition hℓ hT (n r) (m r) (N r)
    ∀ t > 0, Strong (μ.prod μ) 2 (fun r => ((Q r).embedded t).val) (H t).val ∧
      Strong (μ.prod μ) 2 (Cells.kernel Q fun r => (R r).mesh.kernel t) (H t).val :=
  P.chart_kernel_limit hℓ hT hn (fun r => P.partition hℓ hT (n r) (m r) (N r))
    (P.partition_density hℓ hT (n' := n) (m' := m) hN) H hsemi hop

/-- Input for the ring side of (match:theorem). Both physical and
uniformly converging test profiles are allowed. For the physical
choice take u(r) = a = P.profile and use `physical_bounds`. -/
theorem coordinate_rows (hn : ∀ r, 2 ≤ n r) (hN : Tendsto N atTop atTop)
    (H : ℝ → Heat.Kernel Coordinates)
    (hsemi : ∀ s > 0, ((H s).mix (H s) (P.coordMeasure (P.smoothFactor ℓ hℓ hT))).val =
      (H (s+s)).val)
    (hop : P.HeatApproximation hℓ hT n m N H)
    (hm : Measurable (fun p : (Coordinates × Coordinates) × ℝ => (H p.2).val p.1))
    {a : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hc : ContinuousOn a (Icc 0 P.period))
    (ha : TendstoUniformlyOn u a atTop (Icc 0 P.period))
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : ∀ r, P.ProfileBounds B L (fun i : ZMod (N r) => u r (P.instant i))) :
    let F := P.smoothFactor ℓ hℓ hT
    let μ := P.coordMeasure F
    let R := fun r => P.ringModel F (n r) (m r) (N r)
    let Q := fun r => P.partition hℓ hT (n r) (m r) (N r)
    let k := fun x => P.k (a (P.clock x)) (F.f (P.clock x))
    let C := Heat.resolventCut (fun s => (H s).val) 0
    Strong (μ.prod μ) 2 (Cells.kernel Q fun r => (R r).C) C ∧
    Strong μ 1 (fun r x => (R r).deltaRow P (fun i => u r (P.instant i.1)) ((Q r).site x))
      (fun x => ∫ y, (k x - k y) * C (x,y)^3 ∂μ) :=
  P.chart_row_limit hℓ hT hn (fun r => P.partition hℓ hT (n r) (m r) (N r))
    (D := 25^3) (by norm_num) (fun _ _ => P.partition_bounds hℓ hT _)
    (P.partition_density hℓ hT (n' := n) (m' := m) hN) H hsemi hop hm
    P.clock (P.sampled_time (n' := n) (m' := m) hN) (fun r i => u r (P.instant i))
    (fun x => a (P.clock x)) (P.profile_sampling n m hN hc ha) hB hL hb

end Physical

end Ordered.Charts
