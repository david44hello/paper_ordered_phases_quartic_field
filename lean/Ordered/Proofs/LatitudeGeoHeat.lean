-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoBlocks
public import Ordered.Proofs.LatitudeGeoBlocksAverage
public import Ordered.Proofs.LatitudeGeoHeatNash
public import Ordered.Proofs.LatitudeGeoHeatQuartic

/-! Nash inequality on the folded cubic mesh, from the block inequality at all scales above the mesh. Bound on the energy of the quartic. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem folded_heat (C : ℝ) : ∃ A₀ > 0, ∀ᶠ n in atTop,
    ∀ Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C,
      Thermal.MarkovHeatSemigroup Y.G.w Y.G.matrix Y.G.kernel A₀ := by
  obtain ⟨Q,r₀,hQ,hr₀,h⟩ := P.folded_blocks a hℓ hT C
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  let N := 32 * ((|C|+2*Q) * √(2*Q)^3 + 2*Q / r₀^3)^2
  have hN : 0 < N := by
    have : 0 < Q := by linarith
    unfold N; positivity
  refine ⟨8 * √N,by positivity,?_⟩
  have hm : Tendsto mesh atTop (𝓝 0) := by
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hm.eventually (gt_mem_nhds hr₀)] with n hn Y
  refine Y.valid.markov hN (Y.valid.nash_of_scales (mesh_pos n) hn.le (abs_nonneg C) (by linarith)
    (fun i => (Y.lower i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Y.valid.pos i).le)) ?_)
  intro r hr hr' u
  have hr0 := (mesh_pos n).trans_le hr
  obtain ⟨m,b,hb,hv,hu⟩ := h r hr0 hr'
  refine (Y.cells.block_split hb hr0 hv Y.exact hQ0 Y.valid u (hu n hr Y u)).trans_eq ?_
  ring

theorem folded_energy (C : ℝ) : ∃ E₀ : ℝ, ∀ᶠ n in atTop,
    ∀ Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C, Y.G.energy Y.quartic ≤ E₀ := by
  obtain ⟨Λ,hΛ,hf⟩ := (P.smoothFactor ℓ hℓ hT).lipschitz
  let L := P.lam * (1+10*Λ)
  have hL : 0 ≤ L := mul_nonneg P.hlam.le (by linarith)
  refine ⟨175/2 * L^2 * (C * (P.coordMeasure (P.smoothFactor ℓ hℓ hT)).real univ),
    Eventually.of_forall fun n Y => ?_⟩
  have hm := mesh_pos n
  have hi : ∀ i, ∑ j, Y.G.c i j * (Y.quartic i - Y.quartic j) * (Y.quartic i - Y.quartic j) / 2 ≤
      175/2 * L^2 * mesh n ^ 3 := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => Y.G.c i j ≠ 0),
      Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ Y.G.c i j ≠ 0) (fun j hj => by
        rw [not_not.mp (Finset.mem_filter.mp hj).2]; ring), add_zero]
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => Y.G.c i j ≠ 0), 25 * mesh n * (L * mesh n)^2 / 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hs := pow_le_pow_left₀ (abs_nonneg _)
          (Y.quartic_step hΛ hf i j (Finset.mem_filter.mp hj).2) 2
        rw [sq_abs] at hs
        rw [mul_assoc, ← sq]
        exact div_le_div_of_nonneg_right (mul_le_mul (Y.edge_upper i j) hs (sq_nonneg _)
          (by positivity)) (by norm_num)
      _ ≤ 7 * (25 * mesh n * (L * mesh n)^2 / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Y.degree i) (by positivity)
      _ = _ := by ring
  calc
    Y.G.energy Y.quartic ≤ ∑ _i : Y.I, 175/2 * L^2 * mesh n ^ 3 := Finset.sum_le_sum fun i _ => hi i
    _ = 175/2 * L^2 * (Fintype.card Y.I * mesh n ^ 3) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Y.count (by positivity)

end Ordered.Charts.Physical
end
