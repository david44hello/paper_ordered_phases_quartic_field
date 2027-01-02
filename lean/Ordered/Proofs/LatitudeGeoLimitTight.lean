-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoLimitRing
public import Ordered.Proofs.LatitudeGeoBlocks

/-! Compactness of the folded resolvents. The step functions of the fixed blocks approximate all functions of bounded energy. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal RealInnerProductSpace
namespace Ordered.Charts.Physical
open RingHeat

theorem fine_limit {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => mesh (n i)) atTop (𝓝 0) := by
  have h : Tendsto mesh atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact h.comp hn

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

section Steps
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {m : ℕ} {b : X → Fin m}

theorem block_mem (hb : Measurable b) (f : Fin m → ℝ) : MemLp (fun x => f (b x)) 2 μ :=
  MemLp.of_bound ((measurable_of_finite f).comp hb).aestronglyMeasurable (∑ j, ‖f j‖)
    (ae_of_all _ fun x => Finset.single_le_sum (f := fun j => ‖f j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (b x)))

def blockMap (μ : Measure X) [IsFiniteMeasure μ] (hb : Measurable b) :
    (Fin m → ℝ) →ₗ[ℝ] RingHeat.Space μ where
  toFun f := (block_mem hb f).toLp _
  map_add' f g := by rw [← MemLp.toLp_add]; rfl
  map_smul' c f := by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl

end Steps

section One
variable {P a hℓ hT} {n : ℕ} {C : ℝ} (Y : P.Folded a (P.smoothFactor ℓ hℓ hT) n C)

theorem Folded.lift_ae (u : Y.I → ℝ) :
    ⇑(up Y.cells u) =ᵐ[P.coordMeasure (P.smoothFactor ℓ hℓ hT)] fun x => u (Y.vertex x) := by
  filter_upwards [RingHeat.lift_ae Y.cells u] with x hx
  rw [up_apply, hx, Y.exact, sqrt_one, one_mul]
  rfl

end One

theorem folded_tight {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (Y : ∀ i, P.Folded a (P.smoothFactor ℓ hℓ hT) (n i) C) :
    Tight atTop fun i => solveOp (Y i).cells (Y i).valid := by
  intro ε hε
  let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
  obtain ⟨Q,r₀,hQ,hr₀,h⟩ := P.folded_blocks a hℓ hT C
  have hQ0 : 0 < Q := by linarith
  let r := min r₀ (ε/√Q)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  obtain ⟨m,b,hb,-,hp⟩ := h r hr (min_le_left _ _)
  refine ⟨LinearMap.range (blockMap μ hb), inferInstance, ?_⟩
  filter_upwards [(fine_limit hn).eventually (ge_mem_nhds hr)] with i hi x
  let u := solve (Y i).valid (down (Y i).cells x)
  let f (j : Fin m) := ⨍ y in {y | b y = j}, u ((Y i).vertex y) ∂μ
  refine ⟨blockMap μ hb f, ⟨f,rfl⟩, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  have h1 := hp (n i) hi (Y i) u
  have h2 : (Y i).G.energy u ≤ ‖x‖^2 :=
    (solve_energy (Y i).valid _).2.trans (down_sq (Y i).cells (Y i).valid x)
  have h3 : Q * r^2 ≤ ε^2 := by
    have h4 : r^2 ≤ (ε/√Q)^2 := pow_le_pow_left₀ hr.le (min_le_right _ _) 2
    rw [div_pow, sq_sqrt hQ0.le, le_div_iff₀ hQ0] at h4
    linarith
  rw [Heat.Kernel.sq_norm, mul_pow]
  refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul h3 h2 ((Y i).valid.energy_nn u) (by positivity)))
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (solveOp (Y i).cells (Y i).valid x) (blockMap μ hb f),
    (Y i).lift_ae u, (block_mem (μ := μ) hb f).coeFn_toLp] with y a1 a2 a3
  rw [a1, Pi.sub_apply]
  change ((up (Y i).cells u) y - (blockMap μ hb f) y)^2 = _
  rw [a2]
  change (_ - ((block_mem (μ := μ) hb f).toLp _) y)^2 = _
  rw [a3]

end Ordered.Charts.Physical
end
