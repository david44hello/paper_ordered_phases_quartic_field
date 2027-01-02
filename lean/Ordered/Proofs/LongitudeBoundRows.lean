-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeBoundShell
public import Ordered.Proofs.LongitudeBoundMode

@[expose] public section
noncomputable section

namespace Ordered.Longitude

open Filter Topology Finset Real

/-! ## Uniform row bounds from the concrete cutoff covariance -/

open MeasureTheory Module

namespace GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction} (F : GaussianSites T X)

theorem mean_product (t u : T) :
    Mean X.μ (fun z => F.φ z t * F.φ z u) (F.selfCov t u) := by
  have h := F.pair t u
  refine ((((h.moment 1 1 2).sub (h.left 2)).sub (h.right 2)).scale (1/2)).congr
    (fun z => by ring) ?_
  unfold selfCov
  norm_num [gaussMoment]
  ring

/-- From joint measurability of the field, even if no sigma algebra was
specified on the discrete ring or on a mode label. -/
theorem measurable_row (t : T) : Measurable (F.selfCov t) := by
  have hf : Measurable (fun z => F.φ z t) :=
    F.field_meas.comp (measurable_id.prodMk measurable_const)
  have hp : Measurable (fun p : X.Ω × T => F.φ p.1 t * F.φ p.1 p.2) :=
    (hf.comp measurable_fst).mul F.field_meas
  have he : F.selfCov t = fun u => ∫ z, F.φ z t * F.φ z u ∂X.μ :=
    funext fun u => (F.mean_product t u).value.symm
  rw [he]
  exact hp.stronglyMeasurable.integral_prod_left'.measurable

end GaussianSites

namespace Row

variable {E ι T : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [MeasurableSpace T] {ν : Measure T} {G : Rings T ι E} {M : Meridian E}
  {U : ℕ → Interaction} {Y : Interaction} {b R P : ℝ} {g : ℕ → Grid b R}

theorem entry_symm (q : ℝ) (a : Fin (finrank ℝ E) → ℝ) (x y : E) :
    M.entry q a y x = M.entry q a x y := by
  unfold Meridian.entry
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm y, real_inner_comm (M.vec q i) x]
  ring

theorem symmetric {X : Interaction} {F : GaussianSites T X} {n : ℕ} {g : Grid b R}
    (h : G.OnGrid M g P n F) (t u : T) : F.selfCov t u = F.K t u := by
  have he : F.K u t = F.K t u := by
    rw [h.K, h.K]
    unfold Meridian.gridCov
    refine sum_congr rfl fun k _ => ?_
    rw [abs_sub_comm, ← neg_sub (Cube.cell _ (G.angle t)), mul_neg, cos_neg]
    unfold Meridian.gridLoop
    rw [entry_symm (x := G.x (G.ring t))]
  rw [GaussianSites.selfCov, he]
  ring

def spatialSize (G : Rings T ι E) : ℝ := ∑ r, ‖G.x r‖

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace T] in
theorem spatial_le (G : Rings T ι E) (t : T) : ‖G.x (G.ring t)‖ ≤ spatialSize G :=
  single_le_sum (f := fun r => ‖G.x r‖) (fun _ _ => norm_nonneg _) (mem_univ _)

variable (W : G.Realizes M ν g P U Y)

theorem grid_shells (ht : Time ν G.time P) (i : ℕ) :
    Shells G.time P (33 * size M P R (spatialSize G)) (M.decay R)
      (fun n => (W.grid n i).selfCov) := by
  refine ⟨mul_nonneg (by norm_num) (size_nonneg M ht.pos (g i).R_pos _),
    M.decay_pos (g i).R_pos, fun n t => (W.grid n i).measurable_row t, ?_, ?_⟩
  · intro t u
    rw [symmetric (W.grid_data 0 i), (W.grid_data 0 i).K]
    exact base_bound M (g i) ht.pos (ht.range t) (ht.range u) _ (spatial_le G t) (spatial_le G u)
  · intro n t u
    rw [symmetric (W.grid_data (n+1) i), symmetric (W.grid_data n i),
      (W.grid_data (n+1) i).K, (W.grid_data n i).K]
    exact step_bound M (g i) ht.pos (ht.range t) (ht.range u) _ (spatial_le G t) (spatial_le G u) n

theorem limit_shells (hm : Tendsto (fun i => (g i).m) atTop atTop) (ht : Time ν G.time P) :
    Shells G.time P (33 * size M P R (spatialSize G)) (M.decay R)
      (fun n => (W.limit n).selfCov) := by
  have h (n : ℕ) (t u : T) :
      Tendsto (fun i => (W.grid n i).selfCov t u) atTop (𝓝 ((W.limit n).selfCov t u)) := by
    have hc := (W.fixed hm ht.pos n).conv
    exact ((hc.K t u).add (hc.K u t)).div_const 2
  refine ⟨(grid_shells W ht 0).amplitude,(grid_shells W ht 0).decay,
    fun n t => (W.limit n).measurable_row t,?_,?_⟩
  · exact fun t u => le_of_tendsto (h 0 t u).abs
      (Eventually.of_forall fun i => (grid_shells W ht i).base t u)
  · exact fun n t u => le_of_tendsto ((h (n+1) t u).sub (h n t u)).abs
      (Eventually.of_forall fun i => (grid_shells W ht i).step n t u)

theorem uniform_rows [IsProbabilityMeasure ν] (hm : Tendsto (fun i => (g i).m) atTop atTop)
    (ht : Time ν G.time P) :
    ∃ H, ∀ n, 1 ≤ n → ∀ m, n ≤ m →
      (∀ i, (W.grid m i).Rows (W.grid n i) ν ((1/2:ℝ)^n) H) ∧
      (W.limit m).Rows (W.limit n) ν ((1/2:ℝ)^n) H :=
  ⟨1 + 3 * rowConstant (33 * size M P R (spatialSize G)) P (M.decay R), fun _ _ _ hnm =>
    ⟨fun i => (grid_shells W ht i).rows ht hnm, (limit_shells W hm ht).rows ht hnm⟩⟩

end Row

end Ordered.Longitude
