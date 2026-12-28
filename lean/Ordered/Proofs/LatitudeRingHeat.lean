-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeCommonGeometry
public import Ordered.Proofs.LatitudeRingHeatFamily

/-! Section 16, the ring graph. The heat family of the metric Laplacian on
the coordinate box, and convergence of the transformed ring heat to it in
operator norm at every positive time. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical

variable (P : Physical)

/-- A measurable heat semigroup of bounded kernels, strongly continuous at zero. -/
structure HeatFamily (F : Factor P) where
  kernel : ℝ → Heat.Kernel Coordinates
  measurable : Measurable (fun x : (Coordinates × Coordinates) × ℝ => (kernel x.2).val x.1)
  half : ∀ s > 0, ((kernel s).mix (kernel s) (P.coordMeasure F)).val = (kernel (s+s)).val
  motion : ScaleEvolution.Grid.Motion (P.coordMeasure F) (fun t => (kernel t).val)

section Limit
open RingHeat

/-- A semigroup with an exact kernel, as an evolution started from the identity. -/
def motion_of {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (h : Semigroup T) (K : Exact T) :
    ScaleEvolution.Grid.Motion μ (fun t => (K.kernel t).val) where
  apply t v := if 0 < t then T t v else v
  value t ht v := by
    have h1 := K.represents t ht v (Lp.memLp v)
    rw [Lp.toLp_coeFn] at h1
    simpa only [ht, ite_true] using h1
  zero v := by simp
  continuous v := by
    intro s hs
    rcases (mem_Ici.mp hs).eq_or_lt with he | hp
    · subst he
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
      simp only [lt_irrefl, ite_false]
      refine (h.zero v).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Ioi] at ht
      simp only [ht, ite_true]
    · apply ContinuousAt.continuousWithinAt
      refine ((h.continuousOn v).continuousAt (Ioi_mem_nhds hp)).congr ?_
      filter_upwards [Ioi_mem_nhds hp] with t ht
      rw [mem_Ioi] at ht
      simp only [ht, ite_true]

theorem limit_sections {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
    {T : ℝ → RingHeat.Space (vol P hℓ hT) →L[ℝ] RingHeat.Space (vol P hℓ hT)}
    (hl : ∀ t > 0, Tendsto (fun p => heat P hℓ hT t p) fine (𝓝 (T t))) (t : ℝ) (ht : t > 0) :
    ∃ k C, Sections (T t) k C := by
  have hp (n : ℕ) := P.chart_heat hℓ hT (diagonal n).2.1 (diagonal n).1.2.1 (diagonal n).1.2.2
  exact sections_limit (fun n => ringCells P hℓ hT (diagonal n))
    (fun n => ringValid P hℓ hT (diagonal n))
    (fun n i => (hp n).heat_bound _ (add_pos ht ht) i i)
    (fun n i => (P.partition_bounds hℓ hT i).2)
    (fun n => (ringCells P hℓ hT (diagonal n)).size_bound (ringValid P hℓ hT (diagonal n)) (hp n)
      (P.chart_volume hℓ hT (by have := (diagonal n).2.1; omega)) (half_pos ht))
    ((hl _ (half_pos ht)).comp diagonal_fine) ((hl t ht).comp diagonal_fine)

/-- One limit for all sequences of ring graphs whose three meshes go to zero. -/
theorem exists_heat {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period) :
    ∃ S : P.HeatFamily (P.smoothFactor ℓ hℓ hT),
      ∀ (n m N : ℕ → ℕ) [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)],
        (∀ r, 2 ≤ n r) → Tendsto n atTop atTop → Tendsto m atTop atTop → Tendsto N atTop atTop →
        P.HeatApproximation hℓ hT n m N S.kernel := by
  obtain ⟨T,hs,hl⟩ := exists_semigroup P hℓ hT
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : MeasurableSpace.CountablyGenerated Coordinates := inferInstance
  have : IsSeparable (vol P hℓ hT) := inferInstance
  have hsc : SecondCountableTopology (Lp ℝ 2 (vol P hℓ hT)) := Lp.SecondCountableTopology
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 (vol P hℓ hT)) := inferInstance
  obtain ⟨K⟩ := exact_kernel hs (P.limit_sections hℓ hT hl)
  refine ⟨⟨K.kernel,K.measurable,K.half,motion_of hs K⟩, ?_⟩
  intro n m N _ _ _ hn hn' hm' hN' t ht
  let p (r : ℕ) : Counts := ⟨(n r,m r,N r), hn r, NeZero.pos _, NeZero.pos _⟩
  have hp : Tendsto p atTop fine := fine_iff.mpr ⟨hn',hm',hN'⟩
  refine ⟨fun r => ‖heat P hℓ hT t (p r) - T t‖, ?_, fun r => ?_⟩
  · simpa using (((hl t ht).comp hp).sub_const (T t)).norm
  · exact (heat_represents (ringCells P hℓ hT (p r)) (ringValid P hℓ hT (p r)) t).difference
      (K.represents t ht)

end Limit

end Ordered.Charts.Physical
end
