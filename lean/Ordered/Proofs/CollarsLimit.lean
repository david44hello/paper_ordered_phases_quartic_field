-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsChart
public import Ordered.Proofs.CollarsGlue

/-!
# Removing the mesh on the auxiliary tori

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Pressure

/-- Compactness supplies the fixed-H uniformity using only the limits
along converging parameter sequences in the compact ratio interval. -/
theorem fixed_uniform {H : ℝ} (hH : 2 ≤ H) (Φ : Flat) (W : ℕ → Mesh H)
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : ℕ → ℝ, (∀ n, a n ∈ ratios) →
      ∀ x ∈ ratios, Tendsto a atTop (𝓝 x) →
        Tendsto (fun i => (W (φ i)).pressure (a i)) atTop (𝓝 (Φ.P H x))) :
    TendstoUniformlyOn (fun i => (W i).pressure) (Φ.P H) atTop ratios := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hbad
  choose a ha hv using hbad
  obtain ⟨x,hx,ψ,hψ,hx'⟩ := isCompact_Icc.tendsto_subseq ha
  have ha' : Tendsto (a ∘ ψ) atTop (𝓝[ratios] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx',Eventually.of_forall fun i => ha _⟩
  have ht := (Φ.parameter H hH x hx).tendsto.comp ha'
  have hs := h (φ ∘ ψ) (hφ.comp hψ) (a ∘ ψ) (fun i => ha _) x hx hx'
  obtain ⟨i,hi⟩ := ((ht.dist hs).eventually (gt_mem_nhds (by rwa [dist_self] :
    dist (Φ.P H x) (Φ.P H x) < ε))).exists
  exact (hv (ψ i)).not_gt hi

/-- One cell per lattice site. No topology of the finite index set is
needed and null boundary cells can be assigned consistently to one side. -/
structure Cells {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (ι : Type) (ε : ℝ) where
  pick : Ω → ι
  measurable : ∀ i, MeasurableSet {x | pick x = i}
  volume : ∀ i, ν.real {x | pick x = i} = ε^3

namespace Cells

variable {Ω ι : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    [Fintype ι] {ε : ℝ} (L : Cells ν ι ε)

theorem quadrature (f : ι → ℝ) :
    Integrable (fun x => f (L.pick x)) ν ∧
      (∫ x, f (L.pick x) ∂ν) = ε^3 * ∑ i, f i := by
  classical
  let g := fun i => ({x | L.pick x = i} : Set Ω).indicator (fun _ => f i)
  have he : (fun x => f (L.pick x)) = fun x => ∑ i, g i x := by
    funext x
    simp [g,Set.indicator]
  have hi : ∀ i ∈ (Finset.univ : Finset ι), Integrable (g i) ν :=
    fun i _ => (integrable_const _).indicator (L.measurable i)
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show g i = _ from rfl, integral_indicator_const _ (L.measurable i), L.volume, smul_eq_mul]

end Cells

attribute [local instance] Mesh.nonzero

/-- Cell parametrization for a pair of flat tori. The change of variables
is purely geometric. It is tested against any continuous function
vanishing at the background, independently of pressure. -/
structure Sampling {H R w : ℝ} (U : Mask R w) (x : ℝ) (W : ℕ → Mesh H) where
  Ω : Type
  measurable : MeasurableSpace Ω
  ν : Measure Ω
  finite : IsFiniteMeasure ν
  cells : ∀ i, Cells ν (Site (W i).N) (W i).step
  a : Ω → ℝ
  b : Ω → ℝ
  left : ∀ᵐ y ∂ν, a y ∈ ratios ∧
    Tendsto (fun i => (W i).left.c ((cells i).pick y)) atTop (𝓝 (a y))
  right : ∀ᵐ y ∂ν, b y ∈ ratios ∧
    Tendsto (fun i => (W i).right.c ((cells i).pick y)) atTop (𝓝 (b y))
  jacobian : ∀ f : ℝ → ℝ, ContinuousOn f ratios → f 1 = 0 →
    (∫ y, f (a y) ∂ν) + (∫ y, f (b y) ∂ν) =
      ∫ t in Ioc 0 (period R), area R * profile R t ^ 3 * f (U.patch x t / profile R t)

namespace Sampling

variable {H R w x : ℝ} {U : Mask R w} {W : ℕ → Mesh H} (P : Sampling U x W)

attribute [local instance] measurable finite

theorem one (Φ : Flat) (f : P.Ω → ℝ) (c : ∀ i, Site (W i).N → ℝ)
    (hc : ∀ i j, c i j ∈ ratios)
    (hs : ∀ᵐ y ∂P.ν, f y ∈ ratios ∧
      Tendsto (fun i => c i ((P.cells i).pick y)) atTop (𝓝 (f y))) :
    Tendsto (fun i => (W i).step^3 * ∑ j, Φ.bulk (c i j)) atTop
      (𝓝 (∫ y, Φ.bulk (f y) ∂P.ν)) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn Φ.cont
  let F := fun i y => Φ.bulk (c i ((P.cells i).pick y))
  have h := fun i => (P.cells i).quadrature (fun j => Φ.bulk (c i j))
  have ht : Tendsto (fun i => ∫ y, F i y ∂P.ν) atTop (𝓝 (∫ y, Φ.bulk (f y) ∂P.ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun i => (h i).1.aestronglyMeasurable) (integrable_const _)
      (fun i => Eventually.of_forall fun y => hB _ (hc i _)) ?_
    filter_upwards [hs] with y hy
    exact (Φ.cont _ hy.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hy.2, Eventually.of_forall fun i => hc i _⟩)
  exact ht.congr fun i => (h i).2

include P in
theorem riemann (Φ : Flat) :
    Tendsto (fun i => (W i).bulkSum Φ) atTop
      (𝓝 (∫ t in Ioc 0 (period R), U.physical Φ x t)) := by
  have hl := P.one Φ P.a (fun i => (W i).left.c) (fun i => (W i).left.parameter) P.left
  have hr := P.one Φ P.b (fun i => (W i).right.c) (fun i => (W i).right.parameter) P.right
  have h := hl.add hr
  rw [P.jacobian Φ.bulk Φ.cont Φ.unit] at h
  simp only [Mask.physical,Φ.unit,sub_zero]
  exact h

end Sampling

end Ordered.Collars
