-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsAverages
public import Ordered.Proofs.ChartsNet
public import Aesop.Main

/-!
# Intrinsic Voronoi partitions
Break ties measurably,
pass to equal cell masses off the bisectors, and prove shrinking and sampling.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set Metric

namespace Ordered.Charts

namespace Net

variable {X : Type*} [MetricSpace X] {h : ℝ} {s : Set X} (N : Net h s)

def rank := Fintype.equivFin N.centers

theorem first_exists (x : X) :
    ∃ i : N.centers, x ∈ N.cell i ∧ ∀ j : N.centers, x ∈ N.cell j → N.rank i ≤ N.rank j := by
  classical
  let t := Finset.univ.filter (fun i : N.centers => x ∈ N.cell i)
  obtain ⟨i, hi, hx⟩ := N.cells_cover x
  have ht : t.Nonempty := ⟨⟨i,hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  obtain ⟨j,hj,hmin⟩ := t.exists_min_image N.rank ht
  exact ⟨j,(Finset.mem_filter.mp hj).2,fun k hk =>
    hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩

def first (x : X) := (N.first_exists x).choose

theorem first_mem (x : X) : x ∈ N.cell (N.first x) := (N.first_exists x).choose_spec.1

theorem first_dist (x : X) : dist x (N.first x : X) < h :=
  mem_ball.mp (N.outer_ball _ (N.first_mem x))

theorem first_eq (i : N.centers) :
    {x | N.first x = i} = N.cell i \ ⋃ j : N.centers, ⋃ _ : N.rank j < N.rank i, N.cell j := by
  ext x
  have hm : ∀ j : N.centers, x ∈ N.cell j → N.rank (N.first x) ≤ N.rank j :=
    (N.first_exists x).choose_spec.2
  constructor
  · rintro (rfl : N.first x = i)
    refine ⟨N.first_mem x, ?_⟩
    intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨hl, hj⟩ := mem_iUnion.mp hj
    exact hl.not_ge (hm j hj)
  · rintro ⟨hi, he⟩
    apply N.rank.injective
    exact le_antisymm (hm i hi) (le_of_not_gt fun hlt =>
      he (mem_iUnion.mpr ⟨N.first x, mem_iUnion.mpr ⟨hlt,N.first_mem x⟩⟩))

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem first_measurable (i : N.centers) : MeasurableSet {x | N.first x = i} := by
  rw [first_eq]
  exact (N.cell_isClosed _).measurableSet.diff (MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => (N.cell_isClosed _).measurableSet)

def NoTies (μ : Measure X) : Prop :=
  ∀ᵐ x ∂μ, ∀ i j : N.centers, x ∈ N.cell i → x ∈ N.cell j → i = j

omit [BorelSpace X] in
theorem noTies_of_bisectors
    (hb : ∀ i j : N.centers, i ≠ j → μ {x | dist x (i : X) = dist x (j : X)} = 0) :
    N.NoTies μ := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases h : i = j
  · exact ae_of_all μ fun _ _ _ => h
  filter_upwards [compl_mem_ae_iff.mpr (hb i j h)] with x hx hi hj
  exact (hx (le_antisymm (hi j j.property) (hj i i.property))).elim

def partition (area : Set X → ℝ) (ht : N.NoTies μ) :
    Cells μ (N.mesh μ.real area) where
  site := N.first
  density _ := 1
  measurable := N.first_measurable
  mass i := by
    rw [one_mul]
    apply measureReal_congr
    filter_upwards [ht] with x hx
    exact ⟨fun hi => hx _ _ (N.first_mem x) hi, fun he => by
      change N.first x = i at he
      rw [← he]
      exact N.first_mem x⟩

omit [BorelSpace X] in
theorem positive [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (hh : 0 < h)
    (i : X) (hi : i ∈ N.centers) : 0 < μ.real (N.cell i) := by
  apply lt_of_lt_of_le _ (measureReal_mono ((ball_subset_closedBall).trans (N.inner_ball hi)))
  exact ENNReal.toReal_pos (measure_ball_pos μ i (half_pos hh)).ne' (measure_ne_top _ _)

variable {hs : ℕ → ℝ} {seed : ℕ → Set X} (L : ∀ n, Net (hs n) (seed n))

theorem shrinking (area : Set X → ℝ) (ht : ∀ n, (L n).NoTies μ)
    (hlim : Tendsto hs atTop (𝓝 0)) :
    Cells.Shrinking (fun n => (L n).partition area (ht n)) := by
  intro r hr
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hr))] with n hn
  intro x y hxy
  change (L n).first x = (L n).first y at hxy
  have hx := (L n).first_dist x
  rw [hxy] at hx
  have hy := (L n).first_dist y
  linarith [dist_triangle x ((L n).first y : X) y, dist_comm y ((L n).first y : X)]

theorem sample_limit [IsFiniteMeasure μ] (area : Set X → ℝ) (ht : ∀ n, (L n).NoTies μ)
    (hlim : Tendsto hs atTop (𝓝 0)) {f : X → ℝ} (hc : Continuous f)
    {a : ℕ → X → ℝ} (ha : TendstoUniformly a f atTop) :
    Converges μ (fun n x => a n ((L n).first x)) f := by
  apply sampled (t := id) (tN := fun n x => ((L n).first x : X))
    (aN := a) (a := f) (fun n => ((L n).partition area (ht n)).step
      (fun i => a n i.val)) hc _ ha
  apply ae_of_all
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  exact (dist_comm ..).trans_lt (((L n).first_dist x).trans hn)

end Net

end Ordered.Charts
