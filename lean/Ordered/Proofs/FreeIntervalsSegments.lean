-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsRefinement
public import Ordered.Proofs.MeridianProcessLoop

/-! §23. The left-frozen constant segment approximation. The spectral
trace of each constant interval is a hypothesis here. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

namespace Flow.Regular
variable {F : Flow S ν} {V : ℝ → Energy S} (G : F.Regular V) {a b : ℝ}

def grid (h : a < b) (m : ℕ) : Pressure.Mesh a b where
  t := node a b m
  m := m+1
  mono := monotone_nat_of_le_succ fun i => (node_lt h m i).le
  start := node_zero _ _ _
  stop := node_end _ _ _

theorem grid_refines (h : a < b) : Pressure.Mesh.Refines (grid h) := by
  intro δ hδ
  have hw : Tendsto (width a b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [hw.eventually (gt_mem_nhds hδ)] with m hm
  intro i _
  exact (node_width a b m i).trans_lt hm

def segment (a b : ℝ) (m i : ℕ) :=
  F.U (G.frozen (node a b m i)) (node a b m i) (node a b m (i+1))

def innerStep (V : ℝ → Energy S) (h : a < b) (m n i : ℕ) :=
  Mesh.product (fun _ => V (node a b m i)) (node a b m i) (sub_pos.mpr (node_lt h m i)) n

omit [IsProbabilityMeasure μ] in
theorem positive (h : a < b) (m i : ℕ) : 0 < (grid h m).width i :=
  sub_pos.mpr (node_lt h m i)

theorem inner_limit (h : a < b) (m j : ℕ) :
    Tendsto (fun n => chain (innerStep V h m n) j) atTop (𝓝 (chain (G.segment a b m) j)) := by
  induction j with
  | zero => exact tendsto_const_nhds
  | succ j ih =>
    exact ih.mul (F.convergence (G.frozen (node a b m j)) (node_lt h m j)).2

theorem formula (F : Flow S ν) (V : ℝ → Energy S) (h : a < b) (m n j : ℕ) :
    F.Formula a (node a b m j)
      (fun x => Real.exp (-(∑ i ∈ Finset.range j,
        action (F.sample V (node a b m i)) (node a b m i) (node a b m (i+1)) n x)))
      (chain (innerStep V h m n) j) := by
  induction j with
  | zero => simpa [chain] using F.identity a
  | succ j ih =>
    simp only [Finset.sum_range_succ,neg_add,Real.exp_add]
    exact ih.mul (F.sampled (fun _ => V (node a b m j)) (node_lt h m j) n)

theorem inner_eq (h : a < b) (n : ℕ → ℕ) (m : ℕ) :
    chain (innerStep V h m (n m)) (m+1) = F.weighted h (G.path h n m)
      (G.mem h n (one_le h) ENNReal.ofReal_ne_top m) := by
  have he := formula F V h m (n m) (m+1)
  rw [node_end] at he
  exact he.identify (W := G.path h n m) h _

theorem diagonal_limit (h : a < b) (n : ℕ → ℕ) :
    Tendsto (fun m => chain (innerStep V h m (n m)) (m+1)) atTop (𝓝 (F.U G.profile a b)) := by
  have hc := (F.law h).convergence (G.profile.exactWeight h) (conjugate h) (F.free_moment h)
    (G.profile.mem_weight h (one_le h) ENNReal.ofReal_ne_top) (G.path h n)
    (G.mem h n (one_le h) ENNReal.ofReal_ne_top)
    (G.converge h n (one_le h) ENNReal.ofReal_ne_top)
  rw [F.eq_transfer G.profile h]
  exact hc.2.congr (fun m => (G.inner_eq h n m).symm)

/-- Norm convergence of products of actual constant-profile operators. -/
theorem segments_limit (h : a < b) :
    Tendsto (fun m => chain (G.segment a b m) (m+1)) atTop (𝓝 (F.U G.profile a b)) := by
  have hx (m : ℕ) := (Metric.tendsto_nhds.mp (G.inner_limit h m (m+1))
    (1 / ((m:ℝ)+1)) (by positivity)).exists
  choose n hn using hx
  refine (G.diagonal_limit h n).congr_dist ?_
  exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hn m).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat)

variable {R : ℝ} {D : Traces}

/-- Only a single frozen coefficient is seen by this assertion. -/
def ConstantTrace (G : F.Regular V) (R : ℝ) (D : Traces) : Prop :=
  ∀ a b, 0 ≤ a → a < b → b ≤ halfTime R →
    HasSum (fun i => singular (F.U (G.frozen a) a b) i ^ (halfTime R / (b-a)))
      (D.short (rise R a))

def segments (ht : G.ConstantTrace R D) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ halfTime R) :
    ConstantSegments D R a b (F.U G.profile a b) where
  partitions := grid h
  refines := grid_refines h
  widths m i _ := positive h m i
  segment := G.segment a b
  convergence := G.segments_limit h
  trace m i hi := by
    have hc := cell_subset h (show i < m+1 from hi)
    have hx := node_lt h m i
    exact ht _ _ (ha.trans (hc ⟨le_rfl,hx.le⟩).1) hx ((hc ⟨hx.le,le_rfl⟩).2.trans hb)

theorem schatten (ht : G.ConstantTrace R D) (hR : 0 < R) (ha : 0 ≤ a)
    (h : a < b) (hb : b ≤ halfTime R) :
    SchattenBound (F.U G.profile a b) (halfTime R / (b-a)) (D.cost R a b) :=
  (G.segments ht ha h hb).schatten hR ha h hb

end Flow.Regular

end Ordered.MeridianApprox.FreeIntervals
end
