-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatCoordinates

/-!
# Mesh diameter with time and longitude taken modulo their periods
The cost of the
coordinate path bounds its endpoint distance in the quotient.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Ordered.Charts

namespace AxisCells

def separation (T x y : ℝ) :=
  min |rep T x - rep T y| (T - |rep T x - rep T y|)

variable {T x y : ℝ} {N : ℕ} [NeZero N]

theorem tick_span (hT : 0 < T) (he : tick T N x = tick T N y) :
    separation T x y ≤ T / N := by
  have hh := count_bounds hT N x
  have hk := count_bounds hT N y
  have h1 := abs_le.mp hh.2
  have h2 := abs_le.mp hk.2
  have hw := congrArg ZMod.val he
  have hn := (step hT N).2.2
  have he' : count T N x = count T N y ∨
      (count T N x = 0 ∧ count T N y = N) ∨ (count T N y = 0 ∧ count T N x = N) := by
    rcases index_eq hT N x with a | ⟨a,b⟩ <;>
      rcases index_eq hT N y with c | ⟨c,d⟩ <;> omega
  unfold separation
  rcases he' with e | ⟨e,d⟩ | ⟨e,d⟩
  · rw [e] at h1
    apply min_le_of_left_le
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  · rw [e,Nat.cast_zero,zero_mul] at h1
    rw [d,hn] at h2
    exact min_le_of_right_le (by linarith [neg_le_abs (rep T x - rep T y),h1.2,h2.1])
  · rw [e,Nat.cast_zero,zero_mul] at h2
    rw [d,hn] at h1
    exact min_le_of_right_le (by linarith [le_abs_self (rep T x - rep T y),h2.2,h1.1])

theorem band_span (hT : 0 < T) (he : band T N x = band T N y) :
    |rep T x - rep T y| ≤ T / N := by
  have h (z : ℝ) : rep T z ∈ Ico ((band T N z).val * (T/N))
      (((band T N z).val + 1 : ℝ) * (T/N)) := by
    rw [← band_cell hT]
    refine ⟨?_,rep_mem hT z⟩
    change band T N (rep T z) = _
    unfold band
    rw [rep_eq (rep_mem hT z)]
  have hx := h x
  have hy := h y
  rw [he] at hx
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

end AxisCells

namespace Physical

open AxisCells

variable (P : Physical)

/-- Time displacement, meridian travel, and an upper bound on the
longitude arc length on any of the latitudes. -/
def pathCost (x y : Coordinates) :=
  separation P.period x.1 y.1 +
    |rep P.latLength x.2.1 - rep P.latLength y.2.1| +
    P.R * separation (2*π) x.2.2 y.2.2

def maxCost (n m N : ℕ) := P.dt N + Latitude.width P.R n + P.R * Latitude.longitude m

theorem cell_span {n m N : ℕ} [NeZero n] [NeZero m] [NeZero N] {x y : Coordinates}
    (he : P.label n m N x = P.label n m N y) :
    P.pathCost x y ≤ P.maxCost n m N := by
  have ht := congrArg Prod.fst he
  have hs := congrArg (fun i => i.2.1) he
  have hl := congrArg (fun i => i.2.2) he
  exact add_le_add
    (add_le_add (tick_span (N := N) P.period_pos ht) (band_span (N := n) P.latLength_pos hs))
    (mul_le_mul_of_nonneg_left (tick_span (T := 2*π) (N := m) (by positivity) hl) P.radius_pos.le)

theorem maxCost_limit {n m N : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop) (hN : Tendsto N atTop atTop) :
    Tendsto (fun r => P.maxCost (n r) (m r) (N r)) atTop (𝓝 0) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat P.period).comp hN
  have hs := (tendsto_const_div_atTop_nhds_zero_nat (π*P.R)).comp hn
  have hl := (tendsto_const_div_atTop_nhds_zero_nat (2*π)).comp hm
  simpa using! (ht.add hs).add (hl.const_mul P.R)

/-- This statement uses no metric on the fundamental box, which would
give the wrong diameter at the time seam. A map into any common metric
space with the stated path estimate gives shrinking cells. -/
theorem shrinking_image {Y : Type*} [MetricSpace Y] (map : Coordinates → Y)
    {B : ℝ} (hB : 0 ≤ B) (he : ∀ x y, dist (map x) (map y) ≤ B * P.pathCost x y)
    {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) (hN : Tendsto N atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in atTop, ∀ x y, P.label (n r) (m r) (N r) x = P.label (n r) (m r) (N r) y →
      dist (map x) (map y) < δ := by
  have ht := (P.maxCost_limit hn hm hN).const_mul B
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with r hr
  intro x y hxy
  exact ((he x y).trans (mul_le_mul_of_nonneg_left (P.cell_span hxy) hB)).trans_lt hr

end Physical

end Ordered.Charts
