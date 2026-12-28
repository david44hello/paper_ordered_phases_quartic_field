-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeWeightedLimit
public import Ordered.Proofs.LongitudeWeighted

/-! The absolute Fourier bound works uniformly in the observation
time, including before taking the mesh limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set Finset
open scoped Topology

namespace Ordered.Longitude.Meridian
open Ordered.Longitude.Cube Module

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (M : Meridian E) {b R : ℝ} (a : Weight)

def cubeBound (R : ℝ) (x y : E) :=
  let s := M.decay R
  let H := M.weightedSize a R x y * exp (s*(4*π*R))
  ∑' r, (2*H^3/s) * (1/(denom r*rate r))

theorem weighted_cube_bound (g : Grid b R) (x y : E) (u : ℝ) :
    ‖gridCube g (M.weightedGrid a g x y u)‖ ≤ M.cubeBound a R x y := by
  have hs := M.decay_pos g.R_pos
  have he := cell_envelope g hs (M.size_nn a g.R_pos x y) (M.weighted_bound a g x y u)
  rw [gridCube_eq g _ hs he]
  have hh := mode_bound hs he (samples_measurable _ _) (fun r => r ∈ modes g.m)
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh
    (majorant_summable.mul_left _)
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hh
    (majorant_summable.mul_left _))

def weightedCap (R : ℝ) (x : ι → E) (w : ι → ℝ) :=
  ∑ i, |2*π| * ∑ j, |w j| * |M.cubeBound a R (x i) (x j)|

theorem grid_cap (g : Grid b R) (x : ι → E) (w : ι → ℝ) (i : ι) (u : ℝ) :
    |M.gridWeighted a g x w i u| ≤ M.weightedCap a R x w := by
  refine le_trans ?_ (single_le_sum (f := fun r => |2*π| *
    ∑ j, |w j| * |M.cubeBound a R (x r) (x j)|)
      (fun _ _ => mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => by positivity))
      (mem_univ i))
  rw [gridWeighted,abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => ?_)) (abs_nonneg _)
  rw [abs_mul,← Real.norm_eq_abs (gridCube ..)]
  exact mul_le_mul_of_nonneg_left
    ((M.weighted_cube_bound a g _ _ u).trans (le_abs_self _)) (abs_nonneg _)

theorem line_cap {g : ℕ → Grid b R} (hm : Tendsto (fun i => (g i).m) atTop atTop)
    (x : ι → E) (w : ι → ℝ) (i : ι) (u : ℝ) :
    |M.lineWeighted a x w i u| ≤ M.weightedCap a R x w :=
  le_of_tendsto (M.weighted_limit a hm x w i (tendsto_const_nhds (x := u))).abs
    (Eventually.of_forall fun l => M.grid_cap a (g l) x w i u)

end Ordered.Longitude.Meridian
end
