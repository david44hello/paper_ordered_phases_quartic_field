-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeFourier

/-! Section 11. A bounded continuous time weight in the line cube.
Distribute the positive weight equally among the three Fourier
coefficients so the same absolute summability proof applies. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Real Finset Set
open scoped Topology
namespace Ordered.Longitude

structure Weight where
  k : ℝ → ℝ
  cont : Continuous k
  nonneg : ∀ t, 0 ≤ k t
  cap : ℝ
  upper : ∀ t, k t ≤ cap

namespace Weight

variable (a : Weight)

def root (t : ℝ) := a.k t ^ (((3:ℕ):ℝ)⁻¹)
def size := a.cap ^ (((3:ℕ):ℝ)⁻¹)

theorem root_cube (t : ℝ) : (a.root t)^3 = a.k t :=
  rpow_inv_natCast_pow (a.nonneg t) (by decide)

theorem continuous : Continuous a.root := a.cont.rpow_const (fun _ => Or.inr (by positivity))

theorem size_nn : 0 ≤ a.size := Real.rpow_nonneg ((a.nonneg 0).trans (a.upper 0)) _

theorem root_le (t : ℝ) : ‖a.root t‖ ≤ a.size := by
  rw [Real.norm_eq_abs,root,abs_of_nonneg (Real.rpow_nonneg (a.nonneg t) _)]
  exact Real.rpow_le_rpow (a.nonneg t) (a.upper t) (by positivity)

theorem grid_average {m : ℕ} (hm : 0 < m) (t : ℝ) (f : ℤ → ℝ) :
    Cube.gridAverage m (fun k => a.root t * f k) = a.k t * Cube.gridAverage m f := by
  rw [Cube.gridAverage_eq hm,Cube.gridAverage_eq hm,mul_sum,← a.root_cube t]
  exact sum_congr rfl fun _ _ => by unfold Cube.term; ring

theorem circle_average (s : Finset ℤ) (t : ℝ) (f : ℤ → ℝ) :
    Cube.circleAverage s (fun k => a.root t * f k) = a.k t * Cube.circleAverage s f := by
  rw [Cube.circleAverage_eq,Cube.circleAverage_eq,mul_sum,← a.root_cube t]
  exact sum_congr rfl fun _ _ => by unfold Cube.term; ring

end Weight

namespace Meridian
open Cube Module

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (M : Meridian E)
    {b R : ℝ} (a : Weight)

def weightedGrid (g : Grid b R) (x y : E) (u : ℝ) (k : ℤ) (t : ℝ) :=
  a.root (u+t) * M.gridLine g k t x y

def weightedLine (x y : E) (u : ℝ) (k : ℤ) (t : ℝ) :=
  a.root (u+t) * M.contLine k t x y

def weightedSize (R : ℝ) (x y : E) :=
  a.size * ((finrank ℝ E:ℝ) * ‖x‖ * ‖y‖ / (2*M.decay R))

theorem size_nn (hR : 0 < R) (x y : E) : 0 ≤ M.weightedSize a R x y := by
  have := M.decay_pos hR
  exact mul_nonneg a.size_nn (by positivity)

theorem weighted_bound (g : Grid b R) (x y : E) (u : ℝ) (k : ℤ) (hk : k ∈ basic g.m) (t : ℝ) :
    ‖M.weightedGrid a g x y u k t‖ ≤ M.weightedSize a R x y / width k *
        exp (-(M.decay R * width k) * |t|) := by
  rw [weightedGrid,norm_mul]
  exact (mul_le_mul (a.root_le _) (M.sharp_line_bound g hk t x y)
    (norm_nonneg _) a.size_nn).trans_eq (by unfold weightedSize; ring)

def gridWeighted (g : Grid b R) (x : ι → E) (w : ι → ℝ) (i : ι) (u : ℝ) :=
  2*π * ∑ j, w j * gridCube g (M.weightedGrid a g (x i) (x j) u)

def lineWeighted (x : ι → E) (w : ι → ℝ) (i : ι) (u : ℝ) :=
  2*π * ∑ j, w j * cube (fun r => total r = 0) (M.weightedLine a (x i) (x j) u)

variable {g : ℕ → Grid b R} (hm : Tendsto (fun i => (g i).m) atTop atTop)
include hm

theorem weighted_limit (x : ι → E) (w : ι → ℝ) (i : ι)
    {u : ℕ → ℝ} {t : ℝ} (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun l => M.gridWeighted a (g l) x w i (u l)) atTop
      (𝓝 (M.lineWeighted a x w i t)) := by
  have hr := (g 0).R_pos
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _
    (gridCube_limit hm (M.decay_pos hr) (M.size_nn a hr _ _) (fun n =>
      M.weighted_bound a (g n) (x i) (x j) (u n)) ?_))
  intro k s v hs
  exact (a.continuous.continuousAt.tendsto.comp (hu.add hs)).mul (M.tendsto_line hm k hs _ _)

end Meridian
end Ordered.Longitude
end
