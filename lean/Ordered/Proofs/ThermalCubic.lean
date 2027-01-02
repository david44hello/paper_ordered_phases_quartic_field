-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalOmitted

/-! Section 21. Periodization of the massive infinite cubic Green
function and the estimate on the sum outside the central cell. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace Ordered.Thermal.Rectangular
open Varying Ordered.LineWalk Ordered.FiniteParts

abbrev Triple := ℤ × ℤ × ℤ
abbrev Cell (N M L : ℕ) := ZMod N × ZMod M × ZMod L

variable {N M L : ℕ} [NeZero N] [NeZero M] [NeZero L] {ε u : ℝ}

def green (ε : ℝ) (v : Triple) :=
  ∫ u in Ioi (0:ℝ), exp (-1*u) * small ε u v.1 v.2.1 v.2.2

def axis (x : ZMod N) (j : ℤ) := x.valMinAbs + j*N

def lift (x : Cell N M L) (j : Triple) : Triple :=
  (axis x.1 j.1,axis x.2.1 j.2.1,axis x.2.2 j.2.2)

def kernel (ε u : ℝ) (v x : Cell N M L) :=
  prodHeat (TimeWalk.heat ε) (prodHeat (TimeWalk.heat ε) (TimeWalk.heat ε)) u v x

def periodic (ε : ℝ) (x : Cell N M L) := freeResolvent (kernel ε) 1 0 x

def integrand (ε u : ℝ) (v : Triple) :=
  exp (-1*u) * small ε u v.1 v.2.1 v.2.2

theorem green_nn (he : 0 < ε) (v : Triple) : 0 ≤ green ε v := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  exact mul_nonneg (exp_pos _).le (mul_nonneg (LineWalk.nonneg he hu.le _)
    (mul_nonneg (LineWalk.nonneg he hu.le _) (LineWalk.nonneg he hu.le _)))

theorem sum_heat (he : 0 < ε) (hu : 0 < u) (x : Cell N M L) :
    HasSum (fun j => integrand ε u (lift x j)) (exp (-1*u) * kernel ε u 0 x) := by
  have h1 := folded he hu x.1
  have h2 := folded he hu x.2.1
  have h3 := folded he hu x.2.2
  have h23 := h2.mul h3 (h2.summable.mul_of_nonneg h3.summable
    (fun _ => LineWalk.nonneg he hu.le _) (fun _ => LineWalk.nonneg he hu.le _))
  exact (h1.mul h23 (h1.summable.mul_of_nonneg h23.summable
    (fun _ => LineWalk.nonneg he hu.le _)
    (fun _ => mul_nonneg (LineWalk.nonneg he hu.le _) (LineWalk.nonneg he hu.le _)))).mul_left _

theorem measurable_int (he : 0 < ε) (v : Triple) :
    AEStronglyMeasurable (fun u => integrand ε u v) (volume.restrict (Ioi 0)) :=
  ((show Continuous (fun u => exp (-1*u)) by fun_prop).continuousOn.mul
    ((LineWalk.continuousOn_heat he _).mul
      ((LineWalk.continuousOn_heat he _).mul
        (LineWalk.continuousOn_heat he _)))).aestronglyMeasurable measurableSet_Ioi

structure Shape (N M L : ℕ) (ε : ℝ) : Prop where
  n : 2 ≤ N
  m : 2 ≤ M
  l : 2 ≤ L
  step : 0 < ε
  hp : 1 ≤ (N:ℝ)*ε
  hq : 1 ≤ (M:ℝ)*ε
  hr : 1 ≤ (L:ℝ)*ε

namespace Shape
variable (P : Shape N M L ε)
include P

theorem integrable (x : Cell N M L) :
    IntegrableOn (fun u => exp (-1*u) * kernel ε u 0 x) (Ioi (0:ℝ)) :=
  (prodHeat_is_MarkovHeatSemigroup (long_heat P.n P.step P.hp)
    (Spatial.rectangle P.m P.l P.step P.hq P.hr).heat).integrableOn_exp_p
    zero_lt_one 0 x le_rfl

theorem sum_green (x : Cell N M L) :
    HasSum (fun j => green ε (lift x j)) (periodic ε x) := by
  let f := fun j u => integrand ε u (lift x j)
  let g := fun u => exp (-1*u) * kernel ε u 0 x
  have hs : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), HasSum (fun j => f j u) (g u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact sum_heat P.step hu x
  refine hasSum_integral_of_dominated_convergence (F := f) (f := g) f
    (fun j => measurable_int P.step (lift x j)) ?_
    (hs.mono fun _ h => h.summable) ((P.integrable x).congr (hs.mono fun _ h => h.tsum_eq.symm)) hs
  intro j
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change 0 < u at hu
  have h : 0 ≤ f j u := mul_nonneg (exp_pos _).le
    (mul_nonneg (LineWalk.nonneg P.step hu.le _)
      (mul_nonneg (LineWalk.nonneg P.step hu.le _) (LineWalk.nonneg P.step hu.le _)))
  exact le_of_eq (Real.norm_of_nonneg h)

end Shape
end Ordered.Thermal.Rectangular
end
