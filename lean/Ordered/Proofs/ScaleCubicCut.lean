-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScalePairKernels

/-! The heat tail in the scale estimates agrees with the truncated resolvent, including the time-zero value. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b)

variable {P : ℝ → X × X → ℝ}

def tailKernel (n : ℕ) (s t : ℝ) := Thermal.tailResolvent (G n).mesh.G.kernel (1+s) t

def truncated (s t : ℝ) (n : ℕ) (z : X × X) :=
  tailKernel G n s t ((G n).cells.site z.1) ((G n).cells.site z.2)

def continuumTail (P : ℝ → X × X → ℝ) (s t : ℝ) :=
  Charts.Heat.resolventCut (fun u z => exp (-s*u) * P u z) t

theorem tail_identity (hs : 1 ≤ s) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (i j : (G n).I) :
    let B := (G n).mesh.concrete hs
    ResolventTail.value B.path B.heat s i j t = tailKernel G n s t i j := by
  let B := (G n).mesh.concrete hs
  let f := fun u => exp (-(1+s)*u) * (G n).mesh.G.kernel u i j
  have hc : Continuous f := (continuous_const.mul continuous_id).rexp.mul
    ((G n).mesh.heat.continuous_p i j)
  have he := ((G n).mesh.actual hs).equation
  let Y := ResolventTail.value B.path B.heat s i j
  have hd (u) (hu : u ∈ uIcc 0 t) : HasDerivAt (fun u => -Y u) (f u) u := by
    rw [uIcc_of_le ht] at hu
    have hh : HasDerivAt Y (-(f u)) u := ResolventTail.flow B.path he hs i j hu.1
    simpa using! hh.neg
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)
  have h0 : Y 0 = Thermal.freeResolvent (G n).mesh.G.kernel (1+s) i j :=
    (ResolventTail.init B.path he s i j).trans
      (congrFun (congrFun ((G n).shifted hs) i) j)
  change Y t = _
  rw [tailKernel,Thermal.tailResolvent_eq_sub (G n).mesh.heat (by linarith : 0 < 1+s) ht]
  change Y t = _ - ∫ u in (0:ℝ)..t, f u
  rw [eq,h0]
  ring

theorem tail_limit (hp : HeatLimit G P) (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    Strong (ν.prod ν) 1 (truncated G s t) (continuumTail P s t) := by
  let Q := fun n => (G n).cells
  let k := fun n u z => exp (-s*u) *
    (G n).mesh.G.kernel u ((Q n).site (z : X × X).1) ((Q n).site z.2)
  have hm (n : ℕ) : Measurable (fun z : (X × X) × ℝ => k n z.2 z.1) :=
    Measurable.mul (by fun_prop)
      ((Q n).measurable_time _ (G n).mesh.heat.continuous_p)
  have hc (u : ℝ) (hu : 0 < u) :
      Strong (ν.prod ν) 2 (fun n => k n u) (fun z => exp (-s*u)*P u z) := by
    have h := Cells.raw_heat Q (fun n => (G n).mesh.valid) (fun n => (G n).mesh.heat)
      hp.densities hu (hp.heat u hu)
    have he := (h.conv (by norm_num)).mul (Converges.const (ν.prod ν) (exp (-s*u)))
    refine (he.congr (fun n z => mul_comm _ _) (fun z => mul_comm _ _)).bounded_strong
      (M := a*(1+u^(-(3:ℝ)/2))) ?_
    intro n z
    have hx := (G n).mesh.heat.nonneg u hu.le ((Q n).site z.1) ((Q n).site z.2)
    unfold Cells.kernel
    rw [abs_of_nonneg (mul_nonneg (exp_pos _).le hx)]
    exact (mul_le_of_le_one_left hx (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hu.le))).trans
      ((G n).mesh.heat.heat_bound u hu _ _)
  have hb (n : ℕ) (u : ℝ) (hu : 0 < u) :
      (∫ z, ‖k n u z‖ ∂ν.prod ν) ≤ ν.real univ * (hp.D*1) := by
    simp only [k,norm_mul,Real.norm_of_nonneg (exp_pos _).le,integral_const_mul]
    exact (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hu.le))).trans
        ((Q n).heat_mass (G n).mesh.heat hp.pos (hp.lower n) hu)
  have he : truncated G s t = fun n => Charts.Heat.resolventCut (k n) t := by
    funext n z
    unfold truncated tailKernel Thermal.tailResolvent Charts.Heat.resolventCut k
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only [Q]
    rw [← mul_assoc,← exp_add,show -(1+s)*u = -1*u + -s*u by ring]
  rw [he]
  exact Charts.Heat.laplace_L1 k (fun u z => exp (-s*u)*P u z) hm
    (Measurable.mul (by fun_prop) hp.meas) hc hb ht

end Grid

end Ordered.ScaleEvolution
end
