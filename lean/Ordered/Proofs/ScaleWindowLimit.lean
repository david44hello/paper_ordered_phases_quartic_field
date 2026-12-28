-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleBoundedAlgebra
public import Ordered.Proofs.ScaleCubicDensity
public import Ordered.Proofs.ScaleShiftWindow

/-! Convergence of each fixed window follows by subtracting the two positive-time tails. No convergence of the heat kernel at time zero is used. -/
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

open Along
variable {P : ℝ → X × X → ℝ}

lemma tail_bounded (hp : HeatLimit G P) (hs : 0 ≤ s) {t : ℝ} (ht : 0 < t) :
    Along.Bounded (ν.prod ν) (truncated G s t) := by
  refine ⟨continuumTail P s t,(tail_meas G hp s).comp measurable_prodMk_right,
    (tail_limit G hp hs ht.le).conv one_ne_zero,timeCap a s t,fun n z => ?_⟩
  unfold truncated tailKernel
  rw [abs_of_nonneg (Thermal.tailResolvent_nonneg (G n).mesh.heat ht.le _ _)]
  exact Thermal.tailResolvent_le_heat (G n).mesh.heat (by linarith : 1 ≤ 1+s) ht _ _

def layer (s : ℝ) (l n : ℕ) (x : X × X) :=
  Windows.shifted (G n).mesh.G.kernel s l ((G n).cells.site x.1) ((G n).cells.site x.2)

theorem layer_bounded (hp : HeatLimit G P) (hs : 0 ≤ s) (l : ℕ) :
    Along.Bounded (ν.prod ν) (layer G s l) := by
  cases l with
  | zero =>
    refine (tail_bounded G hp hs zero_lt_one).congr fun n z => ?_
    simp [truncated,tailKernel,Thermal.tailResolvent,layer,Windows.shifted,Windows.window]
  | succ l =>
    let u := Scale.radius (l+1)^2
    let v := Scale.radius l ^ 2
    have hu : 0 < u := pow_pos (Scale.radius_pos _) _
    have hv : 0 < v := pow_pos (Scale.radius_pos _) _
    have huv : u ≤ v := pow_le_pow_left₀ (Scale.radius_pos _).le
      (by have hl := Scale.radius_pos l; unfold Scale.radius at *; rw [pow_succ]; linarith) _
    refine ((tail_bounded G hp hs hu).sub (tail_bounded G hp hs hv)).congr fun n x => ?_
    unfold layer Windows.shifted truncated tailKernel Thermal.tailResolvent
    rw [Windows.Series.window_succ]
    have h := (G n).mesh.heat.integrableOn_exp_p (v := 1+s) (by positivity)
      ((G n).cells.site x.1) ((G n).cells.site x.2) hv.le
    have he := setIntegral_union (show Disjoint (Ioc u v) (Ioi v) from Set.Ioc_disjoint_Ioi_same)
      measurableSet_Ioi (Windows.shifted_int (G n).mesh.heat hs (l+1)
        ((G n).cells.site x.1) ((G n).cells.site x.2) |>.mono_set
          (by rw [Windows.Series.window_succ])) h
    rw [Ioc_union_Ioi_eq_Ioi huv] at he
    exact sub_eq_of_eq_add he

end Grid

end Ordered.ScaleEvolution
end
