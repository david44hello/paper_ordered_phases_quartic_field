-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCubicIntegrand
public import Ordered.Proofs.ScaleCubicTrace

/-! The integrated kernel rate has an integrable upper bound in time at the singular endpoint. The site volumes are counted once on each vertex. -/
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

variable [IsProbabilityMeasure γ]
variable {U W : ∀ n, (G n).I → (G n).I → Ω → ℝ}

def heatWeight (n : ℕ) (t : ℝ) (i j : (G n).I) :=
  (G n).mesh.G.w i * (G n).mesh.G.w j * (G n).mesh.G.kernel t i j

lemma heat_total (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, ∑ j, heatWeight G n t i j ≤ d := by
  refine le_trans (le_of_eq ?_) (G n).mesh.vol
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [heatWeight,mul_assoc,← Finset.mul_sum,(G n).mesh.heat.markov t ht,mul_one]

def times (U W : ∀ n, (G n).I → (G n).I → Ω → ℝ) (n : ℕ)
    (i j : (G n).I) (z : Ω) := U n i j z * W n i j z

lemma test_bound {C D : ℝ} (hq : 1 ≤ q) (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 q⁻¹)
    (hc : 0 ≤ C)
    (hx : ∀ i j, Measurable (U n i j)) (hy : ∀ i j, Measurable (W n i j))
    (hX : ∀ i j, Integrable (fun z => U n i j z^2) γ ∧ (∫ z, U n i j z^2 ∂γ) ≤ C)
    (hY : ∀ i j, Integrable (fun z => W n i j z^128) γ)
    (hD : (∫ z, ∑ i, ∑ j, heatWeight G n t i j * W n i j z^128 ∂γ) ≤ D * √t) :
    (∫ z, ‖tested G (times G U W) hq n (z,t)‖ ∂γ) ≤
      flowCap d a * (d*(C+1)+D) * t^((1:ℝ)/256-1) := by
  have ht' := ht.1
  have hw (i j) : 0 ≤ heatWeight G n t i j :=
    mul_nonneg (mul_nonneg ((G n).mesh.valid.pos i).le ((G n).mesh.valid.pos j).le)
      ((G n).mesh.heat.nonneg t ht'.le i j)
  obtain ⟨hi,hb⟩ := Cubic.average ht' hw (heat_total G n ht'.le) hc hx hy hX hY hD
  have hm : Measurable (fun z => tested G (times G U W) hq n (z,t)) := by
    refine Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => ?_))
    change Measurable (fun z => (G n).mesh.G.w i * (G n).mesh.G.w j *
      (derivativeKernel G hq n t i j * (U n i j z * W n i j z)))
    exact Measurable.mul measurable_const (Measurable.mul measurable_const
      (Measurable.mul (hx i j) (hy i j)))
  have hn : 0 ≤ flowCap d a * t⁻¹ := by unfold flowCap; positivity
  refine (Cubic.bound hn hm hi ?_).trans ((mul_le_mul_of_nonneg_left hb hn).trans_eq ?_)
  · intro z
    simp only [tested,Scale.pair,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    let B := (G n).mesh.concrete hq
    have hr := regular B.path B.a.heat rfl rfl
    have he := ((G n).mesh.actual hq).equation
    obtain ⟨h0,h1⟩ := ResolventTail.density_bound B.path he hr hq ht i j
    have hp := mul_pos ((G n).mesh.valid.pos i) ((G n).mesh.valid.pos j)
    rw [abs_mul,abs_of_pos hp,abs_mul,abs_of_nonneg
      (show 0 ≤ derivativeKernel G hq n t i j from h0)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) hp.le).trans_eq ?_
    change _ * (flowCap d a * (t⁻¹ * (G n).mesh.G.kernel t i j) *
      |U n i j z * W n i j z|) = _
    unfold heatWeight
    ring
  · rw [Cubic.small,rpow_sub ht',rpow_one]
    ring

end Grid

end Ordered.ScaleEvolution
end
