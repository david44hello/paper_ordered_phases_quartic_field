-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCommonGrid

/-! Uniform variance estimates for a site coordinate at low scale. The constants depend only on the common volume, heat and coefficient bounds. -/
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
variable (H : Grid ν d a b)

def coeff (q : ℝ) (i : H.I) (k : H.I) := H.system.inc 0 q k * H.system.b k i

lemma read_site (q : ℝ) (i : H.I) (z : H.I → ℝ) :
    noiseMap H.system.b (H.system.inc 0 q) z i = Site.read 0 (H.coeff q i) z := by
  change (∑ k, (H.system.inc 0 q k*z k) • H.system.b k) i = _
  simp only [Site.read,zero_add,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coeff]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_sq (hq : 1 ≤ q) (i : H.I) :
    ∑ k, H.coeff q i k ^ 2 = H.mesh.valid.C i i - H.system.kernel q i i := by
  rw [← H.mass_one,Modes.kernel,Modes.kernel,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff,mul_pow,Modes.inc,sq_sqrt (sub_nonneg.mpr
    (IncGaussian.r_anti H.system le_rfl (zero_le_one.trans hq) k))]
  ring

def varianceCap (d a q : ℝ) := freeConst (Physical.allowance a d) * √q

theorem coeff_bound (hq : 1 ≤ q) (i : H.I) :
    ∑ k, H.coeff q i k ^ 2 ≤ varianceCap d a q := by
  let B := H.mesh.concrete (le_refl (1:ℝ))
  have hr := regular B.path B.a.heat rfl rfl
  rw [H.sum_sq hq]
  exact hr.change q hq i i

theorem diff_bound (hq : 1 ≤ q) (i j : H.I) :
    ∑ k, (H.coeff q i k-H.coeff q j k)^2 ≤ 4*varianceCap d a q := by
  have ht : ∑ k, (H.coeff q i k-H.coeff q j k)^2 ≤
      2 * ((∑ k, H.coeff q i k^2) + ∑ k, H.coeff q j k^2) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith only [sq_nonneg (H.coeff q i k + H.coeff q j k)]
  linarith only [ht,H.coeff_bound hq i,H.coeff_bound hq j]

end Grid

end Ordered.ScaleEvolution
end
