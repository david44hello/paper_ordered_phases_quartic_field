-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleCubicDensity

/-! Move the differentiated cubic to the common volume space. The continuous part of each finite graph is represented by heat evolution of the resolvent. -/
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

def heatTail (n : ℕ) (hq : 1 ≤ q) (t : ℝ) (i j : (G n).I) :=
  let B := (G n).mesh.concrete hq
  ResolventTail.value B.path B.heat q i j t

def kernelRate (n : ℕ) (hq : 1 ≤ q) (t : ℝ) (z : X × X) :=
  3 * (heatTail G n hq t ((G n).cells.site z.1) ((G n).cells.site z.2))^2 *
    (exp (-(1+q)*t) * volumeHeat G n t z)

theorem kernelRate_eq (n : ℕ) (hq : 1 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    kernelRate G n hq t = flowKernel G q t n := by
  funext z
  rw [kernelRate,heatTail,tail_identity G hq n ht,flowKernel,truncated]

theorem kernelRate_meas (n : ℕ) (hq : 1 ≤ q) :
    Measurable (fun z : (X × X) × ℝ => kernelRate G n hq z.2 z.1) := by
  let Q := (G n).cells
  let B := (G n).mesh.concrete hq
  have hc (i j : (G n).I) : Continuous (fun t => heatTail G n hq t i j) := by
    change Continuous (fun t => exp (-(1+q)*t) * TruePair.comp B.a.model.w (B.heat.H t) (B.path.C q) i j)
    unfold TruePair.comp
    exact (continuous_const.mul continuous_id).rexp.mul
      (continuous_finsetSum _ fun k _ => (continuous_const.mul (B.heat.diff i k).continuous).mul continuous_const)
  have hd : Measurable (fun z : X × X => densityPair G n z) :=
    Q.measurable_pair (fun i j => Q.density i * Q.density j)
  have hh := Q.measurable_time (G n).mesh.G.kernel (G n).mesh.heat.continuous_p
  exact (measurable_const.mul ((Q.measurable_time _ hc).pow_const 2)).mul
    (Measurable.mul (by fun_prop) ((hd.comp measurable_fst).mul hh))

def flowCap (d a : ℝ) := 24 * (freeConst (Physical.allowance a d))^2

theorem kernelRate_bound (n : ℕ) (hq : 1 ≤ q) {t : ℝ} (ht : t ∈ Ioc 0 q⁻¹)
    (z : X × X) :
    0 ≤ kernelRate G n hq t z ∧ kernelRate G n hq t z ≤
      (flowCap d a * t⁻¹) * volumeHeat G n t z := by
  let B := (G n).mesh.concrete hq
  let i := (G n).cells.site z.1
  let j := (G n).cells.site z.2
  have hv := regular B.path B.a.heat rfl rfl
  obtain ⟨h0,h1⟩ := ResolventTail.density_bound B.path ((G n).mesh.actual hq).equation hv hq ht i j
  have hd : 0 ≤ densityPair G n z := mul_nonneg
    ((G n).cells.density_pos (G n).mesh.valid i).le ((G n).cells.density_pos (G n).mesh.valid j).le
  have he : kernelRate G n hq t z = densityPair G n z * ResolventTail.density B.path B.heat q i j t := by
    change 3*(heatTail G n hq t i j)^2 * (exp (-(1+q)*t) *
      (densityPair G n z * B.heat.H t i j)) = _
    unfold ResolventTail.density
    change _ = densityPair G n z * (3*(heatTail G n hq t i j)^2 * (exp (-(1+q)*t) * B.heat.H t i j))
    ring
  rw [he]
  refine ⟨mul_nonneg hd h0,(mul_le_mul_of_nonneg_left h1 hd).trans_eq ?_⟩
  change densityPair G n z * (flowCap d a * (t⁻¹ * B.heat.H t i j)) =
    _ * (densityPair G n z * B.heat.H t i j)
  ring

end Grid

end Ordered.ScaleEvolution
end
