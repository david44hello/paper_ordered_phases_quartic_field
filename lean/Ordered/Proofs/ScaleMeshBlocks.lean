-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleMeshRealize
public import Ordered.Proofs.ScaleWindowSeries
public import Ordered.Proofs.ScaleWindowJump

/-! Use the same heat-time slices on both sides at the reference mass. This keeps the entire block constant independent of the stopping scale. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ m : ℝ}

namespace Physical
open Charts TruePair
variable {a b : ℝ}

namespace Data
variable (F : Data I d a b)

lemma sum (i j : I) : HasSum (fun n => Windows.slice F.G.kernel n i j) (F.valid.C i j) := by
  rw [← Mesh.Valid.free_eq F.heat F.valid]
  exact Windows.series F.heat i j

lemma jump (n : ℕ) : Scale.triple F.G.w (fun i j k => Windows.slice F.G.kernel n j k *
    (F.valid.C i j-F.valid.C i k)^2) ≤ allowance a d * Scale.radius n ^ 3 := by
  have ha := F.heat.hA₀
  have hp := Scale.radius_pos n
  have h (i : I) := Windows.jump F.heat n i
  simp only [Mesh.Valid.free_eq F.heat F.valid] at h
  have hb : (∑ i, F.G.w i) * (100*a*Scale.radius n ^ 3) ≤ allowance a d * Scale.radius n ^ 3 := by
    refine (mul_le_mul_of_nonneg_right F.vol (by positivity : 0 ≤ 100*a*Scale.radius n^3)).trans ?_
    rw [← mul_assoc,mul_comm d]
    exact mul_le_mul_of_nonneg_right F.slack.2.2.2.2 (by positivity)
  refine le_trans ?_ hb
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h i) (F.valid.pos i).le)
  simp only [Scale.pair,Finset.mul_sum,mul_assoc]

def blocks_of_energy
    (hd : ∀ n, Scale.pair F.G.w (fun i j => Windows.slice F.G.kernel n i j *
      (F.k i-F.k j)^2) ≤ 32*F.G.energy F.k*Scale.radius n^4) :
    F.graph.HeatBlocks (allowance a d) where
  C₁ := Windows.slice F.G.kernel
  K₁ := Windows.slice F.G.kernel
  one := le_trans (by norm_num : (1:ℝ) ≤ 4) F.slack.1
  sizes := F.bounds
  sumC := F.sum
  sumK := F.sum
  small := Windows.nonneg F.heat
  le _ _ _ := le_rfl
  symm := Windows.symm F.heat
  sup n i j := (Windows.sup F.heat n i j).trans
    (div_le_div_of_nonneg_right F.slack.2.1 (Scale.radius_pos n).le)
  row n i := (Windows.row F.heat n i).trans (mul_le_mul_of_nonneg_right F.slack.1 (sq_nonneg _))
  loss n i j := by
    rw [sub_self]
    exact mul_nonneg (mul_nonneg F.bounds.nonneg (sq_nonneg _)) (Windows.nonneg F.heat n i j)
  qBound i j := by
    simp only [Scale.Graph.Q,graph,Mesh.scale,sub_self]
    exact F.bounds.nonneg
  var i j := by simp [Scale.Graph.covDiff,Scale.Graph.D,Scale.Graph.Q,graph,Mesh.scale]
  diff n := (hd n).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left F.energy (by norm_num : (0:ℝ) ≤ 32)).trans F.slack.2.2.2.1)
    (by positivity))
  qDiff n := by
    have hr := Scale.radius_pos n
    have ht := F.bounds.nonneg
    simp only [Scale.Graph.covDiff,Scale.Graph.D,Scale.Graph.Q,graph,Mesh.scale,
      sub_self,add_zero,mul_zero,Scale.pair,Finset.sum_const_zero]
    positivity
  kDiff := F.jump

end Data

end Physical

end Ordered.ScaleEvolution
end
