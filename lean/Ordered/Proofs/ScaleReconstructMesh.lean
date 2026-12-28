-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleMeshGraph

/-! The graph built from the volume Laplacian has exactly the original generator and heat densities. Uniqueness is by duality with the backward equation. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Thermal

namespace Physical
variable {w : I → ℝ} {L : I → I → ℝ} {p : ℝ → I → I → ℝ} {a : ℝ}

def meshOf (w : I → ℝ) (L : I → I → ℝ) : Mesh I := ⟨w,PhysicalSpin.bond w L⟩

lemma mesh_valid (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) :
    (meshOf w L).Valid :=
  ⟨hw,fun i j => PhysicalSpin.bond_symm hL j i,PhysicalSpin.bond_nonneg hw hL⟩

lemma original_lap (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (x : I → ℝ) (i : I) :
    (meshOf w L).lap x i = matAct L x i := by
  erw [Mesh.lap,div_eq_iff (hw i).ne',mul_comm]
  exact (Laplacian.action (PhysicalSpin.laplacian hw hL) i x).symm

theorem original_matrix [DecidableEq I] (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) :
    (meshOf w L).matrix = L := by
  funext i j
  have he := ((meshOf w L).matrix_action (e j) i).trans (original_lap hw hL _ i)
  simpa [matAct,e,Pi.single_apply] using he

theorem original_heat [DecidableEq I] (h : MarkovHeatSemigroup w L p a) :
    (meshOf w L).kernel = p := by
  let G := meshOf w L
  have hv : G.Valid := mesh_valid h.hω h.hL
  funext t i j
  have hi : (fun k => p 0 k j) = G.delta j := by
    funext k
    erw [h.p_zero,← G.kernel_zero k j,hv.kernel_symm 0,Mesh.kernel,G.flow_zero]
  have hd (s : ℝ) (k : I) : HasDerivAt (fun t => p t k j)
      (-G.lap (fun u => p s u j) k) s := by
    rw [original_lap h.hω h.hL]
    exact h.hasDeriv k j s
  have he := hv.flow_unique (fun t k => p t k j) hd t i
  rw [hi] at he
  exact (hv.kernel_symm t i j).trans he.symm

theorem original_markov [DecidableEq I] (h : MarkovHeatSemigroup w L p a) (hac : a ≤ c) :
    MarkovHeatSemigroup w (meshOf w L).matrix (meshOf w L).kernel c := by
  rw [original_matrix h.hω h.hL,original_heat h]
  exact { h with
    hA₀ := h.hA₀.trans_le hac
    heat_bound := fun t ht i j => (h.heat_bound t ht i j).trans
      (mul_le_mul_of_nonneg_right hac (by positivity)) }

end Physical

end Ordered.ScaleEvolution
end
