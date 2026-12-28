-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGraphData
public import Ordered.Proofs.ProfileBuiltFlow

/-! The spectral modes of a Markov heat semigroup on a finite graph. Every resolvent from mass one on is the kernel of the same modes. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Ordered.Profile.Built.Coef
open Thermal

variable {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {L : I → I → ℝ}
  {T : ℝ → I → I → ℝ} {A₀ : ℝ}

def bond (w : I → ℝ) (L : I → I → ℝ) (i j : I) : ℝ := if i = j then 0 else -(w i * L i j)

theorem bonds (h : MarkovHeatSemigroup w L T A₀) : TruePair.Laplacian.Bonds (bond w L) L w :=
  ⟨h.hω,h.hL.row_sum_zero,fun i j hij => by simp [bond,hij]⟩

/-- The spin model whose free covariance is the resolvent at mass v. -/
def model (h : MarkovHeatSemigroup w L T A₀) (v : ℝ) (hv : 0 < v) (w' : I → ℝ)
    (hw : w' = fun i => v * w i) : TruePair.Model I where
  J := bond w L
  w := w'
  r _ := 0
  l _ := 1
  C := freeResolvent T v
  bonds i j := by
    unfold bond
    split_ifs with hij
    · exact le_rfl
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (h.hω i).le (h.hL.off_diag_nonpos i j hij))
  sym i j := by
    unfold bond
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij,ite_eq_right (Ne.symm hij),h.hL.symm i j]
  volume i := by rw [hw]; exact mul_pos hv (h.hω i)
  quartic _ := one_pos
  free := by
    rw [hw]
    exact TruePair.Laplacian.resolvent (bonds h) (fun i j => freeResolvent_eq h hv i j)
  symmetric := freeResolvent_symm h v

theorem modes (h : MarkovHeatSemigroup w L T A₀) :
    ∃ M : ScaleEvolution.Modes (I → ℝ) I, M.Orthonormal w ∧
      ∀ s ≥ 0, M.kernel s = freeResolvent T (1+s) := by
  let g := model h 1 one_pos w (by simp)
  obtain ⟨M,ho,hC⟩ := ScaleEvolution.GraphModes.exists_modes g
    (ScaleEvolution.FreePositive.positive g)
  refine ⟨M,ho,fun s hs => ?_⟩
  have hv : 0 < 1+s := by linarith
  have hK := ScaleEvolution.Modes.solves ho hC hs
  let m := model h (1+s) hv _ rfl
  have hm : Bulk.Pair.Resolvent m.J (fun i => 1*m.w i) (M.kernel s) := by
    simp only [one_mul]
    exact hK
  funext i j
  have he := TruePair.Model.resolvent_diff (g := m) (v := 1) hm i j
  rw [sub_self,zero_mul,sub_eq_zero] at he
  exact he.symm

end Ordered.Profile.Built.Coef
end
