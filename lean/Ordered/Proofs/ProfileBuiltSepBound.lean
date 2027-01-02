-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepModel
public import Ordered.Proofs.BulkDiagonal

/-! Second moments of all spins from the free data of a matched sequence. The bounds are uniform in the mesh and depend on the radius. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built

variable {L : Law} {X : Type} [MeasurableSpace X] {ν : Measure X} {d a b w₀ : ℝ} {n : ℕ}

def sepHeat (a d w₀ : ℝ) : ℝ := 7/3*(w₀*ScaleEvolution.Physical.allowance a d)
def sepCost (a d b w₀ : ℝ) : ℝ :=
  5*sepHeat a d w₀ + ScaleEvolution.Physical.allowance a d/(2*b)

theorem sep_blocks (M : L.OnMesh ν d a b) :
    Nonempty (L.graph.HeatBlocks (ScaleEvolution.Physical.allowance a d)) := by
  rw [M.reference]
  exact ⟨M.data.blocks⟩

theorem sep_free_diagonal (M : L.OnMesh ν d a b) (hw₀ : 1 ≤ w₀)
    (hw : ∀ i, QuarticField.mesh n^3 ≤ w₀*L.G.w i) (i : Fin L.n) :
    L.G.C i i ≤ sepHeat a d w₀/QuarticField.mesh n := by
  obtain ⟨B⟩ := sep_blocks M
  exact Bulk.heat_diagonal B hw₀ (hw i)

theorem sep_mesh_second {J : Fin L.n → Fin L.n → ℝ} (h : Free L.G J) (M : L.OnMesh ν d a b)
    (hw₀ : 1 ≤ w₀) (hw : ∀ i, QuarticField.mesh n^3 ≤ w₀*L.G.w i) (i : Fin L.n) :
    (∫ x, x i^2 ∂sepGibbs L J) ≤ sepCost a d b w₀/QuarticField.mesh n := by
  obtain ⟨B⟩ := sep_blocks M
  have hC := sep_free_diagonal M hw₀ hw
  have hh := QuarticField.mesh_pos n
  have hh1 : QuarticField.mesh n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb : 0 < b := M.data.lower
  have hd : 0 ≤ ScaleEvolution.Physical.allowance a d := B.sizes.nonneg
  have hk (i) : b ≤ L.k i := by
    have h1 : L.k i = M.data.k i := congrFun (congrArg Scale.Graph.lam M.reference) i
    rw [h1]
    exact M.data.lam i
  have hr (i) : -ScaleEvolution.Physical.allowance a d ≤ L.res i := by
    have h1 := (abs_le.mp (B.sizes.beta i)).1
    have h2 : L.graph.beta i = L.res i := by
      simp [Scale.Graph.beta,Scale.Graph.D,Scale.Graph.Q,Law.graph,Collars.Grid.graph]
    rwa [h2] at h1
  have hA : 0 ≤ sepHeat a d w₀ := by unfold sepHeat; positivity
  have hq (i) : 0 ≤ ∑ j, L.G.w j*L.k j*L.G.C i j^3 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (h.positive j).le (L.pos j).le)
      (pow_nonneg ((sep_resolvent h).nonneg (sepBond_nonneg h) h.positive i j) 3)
  have hs := sep_second h (b := (3*sepHeat a d w₀ + ScaleEvolution.Physical.allowance a d/(2*b))/
    QuarticField.mesh n) (by positivity) (fun i => ?_) i
  · refine hs.trans ?_
    have h1 := hC i
    have h2 : sepCost a d b w₀/QuarticField.mesh n = 2*(sepHeat a d w₀/QuarticField.mesh n) +
        (3*sepHeat a d w₀ + ScaleEvolution.Physical.allowance a d/(2*b))/QuarticField.mesh n := by
      unfold sepCost
      ring
    rw [h2]
    linarith
  · have he : L.res i = L.b i + 6*L.k i*(L.G.C i i - (L.rows i).γ) +
        48*((L.k i)^2*(L.rows i).j - L.k i*∑ j, L.G.w j*L.k j*L.G.C i j^3) := by
      rw [L.residual_eq]
      rfl
    have h1 := hr i
    have h2 := mul_nonneg (L.pos i).le (hq i)
    have h3 := mul_le_mul_of_nonneg_left (hC i) (show 0 ≤ 12*L.k i by linarith [L.pos i])
    have h4 : ScaleEvolution.Physical.allowance a d ≤
        2*L.k i*(ScaleEvolution.Physical.allowance a d/(2*b)/QuarticField.mesh n) := by
      have h5 : 2*L.k i*(ScaleEvolution.Physical.allowance a d/(2*b)/QuarticField.mesh n) =
          L.k i*ScaleEvolution.Physical.allowance a d/(b*QuarticField.mesh n) := by field_simp
      rw [h5,le_div_iff₀ (by positivity)]
      have h6 : b*QuarticField.mesh n ≤ L.k i := (mul_le_of_le_one_right hb.le hh1).trans (hk i)
      nlinarith [mul_le_mul_of_nonneg_left h6 hd]
    rw [add_div,mul_add]
    have h7 : 4*L.k i*(3*sepHeat a d w₀/QuarticField.mesh n) =
        12*L.k i*(sepHeat a d w₀/QuarticField.mesh n) := by ring
    rw [h7]
    linarith

end Ordered.Profile.Built
end
