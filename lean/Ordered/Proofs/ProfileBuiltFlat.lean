-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltDyadic
public import Ordered.Proofs.ProfileBuiltTorus
public import Ordered.Proofs.ProfileBuiltRows
public import Ordered.Proofs.ProfileBuiltFlatRowsFirst
public import Ordered.Proofs.ProfileBuiltCubes
public import Ordered.Proofs.ProfileBuiltVolumeDilation

/-! The flat pressures: dilation and fixed-volume limits, rectangular tori, and the dyadic tori used for reflection. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular

variable {lam mu : ℝ}

/-- All fields of the approximation follow from the four statements above. -/
theorem exists_approximation (hl : 0 < lam) (mu : ℝ) (T₀ : ScaleEvolution.Calculus) :
    ∃ (P : ℝ → ℝ → ℝ) (h tri : ℝ → ℝ)
      (W : ∀ H : ℝ, 0 < H → ∀ p : ℝ, 0 < p → Approximation lam mu H p h tri P),
      ContinuousOn h (Ioi 0) ∧ ContinuousOn tri (Ioi 0) ∧
      (∀ H : ℝ, 0 < H → ContinuousOn (P H) (Ioi 0)) ∧ FlatPressure lam mu P ∧ FlatRows h tri ∧
      ∀ N n : ℕ, ∃ T : Torus ((W (2^N) (by positivity) 1 one_pos).D n), Dyadic T (n+1) := by
  obtain ⟨h,tri,hr,hh,ht⟩ := lattice_rows
  obtain ⟨P,hP,hc⟩ := flat_pressure hl mu T₀
  obtain ⟨D,hD,hT⟩ := exists_dilation
  have hA : ∀ H : ℝ, ∀ hH : 0 < H, ∀ p : ℝ, ∀ hp : 0 < p,
      ∃ A : Approximation lam mu H p h tri P, A.D = D H hH p hp := by
    intro H hH p hp
    choose m ε hε hd using hD H hH p hp
    choose label hbig hsmall using fun i => (hd i).tori
    choose e he he' using fun i => (hbig i).rows
    choose g hg hg' using fun i => (hd i).mass
    have hs (i) : 0 < ε i := (hbig i).step
    have h₁ := lattice_first hp hs hε he hg
    have h₂ := hr p hp ε hs hε e g he hg
    refine ⟨{
      D := D H hH p hp
      positive := fun i a ha => by
        let := (hbig i).free.prob
        exact Collars.Grid.partition_pos _ _ _ fun _ => div_pos (mul_pos hl ha) hp
      diagonal := h₁.1.congr fun i => by rw [he' i,hg' i]
      cube := h₁.2.congr fun i => by rw [he' i,hg' i]
      fourth := h₂.1.congr fun i => by rw [he' i,hg' i]
      triangle := h₂.2.congr fun i => by rw [he' i,hg' i]
      original := fun a ha => by
        have hz : Tendsto (fun i => ε i/p) atTop (𝓝 0) := by simpa using hε.div_const p
        have hh := hP (H/p) (div_pos hH hp) (fun _ => a) (fun _ => dFlat lam mu a/2) a ha
          (fun _ => ha) tendsto_const_nhds tendsto_const_nhds _ m (fun i => ε i/p) _ _ label hsmall
          (fun i => by rw [← mul_div_assoc,(hd i).side]) hz
        refine hh.congr fun i => ?_
        simp only [Dilation.original,mul_one,sub_div]
      limit := fun q hq b hb => by
        have hh := hP H hH (fun _ => q) b q hq (fun _ => hq) tendsto_const_nhds hb _ m ε _ _
          label hbig (fun i => (hd i).side) hε
        refine hh.congr fun i => ?_
        simp only [Dilation.normalized,Dilation.large,sub_div] },rfl⟩
  choose W hW using hA
  refine ⟨P,h,tri,W,hh,ht,hc,hP,hr,fun N n => ?_⟩
  rw [hW]
  exact hT N n

/-- The dyadic tori satisfy all requirements of the reflection argument. -/
theorem dyadic_cubes (hl : 0 < lam) (L : Lattices lam mu) (N : ℕ)
    (hT : ∀ n, ∃ T : Torus (cubeGrid L (show (0:ℝ) < 2^N by positivity) n), Dyadic T (n+1))
    (n₀ : ℕ) : ∃ P : Cubes L (show (0:ℝ) < 2^N by positivity),
      ∀ i, P.index i = i+n₀ ∧ Dyadic (P.T i) (i+n₀+1) := by
  exact dyadic_all hl L N hT n₀

end Ordered.Profile.Built
end
