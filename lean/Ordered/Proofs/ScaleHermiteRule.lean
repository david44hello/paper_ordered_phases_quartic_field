-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleHermitePair
public import Ordered.Proofs.ScaleGradientFirst

/-! The two-vertex Wick rule holds on the same Gaussian space as the evolution, including at repeated sites and equal indices. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Site
variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] (M : Modes (I → ℝ) I) {s : ℝ}

def noise (s : ℝ) (i : I) := read 0 (coefficients M s i)

theorem cov_eq (hs : 0 ≤ s) (i j : I) :
    cov (coefficients M s i) (coefficients M s j) = M.kernel s i j := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coefficients,coefficients,mul_mul_mul_comm,← sq,Modes.amp,
    Real.sq_sqrt (M.r_pos hs k).le]
  ring

theorem basis_eq (hs : 0 ≤ s) (i : I) (z : I → ℝ) (a : Fin 4) :
    hermite (M.kernel s i i) (noise M s i z) a = basis (coefficients M s i) (a.val+1) z := by
  rw [pol_four,← cov_eq M hs]
  rfl

theorem law (h : Standard μ) (hs : 0 ≤ s) : HermiteRule μ (M.kernel s) (noise M s) := by
  constructor
  · intro i a
    simp_rw [basis_eq M hs]
    refine ⟨h.moment _ (basis_test _ _),?_⟩
    simpa only [pairing,basis,pol,mul_one] using zero_right h
      (coefficients M s i) (coefficients M s i) a.val
  · intro i j a b
    simp_rw [basis_eq M hs]
    refine ⟨h.moment _ ((basis_test _ _).mul (basis_test _ _)),?_⟩
    have he : a.val+1 = b.val+1 ↔ a = b := by omega
    simpa only [pairing,he,cov_eq M hs] using pair_value h
      (coefficients M s i) (coefficients M s j) (a.val+1) (b.val+1)

def graph (g : Scale.Graph I) (s : ℝ) : Scale.Graph I :=
  { g with K := M.kernel s, symK := M.symmetric s }

theorem mean (g : Scale.Graph I) (hs : 0 ≤ s) (x : I → ℝ) :
    M.atScale ((Action.sites g).P M (white I)) s x = (graph M g s).Pfield x := by
  refine Eq.trans ?_ (Scale.Graph.mean_shifted_U (g := graph M g s)
    (law M (white_standard I) hs) x).2
  apply integral_congr_ae
  filter_upwards with z
  change g.U (fun i t => shift M.b (x,M.amp s) t i) z =
    g.U (Scale.Graph.shifted x (noise M s)) z
  have he : (fun i t => shift M.b (x,M.amp s) t i) = Scale.Graph.shifted x (noise M s) := by
    funext i t
    rw [shift_read]
    simp [Scale.Graph.shifted,noise,read]
  rw [he]

end Site

end Ordered.ScaleEvolution
end
