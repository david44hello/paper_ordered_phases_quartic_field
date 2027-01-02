-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleConvolutionLimit
public import Ordered.Proofs.ScalePairDerivativeLimit

/-! The fixed-time scalar source is the derivative of R paired with the twice-smoothed cubic. Its limit uses no convergence of individual modes. -/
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
open scoped InnerProductSpace
variable [IsProbabilityMeasure γ]
    {P : ℝ → X × X → ℝ}
    {Y X' : ∀ n, Ω → (G n).I → ℝ}

def source (hs : 1 ≤ s) (n : ℕ) (x : (G n).I → ℝ) :=
  let D := (G n).mesh.concrete hs
  ⟪D.M.G (Site.P D) s x, D.M.G (Site.R D) s x⟫_ℝ

def direction (hs : 1 ≤ s) (n : ℕ) (x : (G n).I → ℝ) :=
  action G s n (action G s n (fun i => (current G hs n).deriv₁ i (x i)))

omit [IsFiniteMeasure ν] in
lemma direction_eq (hs : 1 ≤ s) (n : ℕ) (x : (G n).I → ℝ) :
    let D := (G n).mesh.concrete hs
    D.M.smoothed (Site.P D) s x = direction G hs n x := by
  intro D
  rw [Site.smoothed_eq,Site.p_formula D hs,TruePair.Block.Path.sqC,Smoothing.compose]
  rfl

omit [IsFiniteMeasure ν] in
theorem source_eq (hs : 1 ≤ s) (n : ℕ) (x : (G n).I → ℝ) :
    source G hs n x = directionalPair G hs n x (direction G hs n x) := by
  let D := (G n).mesh.concrete hs
  have hR : Test (Site.R D) := (Action.sites D.a.ref).testR D.M (white_standard _)
  change ⟪D.M.G (Site.P D) s x,D.M.G (Site.R D) s x⟫_ℝ = _
  rw [real_inner_comm,D.M.inner_dir hR,D.M.differential D.ortho hR]
  have h1 : D.M.siteGrad (Site.R D) s x = Site.derivativeRow (current G hs n) x :=
    Site.gradient_row D.a.ref D.M (zero_le_one.trans hs) x D.a.volume D.ortho
  have h2 : D.M.smoothed (Site.P D) s x = direction G hs n x := direction_eq G hs n x
  rw [h1,h2]
  rfl

theorem direction_random (hp : HeatLimit G P) (hc : Coefficients G) (hs : 1 ≤ s)
    (hr : Random γ ν (extension G Y)) :
    Random γ ν (extension G (fun n z => direction G hs n (Y n z))) :=
  action_limit G hp hs (action_limit G hp hs (deriv_one G hp hc hs hr))

theorem source_limit (hp : HeatLimit G P) (hc : Coefficients G) (hs : 1 ≤ s)
    (hY : Admissible G γ s Y) :
    Mean γ (fun n z => source G hs n (Y n z)) :=
  (derivative_limit G hp hc hs hY (direction_random G hp hc hs hY.random)).congr
    fun n z => (source_eq G hs n (Y n z)).symm

end Grid

end Ordered.ScaleEvolution
end
