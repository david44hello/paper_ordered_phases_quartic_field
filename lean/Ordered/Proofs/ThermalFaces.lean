-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalSource
public import Ordered.Proofs.SkeletonSigns

/-! Two boundary predictors for an induced subgraph, using the
ordinary finite-dimensional Gibbs density for both laws. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open LatticeGibbs.Quartic
namespace Ordered.Thermal.Prediction

open Ordered.Skeleton
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K]

structure System (J : Type) where
  w : J → ℝ
  L : J → J → ℝ
  r : J → ℝ
  k : J → ℝ
  volume : ∀ i, 0 < w i
  coupling_pos : ∀ i, 0 < k i
  off : ∀ i j, i ≠ j → L i j ≤ 0

namespace System
variable (P : System J) (Q : System K)

def law := gibbsMeasure (edges P.w P.L) 0 (mass P.w P.L P.r) (coupling P.w P.k)

omit [Fintype J] [DecidableEq J] in
theorem positive (i : J) : 0 < coupling P.w P.k i := mul_pos (P.volume i) (P.coupling_pos i)

instance probability : IsProbabilityMeasure P.law :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ P.positive

def entry := pair P.w P.L P.r P.k

theorem pair_eq (x y : J) : P.entry x y = ∫ X, X x * X y ∂P.law :=
  mean_gibbs _ _ _ _ P.volume P.coupling_pos _

theorem diag_eq (x : J) : P.entry x x = ∫ X, X x ^ 2 ∂P.law := by
  simp only [sq,pair_eq]

theorem nonneg (x y : J) : 0 ≤ P.entry x y :=
  pair_nonneg P.volume P.off (regular_quartic P.volume P.coupling_pos _ _) x y

def predicts (x : J) (y : K) (e f : I → J) :=
  Source P.law Q.law (fun X => X x) (fun i X => X (e i)) (fun i X => X (f i)) (fun X => X y)

/-- The two-point reflection form. In the application the point z is
obtained by reflecting x into the chosen endpoint layer. -/
def reflects (x z : J) (e : I → J) :=
  ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
    (∫ X, X x * linear (fun i X => X (e i)) b X ∂P.law)^2 ≤
      P.entry x z * ∫ X, linear (fun i X => X (e i)) b X ^ 2 ∂P.law

theorem loss {x i j : J} {y : K} {e f : I → J} {C : ℝ}
    (hp : P.predicts Q x y e f)
    (h₀ : P.reflects x i e) (h₁ : P.reflects x j f)
    (hi : P.entry x i ≤ C) (hj : P.entry x j ≤ C) :
    P.entry x x - Q.entry y y ≤ 2*C := by
  rw [P.diag_eq,Q.diag_eq]
  refine estimate ((P.nonneg _ _).trans hi)
    (coordinate _ _ P.positive x)
    (face_lp _ _ P.positive e) (face_lp _ _ P.positive f) ?_
    (centered _ _ Q.positive y)
    (source_moment _ _ P.positive x e f) hp ?_ ?_ ?_
  · intro t
    exact expo _ _ Q.positive (t • LinearMap.proj y)
  · intro b hb
    exact (h₀ b hb).trans (mul_le_mul_of_nonneg_right hi (integral_nonneg fun _ => sq_nonneg _))
  · intro b hb
    exact (h₁ b hb).trans (mul_le_mul_of_nonneg_right hj (integral_nonneg fun _ => sq_nonneg _))
  · exact cross _ _ P.positive (fun x y => (P.pair_eq x y) ▸ P.nonneg x y) e f

end System
end Ordered.Thermal.Prediction
end
