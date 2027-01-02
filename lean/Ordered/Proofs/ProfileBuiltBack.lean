-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlow

/-! Definitions for the backward inequality at one finite graph: the kernel bounds at one time, the localized sizes, and the five parts of the drift of the gradient. A site is tame if the field is below t^(1/4+1/40) there. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section BackSpace
variable {k : ℕ} (G : Collars.Grid (Fin k)) (T : ℝ → Fin k → Fin k → ℝ) (v : Fin k → ℝ)
  {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (M : ℝ)

/-- Rows of the propagator K = (t+L)⁻¹ and of its square H, also with the weight. -/
structure BackKernel (t c : ℝ) : Prop where
  one : 1 ≤ c
  nonneg : ∀ i j, 0 ≤ freeResolvent T t i j
  row : ∀ i, ∑ j, G.w j * freeResolvent T t i j ≤ c * t^(-1:ℝ)
  col : ∀ i, ∑ j, G.w j * freeResolvent T t i j * v j ≤ c * t^(-1:ℝ) * v i
  row₂ : ∀ i, ∑ j, G.w j * freeResolvent T t i j^2 ≤ c * t^(-1/2:ℝ)
  col₂ : ∀ i, ∑ j, G.w j * freeResolvent T t i j^2 * v j ≤ c * t^(-1/2:ℝ) * v i
  rowH : ∀ i, ∑ j, G.w j * square G T t i j ≤ c * t^(-2:ℝ)
  colH : ∀ i, ∑ j, G.w j * square G T t i j * v j ≤ c * t^(-2:ℝ) * v i
  cube : ∀ i, (∀ j, freeResolvent T t i j^3 ≤ G.C i j^3) ∧
    ∑ j, G.w j * (G.C i j^3 - freeResolvent T t i j^3) ≤ c * ell t
  variance : ∀ i, |G.C i i - freeResolvent T t i i| ≤ c * t^(1/2:ℝ)
  increment : ∀ f : Fin k → ℝ, Weighted.energy G.w v (fun i => ∑ j, G.w j * freeResolvent T t i j^3 *
      |Weighted.act G.w (square G T t) f i - Weighted.act G.w (square G T t) f j|) ≤
    c * t^(-4:ℝ) * Weighted.energy G.w v f

/-- A measurable random field with a localized moment. -/
structure BackSize (q : ℕ) (f : Ω → Fin k → ℝ) (b : ℝ) : Prop where
  meas : ∀ i, AEStronglyMeasurable (fun x => f x i) P
  moment : Moment G v P M q f b

/-- The localized Hilbert space. -/
abbrev BackE := Lp ℝ 2 (local' G v P M)

/-- The class of a random field in the localized Hilbert space. -/
def backLp (f : Ω → Fin k → ℝ) : BackE G v P M :=
  if h : MemLp (fun z : Fin k × Ω => f z.2 z.1) 2 (local' G v P M) then h.toLp _ else 0

theorem back_square_symm (hT : ∀ i j, freeResolvent T M i j = freeResolvent T M j i) (i j : Fin k) :
    square G T M j i = square G T M i j := by
  unfold square
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hT j l,hT l i]
  ring

end BackSpace

section BackParts
variable {k : ℕ} (S : Scale.Graph (Fin k)) (H : Fin k → Fin k → ℝ) (t : ℝ) (x g : Fin k → ℝ)

def Tame (t y : ℝ) : Prop := 1 + |y| * t^(-1/4:ℝ) ≤ t^(1/40:ℝ)

def backRest (i : Fin k) := g i - (Polynomial.p S x i + Polynomial.r S x i)
def backDrift (i : Fin k) := Weighted.act S.w H g i

/-- The polynomial part of the Hessian row. -/
def backPair (i j : Fin k) :=
  -(S.K i j*(Polynomial.third S i (x i)*backDrift S H g i*S.deriv₁ j (x j) +
      S.deriv₂ i (x i)*S.deriv₂ j (x j)*backDrift S H g j) +
    S.K i j^2/2*(24*S.lam i*backDrift S H g i*S.deriv₂ j (x j) +
      Polynomial.third S i (x i)*Polynomial.third S j (x j)*backDrift S H g j))

def backPr (i : Fin k) := S.deriv₂ i (x i) * Weighted.act S.w H (Polynomial.r S x) i
def backPe (i : Fin k) :=
  if Tame t (x i) then S.deriv₂ i (x i) * Weighted.act S.w H (backRest S x g) i else 0
def backDet (i : Fin k) := ∑ j, S.w j * (96*S.lam i*S.lam j*
  Polynomial.cube S i j (backDrift S H g i) (backDrift S H g j))
def backPoly (i : Fin k) := ∑ j, S.w j *
  if Tame t (x i) ∧ Tame t (x j) then backPair S H x g i j else 0
def backBad (i : Fin k) :=
  (if Tame t (x i) then 0 else S.deriv₂ i (x i) * Weighted.act S.w H (backRest S x g) i) +
  ∑ j, S.w j * if Tame t (x i) ∧ Tame t (x j) then 0 else backPair S H x g i j

/-- The full drift, as in (cr:back). -/
def backTotal (i : Fin k) :=
  S.deriv₂ i (x i) * Weighted.act S.w H (fun l => g l - Polynomial.p S x l) i +
    Polynomial.hessian S x (backDrift S H g) i

theorem back_total (i : Fin k) : backPr S H x i + backPe S H t x g i + backDet S H g i +
    backPoly S H t x g i + backBad S H t x g i = backTotal S H x g i := by
  have h₁ : Weighted.act S.w H (fun l => g l - Polynomial.p S x l) i =
      Weighted.act S.w H (Polynomial.r S x) i + Weighted.act S.w H (backRest S x g) i := by
    unfold Weighted.act backRest
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₂ : Polynomial.hessian S x (backDrift S H g) i = backDet S H g i +
      (backPoly S H t x g i + ∑ j, S.w j *
        if Tame t (x i) ∧ Tame t (x j) then 0 else backPair S H x g i j) := by
    unfold Polynomial.hessian Scale.single backDet backPoly
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : Polynomial.hessianRow S i j (x i) (x j) (backDrift S H g i) (backDrift S H g j) =
        96*S.lam i*S.lam j*Polynomial.cube S i j (backDrift S H g i) (backDrift S H g j) +
          backPair S H x g i j := by
      unfold Polynomial.hessianRow backPair
      ring
    beta_reduce
    rw [h]
    split_ifs <;> ring
  rw [backTotal,h₁,h₂,backBad,backPe,backPr]
  split_ifs <;> ring

section BackMeasurable
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → Fin k → ℝ}

theorem back_meas {F : (Fin k → ℝ) → ℝ} (hF : Continuous F)
    (hf : ∀ i, AEStronglyMeasurable (fun z => f z i) P) :
    AEStronglyMeasurable (fun z => F (f z)) P :=
  hF.comp_aestronglyMeasurable (aemeasurable_pi_iff.mpr fun i => (hf i).aemeasurable).aestronglyMeasurable

theorem back_continuous_p (i : Fin k) : Continuous fun y : Fin k → ℝ => Polynomial.p S y i := by
  unfold Polynomial.p Scale.Graph.deriv₁
  fun_prop

theorem back_continuous_r (i : Fin k) : Continuous fun y : Fin k → ℝ => Polynomial.r S y i := by
  unfold Polynomial.r Scale.single Polynomial.row Polynomial.cube Polynomial.third
    Scale.Graph.deriv₁ Scale.Graph.deriv₂
  fun_prop

theorem back_continuous_dotR (b : Fin k → ℝ) (i : Fin k) :
    Continuous fun y : Fin k → ℝ => Polynomial.dotR S b y i := by
  unfold Polynomial.dotR Scale.single Polynomial.polarized Polynomial.cube Polynomial.third
    Scale.Graph.deriv₁ Scale.Graph.deriv₂
  fun_prop

end BackMeasurable

end BackParts

end Ordered.Profile.Built
end
