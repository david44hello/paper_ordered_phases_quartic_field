-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeChaosLimit
public import Ordered.Proofs.RingModesBrownian
public import Ordered.Proofs.LongitudeChaos
public import Ordered.Proofs.RingModesAssembly

/-! Joint normality across all longitude cutoffs. It does not follow
from the individual covariance matrices. On the circle a finite list of
cutoffs uses only the channels of the largest of them. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal Classical
namespace Ordered.RingModes
open Longitude

variable {n : ℕ} {R b s : ℝ}

theorem Model.grid_joint (P : Model n R b) (g : Grid b R) (N : ℕ) [NeZero N] (s : ℝ) :
    GaussianSites.Joint (P.sites g N s) := by
  intro r l t u
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  obtain ⟨v,_,h⟩ := (P.modes g N).linear_forms
    (fun i => P.masked g (l i) (Model.location g N (Model.label g N (t i)))) u
  exact ⟨v,h⟩

namespace Oscillators

variable {P : Model n R b} (Z : Oscillators P (s*b))

theorem joint_cut (hs : 0 < s) : GaussianSites.Joint (Z.sites hs) := by
  intro r l t u
  let T := fun i => s * P.data.time (t i)
  let a := fun (k : Channel n) (i : Fin r) =>
    if k ∈ support n (l i) then u i * P.coeff k (t i) else 0
  let Y := fun (k : Channel n) z => ∑ i, a k i * Z.X k z (T i)
  let B := univ.sup l
  let q := fun k => ∑ i, ∑ j, a k i * a k j * P.scalar (s*b) k (T i) (T j)
  let test := fun (k : Channel n) (f : ℝ → ℝ) => ∑ i, a k i * f (T i)
  have hm (k) : Measurable (test k) := by unfold test; fun_prop
  have hi : iIndepFun Y Z.μ := Z.independent.comp test hm
  have hy (k) : Measurable (Y k) := (hm k).comp (curried _ (Z.joint k))
  have ht (i) : T i ∈ Set.Icc 0 (s*b) := by
    obtain ⟨h1,h2⟩ := P.time_range (t i)
    exact ⟨mul_nonneg hs.le h1,mul_le_mul_of_nonneg_left h2.le hs.le⟩
  have hl (k) : ∃ v : ℝ≥0, (v:ℝ) = q k ∧ HasLaw (Y k) (gaussianReal 0 v) Z.μ :=
    Z.law k r T ht (a k)
  obtain ⟨v,_,h⟩ := sum_normals (support n B) Y q hi hl hy
  have he : (fun z => ∑ i, u i * Z.field (l i) z (t i)) =
      (fun z => ∑ k ∈ support n B, Y k z) := by
    funext z
    unfold Y
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hle : support n (l i) ⊆ support n B :=
      support_mono n (le_sup (f := l) (mem_univ i))
    rw [field,mul_sum]
    simp only [a,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hle]
    exact sum_congr rfl fun k _ => by simp only [mode,T,mul_assoc]
  exact ⟨v,he.symm ▸ h⟩

end Oscillators
end Ordered.RingModes
end
