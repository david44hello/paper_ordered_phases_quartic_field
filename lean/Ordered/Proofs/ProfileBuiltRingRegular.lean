-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingUniform

/-! The difference of the resolvent and the transformed line kernel over all periods is regular at the diagonal. The resolvent identity bounds its increment by the increment of the resolvent, with no cutoff. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology
namespace Ordered.Charts.Physical

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

theorem sr_regular : ∃ M : ℝ, 0 ≤ M ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    let F := P.smoothFactor ℓ hℓ hT
    let G := P.ringModel F n m N
    ∀ x y, |(G.KT x y - G.C x y) - (G.KT x x - G.C x x)| ≤ M * P.srGap F x y := by
  obtain ⟨V,hV0,hV⟩ := P.potential_bound hℓ hT
  obtain ⟨A,hA,hrow⟩ := P.square_rows hℓ hT
  refine ⟨(V+1)*√A,by positivity,?_⟩
  intro n m N _ _ hn hN F G x y
  have hw (r) : 0 ≤ G.mesh.w r := (G.ok.pos r).le
  have hi (i j) : G.C i j - G.KT i j = ∑ r, G.mesh.w r * G.C i r * ((G.V r - 1) * G.KT r j) :=
    G.valid.resolvent_identity G.pos i j
  have hs : G.C y x - G.KT y x = G.C x y - G.KT x y := by
    rw [show G.C y x = G.C x y from G.ok.C_symm x y,G.KT_symm x y]
  have he : (G.KT x y - G.C x y) - (G.KT x x - G.C x x) =
      ∑ r, G.mesh.w r * ((G.C x r - G.C y r) * ((G.V r - 1) * G.KT r x)) := by
    have h1 := hi y x
    have h2 := hi x x
    rw [hs] at h1
    calc
      _ = (G.C x x - G.KT x x) - (G.C x y - G.KT x y) := by ring
      _ = _ := by
        rw [h1,h2,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
  rw [he]
  have hterm (r) : |G.mesh.w r * ((G.C x r - G.C y r) * ((G.V r - 1) * G.KT r x))| ≤
      (V+1) * ((√(G.mesh.w r) * |G.C x r - G.C y r|) * (√(G.mesh.w r) * |G.KT r x|)) := by
    have hv : |G.V r - 1| ≤ V+1 := (abs_sub _ _).trans (by rw [abs_one]; linarith [hV n m N r])
    have hq := Real.mul_self_sqrt (hw r)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (hw r)]
    calc
      _ = |G.V r - 1| * (G.mesh.w r * (|G.C x r - G.C y r| * |G.KT r x|)) := by ring
      _ ≤ (V+1) * (G.mesh.w r * (|G.C x r - G.C y r| * |G.KT r x|)) :=
        mul_le_mul_of_nonneg_right hv (mul_nonneg (hw r) (by positivity))
      _ = _ := by
        conv_lhs => rw [← hq]
        ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ => hterm r).trans ?_)
  rw [← Finset.mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have e1 : ∑ r, (√(G.mesh.w r) * |G.C x r - G.C y r|)^2 = ∑ r, G.mesh.w r * (G.C x r - G.C y r)^2 :=
    Finset.sum_congr rfl fun r _ => by rw [mul_pow,Real.sq_sqrt (hw r),sq_abs]
  have e2 : ∑ r, (√(G.mesh.w r) * |G.KT r x|)^2 = ∑ r, G.mesh.w r * G.KT r x^2 :=
    Finset.sum_congr rfl fun r _ => by rw [mul_pow,Real.sq_sqrt (hw r),sq_abs]
  rw [e1,e2,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hrow n m N hn hN x).2) (sqrt_nonneg _)

end Ordered.Charts.Physical
end
