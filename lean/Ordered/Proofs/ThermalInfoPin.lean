-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoSpin

/-! Pinning the complement of a vertex set keeps the original
diagonal kinetic terms. The off-diagonal weights of the restricted
quartic model remain ferromagnetic. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

open Real ProbabilityTheory
variable {S T : Type} [Fintype S] [Fintype T]

/-- A finite real quartic ferromagnet, with the diagonal of W allowed
to contribute to the on-site quadratic coefficients. -/
structure Model (S : Type) where
  W : S → S → ℝ
  k : S → ℝ
  r : S → ℝ
  attractive : ∀ i j, i ≠ j → 0 ≤ W i j
  symm : ∀ i j, W i j = W j i
  pos : ∀ i, 0 < k i

namespace Model
variable (G : Model S)

def base (x : Spin S) :=
  exp ((1/2) * (∑ p : S × S, G.W p.1 p.2 * x p.1 * x p.2) -
    ∑ i, (G.k i * x i ^ 4 + G.r i * x i ^ 2))

def force (h x : Spin S) := ∑ i, h i * x i

def law (h : Spin S) (P : Measure (Spin S)) : Prop :=
  IsProbabilityMeasure P ∧ ∃ c : ℝ, 0 < c ∧
    P = volume.withDensity (fun x => ENNReal.ofReal (c * (exp (force h x) * G.base x)))

theorem mean_zero {P : Measure (Spin S)} (h : G.law 0 P) (i : S) :
    (∫ x, x i ∂P) = 0 := by
  obtain ⟨_,c,hc,rfl⟩ := h
  have hb : Measurable G.base := by unfold base; fun_prop
  have he (x) : G.base (-x) = G.base x := by
    simp only [base,Pi.neg_apply,mul_neg,neg_mul,neg_neg,neg_sq,Even.neg_pow (by decide : Even 4)]
  simp only [force,Pi.zero_apply,zero_mul,Finset.sum_const_zero,exp_zero,one_mul]
  have hm : Measurable (fun x => ENNReal.ofReal (c * G.base x)) :=
    (measurable_const.mul hb).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  let f := fun x => (ENNReal.ofReal (c * G.base x)).toReal • x i
  have hn : (fun x => f (-x)) = -f := by
    ext x
    simp only [f,he,Pi.neg_apply,smul_neg]
  have hh := integral_neg_eq_self f volume
  rw [hn,integral_neg'] at hh
  change (∫ x, f x) = 0
  linarith

def restrict (e : T ↪ S) : Model T where
  W i j := G.W (e i) (e j)
  k i := G.k (e i)
  r i := G.r (e i)
  attractive _ _ h := G.attractive _ _ (e.injective.ne h)
  symm _ _ := G.symm _ _
  pos _ := G.pos _

def pad (e : T ↪ S) (u : Spin T) : Spin S := Function.extend e u 0

omit [Fintype S] [Fintype T] in
theorem pad_at (e : T ↪ S) (u : Spin T) (i : T) : pad e u (e i) = u i :=
  e.injective.extend_apply u _ i

omit [Fintype S] [Fintype T] in
theorem pad_off (e : T ↪ S) (u : Spin T) {i : S} (hi : i ∉ range e) :
    pad e u i = 0 := Function.extend_apply' u (0 : Spin S) _ hi

theorem restrict_base (e : T ↪ S) (u : Spin T) :
    (G.restrict e).base u = G.base (pad e u) := by
  have h₁ : (∑ p : T × T, G.W (e p.1) (e p.2) * u p.1 * u p.2) =
      ∑ p : S × S, G.W p.1 p.2 * pad e u p.1 * pad e u p.2 := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      simp [pad_off e u hi]
    intro i
    apply Fintype.sum_of_injective e e.injective
    · intro j hj
      simp [pad_off e u hj]
    intro j
    rw [pad_at,pad_at]
  have h₂ : (∑ i, (G.k (e i) * u i ^ 4 + G.r (e i) * u i ^ 2)) =
      ∑ i, (G.k i * pad e u i ^ 4 + G.r i * pad e u i ^ 2) := by
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      simp [pad_off e u hi]
    intro i
    rw [pad_at]
  simp only [base,restrict,h₁,h₂]

end Model

/-- The explicit external input, Ding–Song–Sun Corollary 1.3 and
Remark 1.5 as invoked for quartic spins in Section 8. This predicate is
an assumption on arbitrary real fields on a finite quartic ferromagnet. -/
def DingSongSun (S : Type) [Fintype S] : Prop :=
  ∀ (G : Model S) (h : Spin S) (P Q : Measure (Spin S)),
    G.law h P → G.law 0 Q → ∀ i j : S,
      covariance (fun x => x i) (fun x => x j) P ≤
      covariance (fun x => x i) (fun x => x j) Q

namespace Gibbs
variable {I : Type} [Fintype I] [DecidableEq I]
  {N : ℕ} [NeZero N] {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}
  (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)

def model : Model (ZMod N × I) where
  W := interaction (ε := ε) (w := w) (L := L)
  k i := prodWeight N ε w i * lam i.2
  r i := prodWeight N ε w i * TimeAction.segment N d r s i / 2
  attractive := attractive a
  symm i j := congrArg Neg.neg ((prodLapMat_is_GraphLaplacian a.length a.spatial).symm i j)
  pos i := mul_pos (prodWeight_pos a.step a.vol i) (a.coupling _)

theorem base_eq (x : Spin (ZMod N × I)) :
    (model a d r s).base x = a.model.weight (TimeAction.segment N d r s) x := by
  have h := ferro a d r s x
  rw [density,div_eq_inv_mul] at h
  have he := mul_left_cancel₀ (inv_ne_zero (a.pos d r s).ne') h
  rw [he]
  unfold Model.base model
  simp only
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold potential
  ring

end Gibbs
end Ordered.ThermalInfo
end
