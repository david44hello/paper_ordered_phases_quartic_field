-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoDSS
public import Ordered.Proofs.ThermalInfoPin

/-! The standard zero-diagonal ferromagnetic convention for
Ding–Song–Sun suffices. Removing the diagonal from the symmetric interaction
only changes the on-site quadratic coefficient. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

open ProbabilityTheory
variable {S : Type} [Fintype S]

/-- Finite-spin DSS input with a symmetric, entrywise nonnegative,
zero-diagonal pair interaction and arbitrary real quadratic coefficients. -/
def DSSZeroDiagonal (S : Type) [Fintype S] : Prop :=
  ∀ (G : Model S), (∀ i, G.W i i = 0) → (∀ i j, 0 ≤ G.W i j) →
    ∀ (h : Spin S) (P Q : Measure (Spin S)), G.law h P → G.law 0 Q → ∀ i j : S,
      covariance (fun x => x i) (fun x => x j) P ≤
      covariance (fun x => x i) (fun x => x j) Q

namespace Model
variable [DecidableEq S] (G : Model S)

def offDiagonal : Model S where
  W i j := if i=j then 0 else G.W i j
  k := G.k
  r i := G.r i - G.W i i / 2
  attractive i j hij := by rw [ite_eq_right hij]; exact G.attractive i j hij
  symm i j := by
    by_cases h : i=j
    · subst j; rfl
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),G.symm i j]
  pos := G.pos

theorem offDiagonal_base (x : Spin S) : G.offDiagonal.base x = G.base x := by
  have hw (i j : S) :
      G.offDiagonal.W i j * x i * x j =
        G.W i j * x i * x j - (if j=i then G.W i i * x i ^ 2 else 0) := by
    by_cases h : i=j
    · subst j; simp [offDiagonal,pow_two,mul_assoc]
    · simp [offDiagonal,h,Ne.symm h]
  have hr (i) :
      G.offDiagonal.k i * x i ^ 4 + G.offDiagonal.r i * x i ^ 2 =
        (G.k i * x i ^ 4 + G.r i * x i ^ 2) - (G.W i i * x i ^ 2)/2 := by
    simp only [offDiagonal]
    ring
  unfold base
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [hw,hr,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_div]
  congr 1
  ring

theorem offDiagonal_law (h : Spin S) (P : Measure (Spin S)) :
    G.offDiagonal.law h P ↔ G.law h P := by
  unfold law
  simp_rw [offDiagonal_base]

end Model

theorem DSSZeroDiagonal.general (dss : DSSZeroDiagonal S) : DingSongSun S := by
  classical
  intro G h P Q hp hq
  have hd (i) : G.offDiagonal.W i i = 0 := by simp [Model.offDiagonal]
  have hn (i j) : 0 ≤ G.offDiagonal.W i j := by
    by_cases he : i=j
    · subst j; exact (hd i).ge
    exact G.offDiagonal.attractive i j he
  exact dss G.offDiagonal hd hn h P Q ((G.offDiagonal_law _ _).mpr hp)
    ((G.offDiagonal_law _ _).mpr hq)

end Ordered.ThermalInfo
end
