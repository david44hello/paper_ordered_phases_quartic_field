-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairHigh
public import Ordered.Proofs.TruePairInverse
public import Ordered.Proofs.TruePairDisplacement
public import Ordered.Proofs.TruePairResolvent

/-! Adapters for the weighted Laplacian convention of the thermal
estimates. In particular the right hand side of the resolvent equation
is the Kronecker delta divided by cell volume. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Ordered.TruePair.Block
namespace Laplacian
variable {I : Type} [Fintype I] {J L : Kernel I} {w : I → ℝ}

/-- A weighted graph Laplacian for J. No choice of self-bond is needed. -/
structure Bonds (J L : Kernel I) (w : I → ℝ) : Prop where
  volume : ∀ i, 0 < w i
  zero : ∀ i, ∑ j, L i j = 0
  edge : ∀ i j, i ≠ j → J i j = -(w i * L i j)

theorem action (b : Bonds J L w) (i : I) (f : I → ℝ) :
    w i * (∑ j, L i j * f j) = ∑ j, J i j * (f i - f j) := by
  have he : (∑ j, L i j * f i) = 0 := by rw [← Finset.sum_mul,b.zero,zero_mul]
  rw [← sub_zero (∑ j, L i j * f j),← he,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp
  rw [b.edge i j h]
  ring

theorem resolvent [DecidableEq I] (b : Bonds J L w) {v : ℝ} {K : Kernel I}
    (hk : ∀ i j, (∑ k, L i k * K k j) + v * K i j = if i = j then (w i)⁻¹ else 0) :
    Pair.Resolvent J (fun i => v*w i) K := by
  intro i j
  have he := congrArg (w i * ·) (hk i j)
  simp only [mul_add] at he
  rw [action b i (fun k => K k j)] at he
  have hz : w i * (if i = j then (w i)⁻¹ else 0) = Pair.delta i j := by
    by_cases h : i = j
    · simp [h,Pair.delta,(b.volume j).ne']
    · simp [h,Pair.delta]
  rw [hz] at he
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at he
  linarith only [he]

theorem unique {s : ℝ} {g : Model I} (hs : 1 ≤ s) (b : Block.Path g)
    {K : Kernel I} (hK : Pair.Resolvent g.J (fun i => (1+s)*g.w i) K) : b.C s = K := by
  let m : Model I := { g with
    C := b.C s
    w := fun i => (1+s) * g.w i
    volume := fun i => mul_pos (by linarith) (g.volume i)
    free := b.solves _ hs
    symmetric := b.sym s hs }
  have hm : Pair.Resolvent m.J (fun i => 1*m.w i) K := by simp only [one_mul]; exact hK
  funext i j
  have he := Model.resolvent_diff (g := m) (v := 1) hm i j
  rw [sub_self,zero_mul,sub_eq_zero] at he
  exact he

/-- Identify an externally constructed free resolvent at any s ≥ 1. -/
theorem identify [DecidableEq I] {s : ℝ} {g : Model I} (hs : 1 ≤ s) (b : Block.Path g)
    (hj : Bonds g.J L g.w) {K : Kernel I}
    (hk : ∀ i j, (∑ k, L i k * K k j) + (1+s)*K i j = if i = j then (g.w i)⁻¹ else 0) :
    b.C s = K := unique hs b (resolvent hj hk)

/-- Use the data of a thermal Markov heat semigroup. We use the
transpose so that the given first-variable equation directly computes the
second-variable derivative through zero. Symmetry identifies the entries
throughout the time range used by the scale norm. -/
theorem of_markov [DecidableEq I] {g : Model I}
    (hj : Bonds g.J L g.w) (H : ℝ → Kernel I)
    (h₀ : ∀ i j, H 0 i j = if i = j then (g.w i)⁻¹ else 0)
    (hp : ∀ s ≥ 0, ∀ i j, 0 ≤ H s i j)
    (hs : ∀ s ≥ 0, ∀ i j, H s i j = H s j i)
    (hr : ∀ s ≥ 0, ∀ i, (∑ j, g.w j * H s i j) = 1)
    (hd : ∀ i j s, HasDerivAt (fun t => H t i j) (-(∑ k, L i k * H s k j)) s) :
    ∃ p : Heat g, HeatEquation p ∧ ∀ s ≥ 0, ∀ i j, p.H s i j = H s i j := by
  let p : Heat g := {
    H := fun s i j => H s j i
    nonneg := fun s hu i j => hp s hu j i
    sym := fun s hu i j => hs s hu j i
    stochastic := fun s hu i => (Finset.sum_congr rfl fun j _ =>
      congrArg (g.w j * ·) (hs s hu j i)).trans (hr s hu i)
    start := fun i j hij => by simp [h₀,Ne.symm hij]
    diff := fun i j s => (hd j i s).differentiableAt }
  refine ⟨p,⟨?_,?_⟩,fun s hu i j => hs s hu j i⟩
  · intro i j
    change g.w j * H 0 j i = _
    by_cases h : i = j
    · simp [h,h₀,Pair.delta,(g.volume j).ne']
    · simp [h,h₀,Pair.delta,Ne.symm h]
  · intro i j t _
    convert! (hd j i t).const_mul (g.w j) using 1
    rw [mul_neg,action hj j (fun k => H t k i),← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      change g.J j k * (H t k i - H t j i) = _
      ring

end Laplacian
end Ordered.TruePair
end
