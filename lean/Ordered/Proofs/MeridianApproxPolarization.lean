-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxPathData
public import Ordered.Proofs.MeridianApproxExpansion

/-! Section 22. Polarization of finite real smear polynomials. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

variable {I : Type} [Fintype I]

namespace Directions

def linear (u x : I → ℝ) : ℂ := ↑(∑ i, u i * x i)

def basis (a : (I → ℝ) × ℕ) : (I → ℝ) → ℂ := linear a.1 ^ a.2

def span (I : Type) [Fintype I] := Submodule.span ℂ (Set.range (basis (I := I)))

theorem power (u : I → ℝ) (n : ℕ) : linear u ^ n ∈ span I :=
  Submodule.subset_span ⟨(u,n),rfl⟩

theorem separates (p : _root_.Polynomial ℂ)
    (h : ∀ r : ℝ, p.eval (r:ℂ) = 0) : p = 0 := by
  classical
  by_contra hn
  have hi := Set.infinite_range_of_injective Complex.ofReal_injective
  refine hi (p.roots.toFinset.finite_toSet.subset ?_)
  rintro _ ⟨r,rfl⟩
  exact Multiset.mem_toFinset.mpr ((_root_.Polynomial.mem_roots hn).mpr (h r))

/-- Algebraic polarization by testing an annihilator on (tU+V)^(m+n).
Only real parameters t occur in the new directions. -/
theorem power_mul (u v : I → ℝ) (m n : ℕ) : linear u ^ m * linear v ^ n ∈ span I := by
  classical
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let N := m+n
  let w := fun k => linear u ^ k * linear v ^ (N-k)
  let a := fun k => (N.choose k : ℂ) * φ (w k)
  let P := ∑ k ∈ Finset.range (N+1), _root_.Polynomial.monomial k (a k)
  have hz : P = 0 := by
    apply separates
    intro t
    have e := ((span I).mem_dualAnnihilator φ).mp hφ _ (power (t • u + v) N)
    have hd : linear (t • u + v) ^ N =
        ∑ k ∈ Finset.range (N+1), ((N.choose k : ℂ)*(t:ℂ)^k) • w k := by
      funext x
      have hl : linear (t • u + v) x = t * linear u x + linear v x := by
        simp only [linear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
          Finset.sum_add_distrib,← Finset.mul_sum,Complex.ofReal_add,Complex.ofReal_mul]
      rw [Pi.pow_apply,hl,add_pow,Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply,smul_eq_mul,w,Pi.mul_apply,Pi.pow_apply,mul_pow]
      ring
    rw [hd,map_sum] at e
    unfold P
    rw [_root_.Polynomial.eval_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro k _
    rw [_root_.Polynomial.eval_monomial,map_smul,smul_eq_mul]
    unfold a
    ring
  have he := congrArg (fun p : _root_.Polynomial ℂ => p.coeff m) hz
  unfold P at he
  rw [_root_.Polynomial.finsetSum_coeff,
    Finset.sum_eq_single m,_root_.Polynomial.coeff_monomial_same,
    _root_.Polynomial.coeff_zero] at he
  · have hp : (N.choose m : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show m ≤ N by unfold N;omega)).ne'
    simpa only [w,N,Nat.add_sub_cancel_left] using (mul_eq_zero.mp he).resolve_left hp
  · intro i _ hi
    exact _root_.Polynomial.coeff_monomial_of_ne _ hi.symm
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by unfold N; omega)))

theorem mul {f g : (I → ℝ) → ℂ} (hf : f ∈ span I) (hg : g ∈ span I) :
    f * g ∈ span I := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ span I)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨⟨u,m⟩,rfl⟩ ⟨⟨v,n⟩,rfl⟩
    exact power_mul u v m n
  · intro _ _
    rw [zero_mul]; exact Submodule.zero_mem _
  · intro _ _
    rw [mul_zero]; exact Submodule.zero_mem _
  · intro x y z _ _ _ h₁ h₂
    rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  · intro x y z _ _ _ h₁ h₂
    rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  · intro c x y _ _ h
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  · intro c x y _ _ h
    rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

theorem const (c : ℂ) : (fun _ => c) ∈ span I := by
  have he := (span I).smul_mem c (power (0 : I → ℝ) 0)
  simpa [Pi.smul_def] using he

theorem var (i : I) : (fun x => (x i : ℂ)) ∈ span I := by
  classical
  have he := power (Pi.single i (1:ℝ)) 1
  rw [pow_one] at he
  convert he using 1
  funext x
  simp [linear, Pi.single_apply]

theorem of_poly {f : (I → ℝ) → ℝ} (h : Poly (fun i x => x i) f) :
    (fun x => (f x : ℂ)) ∈ span I := by
  induction h with
  | const c => exact const _
  | var i => exact var i
  | add _ _ h k =>
    simp only [Pi.add_apply,Complex.ofReal_add]
    exact Submodule.add_mem _ h k
  | mul _ _ h k =>
    simp only [Pi.mul_apply,Complex.ofReal_mul]
    exact mul h k

theorem expansion (f : Fin 2 → (I → ℝ) → ℂ) (h : ∀ j, f j ∈ span I) :
    ∃ (n : ℕ) (F : Expansion I (Fin n)),
      ∀ (Λ : Type) (X : I → Λ → ℝ) (j : Fin 2) (x : Λ),
        F.evaluate X j x = f j (fun i => X i x) := by
  classical
  choose A hA using fun j => Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show f j ∈ Submodule.span ℂ (Set.range (basis (I := I))) from h j)
  let t := Finset.univ.biUnion fun j => (A j).support
  let e := (Fintype.equivFin (↥t)).symm
  let F : Expansion I (Fin (Fintype.card (↥t))) :=
    { n := fun i => (e i).val.2
      degree := t.sup Prod.snd
      bound := fun i => Finset.le_sup (f := Prod.snd) (e i).property
      dir := Matrix.of fun j i => (e i).val.1 j
      amp := Matrix.of fun i j => A j (e i).val }
  refine ⟨_,F,?_⟩
  intro Λ X j x
  have ht : (A j).support ⊆ t :=
    fun i hi => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
  let g := fun a => A j a • basis a
  have he : f j = ∑ a ∈ t, g a := by
    refine (hA j).symm.trans (Finset.sum_subset ht ?_)
    intro a _ hne
    simp [Finsupp.notMem_support_iff.mp hne]
  rw [he,← Finset.sum_attach,Finset.sum_apply, Expansion.evaluate]
  change _ = ∑ a : ↥t, g a.val (fun i => X i x)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [F,g,Expansion.linear,basis,linear,Pi.smul_apply,smul_eq_mul,
    Matrix.of_apply,Pi.pow_apply]

end Directions

end Ordered.MeridianApprox
end
