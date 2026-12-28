-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityTensor
public import Ordered.Proofs.PressureReflection

/-! Section 22. Finite Wick polynomials in the Hilbert direct sum. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

/-- Finite combinations of ordinary ring smears. -/
abbrev Test (E : Type) := (Smear × E) →₀ ℂ

/-- A polynomial is a finite linear combination of lists of linear tests.
The degree is part of each summand's index. -/
abbrev Monomial (E : Type) := Σ m : ℕ, Fin m → Test E
abbrev Polynomial (E : Type) := Monomial E →₀ ℂ

/-- The Hilbert direct sum of the closed symmetric sectors. -/
abbrev Fock (ι : Type) := lp (Chaos ι) 2

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (e : OrthonormalBasis ι ℂ E) (P : Propagator E)

def test : Test E →ₗ[ℂ] First E :=
  Finsupp.linearCombination ℂ (fun x : Smear × E => P.smear x.1 x.2)

theorem range_test : LinearMap.range (test P) = P.space := by
  rw [test,Finsupp.range_linearCombination,Propagator.space]
  congr 1
  ext v
  exact ⟨fun ⟨⟨s,w⟩,h⟩ => ⟨s,w,h.symm⟩, fun ⟨s,w,h⟩ => ⟨(s,w),h.symm⟩⟩

def monomial (p : Monomial E) : Fock ι :=
  lp.single 2 p.1 (wick e (test P ∘ p.2))

def polynomial : Polynomial E →ₗ[ℂ] Fock ι :=
  Finsupp.linearCombination ℂ (monomial e P)

theorem poly_monomial (p : Monomial E) :
    polynomial e P (Finsupp.single p 1) = monomial e P p := by
  rw [polynomial,Finsupp.linearCombination_single,one_smul]

theorem poly_dense [CompleteSpace E] : DenseRange (polynomial e P) := by
  change Dense ((LinearMap.range (polynomial e P)) : Set (Fock ι))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  apply lp.ext
  funext m
  change v m = 0
  apply wick_half_separates e P
  intro u hu
  have hpre (i) : ∃ t, test P t = u i := by
    change u i ∈ LinearMap.range (test P)
    rw [range_test]
    exact hu i
  choose t ht using hpre
  have hm : monomial e P ⟨m,t⟩ ∈ LinearMap.range (polynomial e P) :=
    ⟨_,poly_monomial e P _⟩
  have he := Submodule.inner_right_of_mem_orthogonal
    ((LinearMap.range (polynomial e P)).le_topologicalClosure hm) hv
  change ⟪lp.single 2 m (wick e (test P ∘ t)),v⟫_ℂ = 0 at he
  rw [lp.inner_single_left,show test P ∘ t = u from funext ht] at he
  exact he

def vacuum (ι : Type) : Fock ι := by
  classical
  exact lp.single 2 0 (⟨lp.single 2 (fun i : Fin 0 => (Fin.elim0 i : Modes ι)) (1 : ℂ), by
    intro w σ
    rw [show w ∘ σ = w from funext (fun i => Fin.elim0 i)]⟩ : Chaos ι 0)

theorem vacuum_norm (ι : Type) : ‖vacuum ι‖ = 1 := by
  classical
  rw [vacuum, lp.norm_single (by norm_num)]
  change ‖(lp.single 2 _ (1:ℂ) : Power ι 0)‖ = 1
  rw [lp.norm_single (by norm_num), norm_one]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : ℤ → Submodule ℂ H} {R κ : ℝ}

/-- The remaining finite Wick input is indexed by concrete polynomials only.
The companion vector must be chosen before the repetition count k. -/
theorem testLimits [CompleteSpace E] (J : Fock ι ≃ₗᵢ[ℂ] H)
    (L : List (ShiftBlock M R κ)) (h0 : J (vacuum ι) ∈ M 0)
    (h : ∀ p : Polynomial E, ∃ y : H, ∀ k : ℕ, 0 < k → ∃ W : ℕ → WickSample,
      Tendsto (fun l => (W l).gram) atTop
        (𝓝 (endpointGram (ShiftBlock.twist L) k (J (vacuum ι)) (J (polynomial e P p)) y))) :
    ShiftBlock.TestLimits L := by
  have hd : DenseRange (fun p => J (polynomial e P p)) :=
    J.surjective.denseRange.comp (poly_dense e P) J.continuous
  refine ⟨J (vacuum ι),_,h0,(J.norm_map _).trans (vacuum_norm _),hd,?_⟩
  rintro x ⟨p,rfl⟩
  exact h p

end Ordered.MeridianDensity
end
