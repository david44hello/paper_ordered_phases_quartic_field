-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensity
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Section 22. The same finite list of bounded insertions gives the
untwisted operator for every shift. On the physical slice the rotations
and the heat operators are transported by a common isometric chart. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace Ordered.MeridianDensity
open Pressure
namespace Rings

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {ρ : ℝ → H →L[ℂ] H} {κ : ℝ}

/-- A Gaussian chaos chart respecting the rotation of the slice. -/
structure Frame (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : ℝ → H →L[ℂ] H) where
  J : Space E ≃ₗᵢ[ℂ] H
  rot : ∀ t u, ρ t (J u) = J ((rotation (Index E) t).second u)

namespace Frame
variable (D : Frame E ρ)

omit [CompleteSpace H] [FiniteDimensional ℂ E] in
theorem sector_mem (x : Space E) (n : ℤ) :
    D.J x ∈ Pressure.sector ρ n ↔ x ∈ MeridianDensity.sector (Index E) n := by
  rw [sector_eq]
  constructor
  · intro h t
    apply D.J.injective
    rw [← D.rot,map_smul]
    exact h t
  · intro h t
    rw [D.rot,h t,map_smul]

theorem zero : D.J (vacuum _) ∈ Pressure.sector ρ 0 :=
  (D.sector_mem _ _).mpr (vacuum_zero _)

omit [FiniteDimensional ℂ E] in
theorem adjoint_eq (T : Space E →L[ℂ] Space E) :
    (D.J.conjStarAlgEquiv T).adjoint = D.J.conjStarAlgEquiv T.adjoint := by
  simpa only [ContinuousLinearMap.star_eq_adjoint] using
    (map_star D.J.conjStarAlgEquiv T).symm

theorem moves (T : Space E →L[ℂ] Space E) (n : ℤ)
    (h : ∀ x ∈ MeridianDensity.sector (Index E) n, T x ∈ MeridianDensity.sector (Index E) n)
    (x : H) (hx : x ∈ Pressure.sector ρ n) :
    D.J.conjStarAlgEquiv T x ∈ Pressure.sector ρ n := by
  obtain ⟨y,rfl⟩ := D.J.surjective x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  exact (D.sector_mem _ _).mpr (h _ ((D.sector_mem _ _).mp hx))

def push {R : ℝ} (A : ShiftBlock (MeridianDensity.sector (Index E)) R κ) :
    ShiftBlock (Pressure.sector ρ) R κ where
  d := A.d
  base := D.J.conjStarAlgEquiv A.base
  twisted := D.J.conjStarAlgEquiv A.twisted
  mode n := by
    refine ⟨D.moves _ _ (A.mode n).1,?_⟩
    intro x hx
    obtain ⟨y,rfl⟩ := D.J.surjective x
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,
      (A.mode n).2 _ ((D.sector_mem _ _).mp hx),map_smul]
  base_adj := by rw [D.adjoint_eq]; exact D.moves _ _ A.base_adj
  twisted_adj := by rw [D.adjoint_eq]; exact D.moves _ _ A.twisted_adj

end Frame

/-- Invariance and self-adjointness of an insertion at a single time.
The real multipliers in the approximation act on the physical slice. -/
structure Insertion (ρ : ℝ → H →L[ℂ] H) where
  d : ℝ
  positive : 0 < d
  T : H →L[ℂ] H
  real : T.adjoint = T
  invariant : ∀ t, Commute T (ρ t)

namespace Insertion

variable (X : Insertion ρ) (P : Rings E) (D : Frame E ρ)

theorem preserves (n : ℤ) (x : H) (hx : x ∈ Pressure.sector ρ n) :
    X.T x ∈ Pressure.sector ρ n := by
  intro t
  change (ρ t * X.T) x = _
  rw [← (X.invariant t).eq]
  change X.T (ρ t x) = _
  rw [hx t,map_smul]

def plain := X.T * D.J.conjStarAlgEquiv (P.free X.positive.le).second

def shifted (hk : |κ| < 1) := X.T * D.J.conjStarAlgEquiv (P.twisted X.positive.le hk.le).second

def factor (hk : |κ| < 1) : ShiftBlock (Pressure.sector ρ) P.radius κ where
  d := X.d
  base := X.plain P D
  twisted := X.shifted P D hk
  mode n := by
    have h : ActsByShift (Pressure.sector ρ n) 0 X.T X.T :=
      ⟨X.preserves n,fun x _ => by simp⟩
    rw [← zero_add (κ * (n:ℝ) * X.d / P.radius)]
    exact h.mul ((D.push (P.block X.positive.le hk.le)).mode n)
  base_adj x hx := by
    rw [plain,← ContinuousLinearMap.star_eq_adjoint,star_mul,
        ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,X.real]
    exact (D.push (P.block X.positive.le hk.le)).base_adj _ (X.preserves _ x hx)
  twisted_adj x hx := by
    rw [shifted,← ContinuousLinearMap.star_eq_adjoint,star_mul,
        ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,X.real]
    exact (D.push (P.block X.positive.le hk.le)).twisted_adj _ (X.preserves _ x hx)

end Insertion

variable (P : Rings E) (D : Frame E ρ) (L : List (Insertion ρ))

def product := (L.map (fun X => X.plain P D)).prod
def tilted (hk : |κ| < 1) := (L.map (fun X => X.shifted P D hk)).prod

theorem symbol_commute {ι : Type} (S T : Symbol ι) : Commute S.second T.second := by
  apply ContinuousLinearMap.ext
  intro v
  change S.second (T.second v) = T.second (S.second v)
  apply Symbol.ext
  intro m w
  simp only [Symbol.second_apply,mul_left_comm]

theorem free_commute {d : ℝ} (hd : 0 ≤ d) (θ : ℝ) :
    Commute (D.J.conjStarAlgEquiv (P.free hd).second) (ρ θ) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := D.J.surjective x
  change D.J.conjStarAlgEquiv (P.free hd).second (ρ θ (D.J y)) =
    ρ θ (D.J.conjStarAlgEquiv (P.free hd).second (D.J y))
  simp only [D.rot,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  exact congrArg D.J (DFunLike.congr_fun
    (symbol_commute (P.free hd) (rotation (Index E) θ)).eq y)

theorem product_commute (θ : ℝ) : Commute (P.product D L) (ρ θ) := by
  induction L with
  | nil => simp [product]
  | cons x xs ih =>
    change Commute (x.plain P D * P.product D xs) _
    exact ((x.invariant θ).mul_left (P.free_commute D x.positive.le θ)).mul_left ih

theorem commute_of_limit (X : ℕ → List (Insertion ρ)) {T : H →L[ℂ] H}
    (h : Tendsto (fun n => P.product D (X n)) atTop (𝓝 T)) (θ : ℝ) :
    Commute T (ρ θ) := by
  have he := h.mul_const (ρ θ)
  have he' := h.const_mul (ρ θ)
  exact tendsto_nhds_unique
    (he.congr' (Eventually.of_forall fun n => (P.product_commute D (X n) θ).eq)) he'

theorem finite_model {b : ℝ} (hb : 0 < b) (e : OrthonormalBasis (Index E) ℂ E)
    (h : ∀ κ : ℝ, ∀ hk : |κ| < 1, ∀ p : Polynomial E, ∃ y : H,
      ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ S : P.Sample, ∀ᶠ N in atTop,
        dist (S.gramAt N) (endpointGram (P.tilted D L hk) k (D.J (vacuum _))
          (D.J ((P.free hb.le).second (P.rawPolynomial e p))) y) ≤ ε) :
    BlockModel (Pressure.sector ρ) (L.map Insertion.d).sum P.radius (P.product D L) := by
  intro κ hk
  let A := L.map (fun X => X.factor P D hk)
  refine ⟨A,?_,?_,P.testLimits_of_cutoffs e hb D.J A D.zero ?_⟩
  · simp only [A,ShiftBlock.duration,List.map_map]
    rfl
  · simp only [A,ShiftBlock.transfer,List.map_map]
    rfl
  · have he : ShiftBlock.twist A = P.tilted D L hk := by
      simp only [A,ShiftBlock.twist,List.map_map]
      rfl
    rw [he]
    exact h κ hk

end Rings
end Ordered.MeridianDensity
end
