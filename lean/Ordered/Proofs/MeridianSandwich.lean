-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianBlocks

/-! An unbounded multiplier between two positive gaps. At fixed grid
one may use bounded rotation-invariant truncations for norm convergence.
No meridional factorization or Wick positivity is needed at a truncation.
The endpoint test is applied after removal of the truncation. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace Ordered.MeridianDensity
open Pressure
namespace Rings

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {ρ : ℝ → H →L[ℂ] H} {κ : ℝ}

omit [CompleteSpace H] in
theorem sector_closed_physical (ρ : ℝ → H →L[ℂ] H) (n : ℤ) :
    IsClosed (Pressure.sector ρ n : Set H) := by
  change IsClosed {v : H | ∀ t : ℝ, ρ t v = Complex.exp (n * t * Complex.I) • v}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_eq (ρ t).continuous (by fun_prop)

omit [CompleteSpace H] in
theorem limit_mode {B A : ℕ → H →L[ℂ] H} {U V : H →L[ℂ] H}
    {n : ℤ} {a : ℝ} (hb : Tendsto B atTop (𝓝 U)) (ha : Tendsto A atTop (𝓝 V))
    (h : ∀ i, ActsByShift (Pressure.sector ρ n) a (B i) (A i)) :
    ActsByShift (Pressure.sector ρ n) a U V := by
  have he (x : H) : Continuous (fun T : H →L[ℂ] H => T x) := by fun_prop
  constructor
  · intro x hx
    exact (sector_closed_physical ρ n).mem_of_tendsto ((he x).continuousAt.tendsto.comp hb)
      (Eventually.of_forall fun i => (h i).1 x hx)
  · intro x hx
    apply tendsto_nhds_unique ((he x).continuousAt.tendsto.comp ha)
    exact (((he x).continuousAt.tendsto.comp hb).const_smul (Real.exp a : ℂ)).congr'
      (Eventually.of_forall fun i => ((h i).2 x hx).symm)

structure Sandwich (P : Rings E) (D : Frame E ρ) (d : ℝ) where
  factors : ℕ → List (Insertion ρ)
  duration : ∀ i, ((factors i).map Insertion.d).sum = d
  base : H →L[ℂ] H
  twisted : ∀ κ : ℝ, |κ| < 1 → H →L[ℂ] H
  limit : Tendsto (fun i => P.product D (factors i)) atTop (𝓝 base)
  shifted : ∀ κ : ℝ, ∀ hk : |κ| < 1, Tendsto (fun i => P.tilted D (factors i) hk)
    atTop (𝓝 (twisted κ hk))

namespace Sandwich
variable {P : Rings E} {D : Frame E ρ} {d : ℝ} (S : Sandwich P D d)

def list (hk : |κ| < 1) (i : ℕ) := (S.factors i).map (fun X => X.factor P D hk)

theorem mode (hk : |κ| < 1) (n : ℤ) :
    ActsByShift (Pressure.sector ρ n) (κ * n * d / P.radius) S.base (S.twisted κ hk) := by
  apply limit_mode S.limit (S.shifted κ hk)
  intro i
  have ht : ShiftBlock.duration (S.list hk i) = d := by
    simp only [list,ShiftBlock.duration,List.map_map]
    exact S.duration i
  have he := ShiftBlock.shift_prod (S.list hk i) n
  rw [ht] at he
  simpa only [list,ShiftBlock.transfer,ShiftBlock.twist,List.map_map] using! he

theorem adjoints (hk : |κ| < 1) :
    ActsByShift (Pressure.sector ρ 0) 0 S.base.adjoint (S.twisted κ hk).adjoint := by
  have hadj : Continuous (fun K : H →L[ℂ] H => K.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  apply limit_mode (hadj.continuousAt.tendsto.comp S.limit)
    (hadj.continuousAt.tendsto.comp (S.shifted κ hk))
  intro i
  simpa only [list,Function.comp_apply,ShiftBlock.transfer,ShiftBlock.twist,List.map_map] using!
    ShiftBlock.adjoint_prod (S.list hk i)

def block (hk : |κ| < 1) : ShiftBlock (Pressure.sector ρ) P.radius κ where
  d := d
  base := S.base
  twisted := S.twisted κ hk
  mode := S.mode hk
  base_adj := (S.adjoints hk).1
  twisted_adj x hx := by
    rw [(S.adjoints hk).2 x hx]
    exact (Pressure.sector ρ 0).smul_mem _ ((S.adjoints hk).1 x hx)

theorem model {b : ℝ} (hb : 0 < b) (e : OrthonormalBasis (Index E) ℂ E)
    (h : ∀ κ : ℝ, ∀ hk : |κ| < 1, ∀ p : Polynomial E, ∃ y : H,
      ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ F : P.Sample, ∀ᶠ N in atTop,
        dist (F.gramAt N) (endpointGram (S.twisted κ hk) k (D.J (vacuum _))
          (D.J ((P.free hb.le).second (P.rawPolynomial e p))) y) ≤ ε) :
    BlockModel (Pressure.sector ρ) d P.radius S.base := by
  intro κ hk
  refine ⟨[S.block hk],by simp [ShiftBlock.duration,block],by simp [ShiftBlock.transfer,block],?_⟩
  apply P.testLimits_of_cutoffs e hb D.J _ D.zero
  simpa only [ShiftBlock.twist,List.map_singleton,List.prod_singleton,block] using! h κ hk

theorem invariant (θ : ℝ) : Commute S.base (ρ θ) :=
  P.commute_of_limit D S.factors S.limit θ

end Sandwich
end Rings
end Ordered.MeridianDensity
end
