-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxPolarization
public import Ordered.Proofs.MeridianApproxPathData

/-! Section 22. Coordinate readings of the positive and reflected halves. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer
variable {I Λ Ω ι E : Type} [Fintype I] [MeasurableSpace Λ]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

abbrev RealPoly (I : Type) := {f : (I → ℝ) → ℝ // Poly (fun i x => x i) f}

/-- Two real coordinate polynomials representing one complex observation. -/
abbrev Observable (I : Type) := RealPoly I × RealPoly I

def value (F : Observable I) (x : I → ℝ) := (F.1.val x : ℂ) + (F.2.val x : ℂ) * Complex.I

/-- The basic half product and the two readings of the undamped exterior
polynomial. These are just coordinate polynomials, with no normal ordering. -/
structure Readout (I : Type) where
  inside : RealPoly I
  first : Observable I
  last : Observable I

namespace Readout
variable (R : Readout I)

def column (j : Fin 2) (x : I → ℝ) : ℂ :=
  if j = 0 then R.inside.val x else
    (R.inside.val x : ℂ) * conj (value R.first x) * value R.last x

theorem value_mem (F : Observable I) : value F ∈ Directions.span I :=
  Submodule.add_mem _ (Directions.of_poly F.1.property)
    (Directions.mul (Directions.of_poly F.2.property) (Directions.const Complex.I))

theorem conj_mem (F : Observable I) :
    (fun x => conj (value F x)) ∈ Directions.span I := by
  simp only [value,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  exact Submodule.add_mem _ (Directions.of_poly F.1.property)
    (Directions.mul (Directions.of_poly F.2.property) (Directions.const (-Complex.I)))

theorem column_mem (j : Fin 2) : R.column j ∈ Directions.span I := by
  unfold column
  split_ifs
  · exact Directions.of_poly R.inside.property
  · exact Directions.mul
      (Directions.mul (Directions.of_poly R.inside.property) (conj_mem R.first))
      (value_mem R.last)

theorem expansion :
    ∃ (n : ℕ) (F : Expansion I (Fin n)), ∀ (Λ : Type) (X : I → Λ → ℝ) (j : Fin 2) (x : Λ),
      F.evaluate X j x = R.column j (fun i => X i x) :=
  Directions.expansion _ R.column_mem

variable {η : Measure Λ} [IsProbabilityMeasure η] {x : ℕ → Λ → Ω}
  {l : List (Link μ)} {X Y : I → Λ → ℝ} {f : S.Half × S.Half}

/-- Pointwise check of which smear coordinates occur in each factor.
X denotes the reflected list and Y the unreflected list. -/
structure Reads (R : Readout I) (η : Measure Λ) (x : ℕ → Λ → Ω)
    (l : List (Link μ)) (X Y : I → Λ → ℝ) (f : S.Half × S.Half) : Prop where
  weights : ∀ᵐ ω ∂η, Link.read x l ω =
    (R.inside.val (fun i => X i ω) : ℂ) * R.inside.val (fun i => Y i ω)
  left : ∀ᵐ ω ∂η, S.halfComplex f (x 0 ω) = value R.first (fun i => Y i ω)
  right : ∀ᵐ ω ∂η, S.halfComplex f (x l.length ω) = value R.last (fun i => Y i ω)
  reflected_left : ∀ᵐ ω ∂η, S.halfComplex f (S.θ (x 0 ω)) = value R.first (fun i => X i ω)
  reflected_right : ∀ᵐ ω ∂η, S.halfComplex f (S.θ (x l.length ω)) = value R.last (fun i => X i ω)

omit [Fintype I] [IsProbabilityMeasure η] in
theorem upper (h : R.Reads η x l X Y f) (hm : Link.Markov η x l)
    (i j : Fin 2) (hij : i ≤ j) :
    ∀ᵐ ω ∂η, conj (S.start f i j (x 0 ω)) * Link.read x l ω * S.start f i j (x l.length ω) =
      conj (R.column i (fun a => X a ω)) * R.column j (fun a => Y a ω) := by
  have hone : ⇑(Slice.one (μ := μ)) =ᵐ[μ] (fun _ => (1:ℂ)) := MemLp.coeFn_toLp _
  have h0 := (hm.stationary 0).quasiMeasurePreserving
  have hN := (hm.stationary l.length).quasiMeasurePreserving
  filter_upwards [h.weights,h.left,h.right,h.reflected_left,h.reflected_right,
    h0.ae_eq_comp hone,hN.ae_eq_comp hone,h0.ae_eq_comp (S.boundary_ae f),
    hN.ae_eq_comp (S.boundary_ae f),h0.ae_eq_comp (S.companion_ae f),
    hN.ae_eq_comp (S.companion_ae f)] with ω hw hl hr hrl hrr h1 h2 h3 h4 h5 h6
  simp only [Function.comp_apply] at h1 h2 h3 h4 h5 h6
  fin_cases i <;> fin_cases j <;> try exact (by decide : ¬ (1:Fin 2) ≤ 0) hij |>.elim
  all_goals
    simp [Slice.start,column,hw,h1,h2,h3,h4,h5,h6,Slice.companionFun,hl,hr,hrl,hrr]
  all_goals ring

end Readout

namespace Mesh

variable (L : Mesh S) (W : Window) {b : ℝ} (hb : 0 < b)

/-- A coordinate polynomial for each of the two exterior readings and
one for the combined positive-half product of inserted weights. -/
def Readings (L : Mesh S) (W : Window) (hb : 0 < b) : Prop :=
  ∀ (Y : Fin L.n → S.Half) (f : S.Half × S.Half) (k : ℕ), 0 < k →
    ∃ (D : Type) (_ : MetricSpace D) (_ : MeasurableSpace D) (_ : BorelSpace D)
      (_ : CompactSpace D) (_ : Nonempty D) (ν : Measure D) (_ : IsFiniteMeasure ν)
      (n : ℕ) (s : Smears P (Fin n) D) (v : s.Speeds) (B : Matrix (Fin n) (Fin n) ℂ)
      (R : Readout (Fin n)), ∀ r : ℝ,
      ∃ (Λ : Type) (_ : MeasurableSpace Λ) (η : Measure Λ) (_ : IsProbabilityMeasure η)
        (x : ℕ → Λ → Ω) (X Z : Fin n → Λ → ℝ),
        Link.Markov η x (L.path W hb Y k r) ∧
        Expansion.Ordinary η X Z (v.same ν B (-r)) (v.same ν B r)
          (Matrix.of fun i j => v.reflected.ordinary ν i j r) ∧
        R.Reads η x (L.path W hb Y k r) X Z f

theorem pathData (h : L.Readings W hb) : L.PathData W hb := by
  intro Y f k hk
  obtain ⟨D,md,sd,bd,cd,nd,ν,fν,n,s,v,B,R,hR⟩ := h Y f k hk
  obtain ⟨m,F,hF⟩ := R.expansion
  refine ⟨D,md,sd,bd,cd,nd,ν,fν,n,m,s,v,B,F,?_⟩
  intro r
  obtain ⟨Λ,mΛ,η,pη,x,X,Z,hm,hg,he⟩ := hR r
  refine ⟨Λ,mΛ,η,pη,x,X,Z,hm,hg,?_⟩
  intro i j hij
  simp_rw [hF]
  exact R.upper he hm i j hij

end Mesh

end Ordered.MeridianApprox
end
