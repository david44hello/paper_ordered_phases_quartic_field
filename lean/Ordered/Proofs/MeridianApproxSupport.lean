-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxReadings

/-! Section 22. Finite supports of the ordinary polynomial readings. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer
variable {Ω E ι I : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι} {b : ℝ}

namespace RealPoly
def one (I : Type) : RealPoly I := ⟨_,Poly.const 1⟩
def coord (i : I) : RealPoly I := ⟨_,Poly.var i⟩
def mul (a b : RealPoly I) : RealPoly I := ⟨_,a.property.mul b.property⟩

theorem prod {J : Type} [Fintype J] (f : J → RealPoly I) :
    Poly (fun i (x : I → ℝ) => x i) (fun x => ∏ j, (f j).val x) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Poly.const 1
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (f i).property.mul ih

end RealPoly

/-- A finite support reusable in any numbered coordinate list. -/
def Supported (X : ι → Ω → ℝ) (f : Ω → ℝ) (t : Finset ι) : Prop :=
  ∀ (I : Type) (v : ι → RealPoly I), ∃ p : RealPoly I, ∀ (s : Ω) (x : I → ℝ),
    (∀ i ∈ t, (v i).val x = X i s) → p.val x = f s

omit [MeasurableSpace Ω] in
theorem Poly.finite {X : ι → Ω → ℝ} {f : Ω → ℝ} (h : Poly X f) :
    ∃ t, Supported X f t := by
  classical
  induction h with
  | const c =>
    exact ⟨∅,fun _ _ => ⟨⟨_,Poly.const c⟩,fun _ _ _ => rfl⟩⟩
  | var i =>
    exact ⟨{i},fun _ v => ⟨v i,fun _ _ he => he i (by simp)⟩⟩
  | add _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    refine ⟨a ∪ b,fun I v => ?_⟩
    obtain ⟨p,hp⟩ := ha I v
    obtain ⟨q,hq⟩ := hb I v
    exact ⟨⟨_,p.property.add q.property⟩,fun s x hx => congrArg₂ (· + ·)
      (hp s x (fun i hi => hx i (Finset.mem_union_left _ hi)))
      (hq s x (fun i hi => hx i (Finset.mem_union_right _ hi)))⟩
  | mul _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    refine ⟨a ∪ b,fun I v => ?_⟩
    obtain ⟨p,hp⟩ := ha I v
    obtain ⟨q,hq⟩ := hb I v
    exact ⟨⟨_,p.property.mul q.property⟩,fun s x hx => congrArg₂ (· * ·)
      (hp s x (fun i hi => hx i (Finset.mem_union_left _ hi)))
      (hq s x (fun i hi => hx i (Finset.mem_union_right _ hi)))⟩

namespace Slice
variable (S : Slice P μ ι)

/-- Uniform list of half factors. These do not move as the rotation
parameter varies. -/
def split (l : ℝ → List (Link μ)) : Prop :=
  ∃ a : List S.Half, ∀ s, (l s).map Link.w = a.map (fun f => doubled S.θ f.val)

omit [IsProbabilityMeasure μ] in
theorem split_append {a b : ℝ → List (Link μ)} (ha : S.split a) (hb : S.split b) :
    S.split (fun s => a s ++ b s) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨u ++ v,fun s => by simp only [List.map_append,hu,hv]⟩

omit [IsProbabilityMeasure μ] in
theorem split_flat {J : Type} (t : List J) (l : J → ℝ → List (Link μ))
    (h : ∀ i, S.split (l i)) : S.split (fun s => t.flatMap fun i => l i s) := by
  induction t with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons i t ih =>
    simp only [List.flatMap_cons]
    exact S.split_append (h i) ih

omit [IsProbabilityMeasure μ] in
theorem split_repeat (l : ℝ → List (Link μ)) (h : S.split l) (k : ℕ) :
    S.split (fun s => (List.replicate k (l s)).flatten) := by
  induction k with
  | zero => exact ⟨[],fun _ => rfl⟩
  | succ k ih =>
    simp only [List.replicate_succ,List.flatten_cons]
    exact S.split_append h ih

def unit : S.Half := ⟨_,Poly.const 1⟩

omit [IsProbabilityMeasure μ] in
theorem doubled_unit : doubled S.θ S.unit.val = fun _ => 1 := by
  funext x
  exact one_mul _

theorem split_step (W : Window) (a : S.Step) (Y : S.Half) :
    S.split (S.stepLinks W a Y) :=
  ⟨[S.unit,Y],fun s => by
    simp only [stepLinks,Link.bare,List.map_cons,List.map_nil,doubled_unit]⟩

theorem split_bare (A : Op μ) : S.split (fun _ => [Link.bare A]) :=
  ⟨[S.unit],fun _ => by simp only [Link.bare,List.map_cons,List.map_nil,doubled_unit]⟩

end Slice

theorem Mesh.splits (L : Mesh S) (W : Window) (hb : 0 < b)
    (Y : Fin L.n → S.Half) (k : ℕ) : S.split (L.path W hb Y k) := by
  have h : S.split (L.ordinaryLinks W Y) :=
    S.split_append
      (S.split_flat _ _ fun i => S.split_step W (L.atStep i).flip (Y i))
      (S.split_flat _ _ fun i => S.split_step W (L.atStep i) (Y i))
  exact S.split_append (S.split_bare _) (S.split_append (S.split_repeat _ h k) (S.split_bare _))

end Ordered.MeridianApprox
end
