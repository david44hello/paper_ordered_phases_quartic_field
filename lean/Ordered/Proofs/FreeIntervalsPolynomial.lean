-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsSmooth

/-! §22. Reduction of slice realization to the usual polynomial property
of Wiener–Itô chaoses and coordinates on a ring basis. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

open scoped Real

def Algebraic (S : Slice P μ ι) (v : Ω → ℂ) : Prop :=
  ∃ f : S.Half × S.Half, v =ᵐ[μ] S.halfComplex f

namespace Algebraic
variable {u v : Ω → ℂ}
omit [IsProbabilityMeasure μ]

theorem congr (hu : Algebraic S u) (he : u =ᵐ[μ] v) : Algebraic S v := by
  obtain ⟨f,hf⟩ := hu
  exact ⟨f,he.symm.trans hf⟩

theorem const (z : ℂ) : Algebraic S (fun _ => z) :=
  ⟨(⟨_,Poly.const z.re⟩,⟨_,Poly.const z.im⟩),ae_of_all _ fun _ => (Complex.re_add_im z).symm⟩

theorem generator (l : ι) : Algebraic S (vector S false l) := by
  refine ⟨(⟨_,Poly.var l⟩,⟨_,Poly.const 0⟩),(vector_ae _ _ _).trans ?_⟩
  exact ae_of_all _ fun x => by simp [Slice.halfComplex,mirror]

theorem add (hu : Algebraic S u) (hv : Algebraic S v) : Algebraic S (u+v) := by
  obtain ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,hf⟩ := hu
  obtain ⟨⟨⟨p,hp⟩,⟨q,hq⟩⟩,hg⟩ := hv
  refine ⟨(⟨_,hx.add hp⟩,⟨_,hy.add hq⟩),(hf.add hg).trans ?_⟩
  exact ae_of_all _ fun ω => by simp [Slice.halfComplex]; ring

theorem mul (hu : Algebraic S u) (hv : Algebraic S v) : Algebraic S (u*v) := by
  obtain ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,hf⟩ := hu
  obtain ⟨⟨⟨p,hp⟩,⟨q,hq⟩⟩,hg⟩ := hv
  refine ⟨(⟨_,(hx.mul hp).add ((Poly.const (-1)).mul (hy.mul hq))⟩,
    ⟨_,(hx.mul hq).add (hy.mul hp)⟩),(hf.mul hg).trans ?_⟩
  refine ae_of_all _ fun ω => ?_
  simp only [Pi.mul_apply,Slice.halfComplex,Pi.add_apply,Complex.ofReal_add,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem zero : Algebraic S (0 : H μ) :=
  (const 0).congr (Lp.coeFn_zero ℂ 2 μ).symm

theorem plus {x y : H μ} (hx : Algebraic S x) (hy : Algebraic S y) : Algebraic S (⇑(x+y)) :=
  (hx.add hy).congr (Lp.coeFn_add x y).symm

theorem scale {x : H μ} (hx : Algebraic S x) (c : ℂ) : Algebraic S (⇑(c • x)) :=
  ((const c).mul hx).congr (Lp.coeFn_smul c x).symm

theorem sum {I : Type} (s : Finset I) {v : I → H μ} (h : ∀ i, Algebraic S (v i)) :
    Algebraic S (⇑(∑ i ∈ s, v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).plus ih

theorem of_adjoin {I : Type} {f : I → Ω → ℂ} (hf : ∀ i, Algebraic S (f i))
    (hv : v ∈ Algebra.adjoin ℂ (range f)) : Algebraic S v := by
  induction hv using Algebra.adjoin_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact hf i
  | algebraMap z => exact const z
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy

end Algebraic

/-- Standard Gaussian chaos input. The one-particle map is specified in
coordinates, and a Wick product of arbitrary one-particle directions is a
polynomial in those directions. There is no half-space assumption here. -/
structure WienerIto (S : Slice P μ ι) (e : OrthonormalBasis (Index E) ℂ E) where
  field : First E →ₗ[ℂ] H μ
  vacuum : S.J (MeridianDensity.vacuum _) = Slice.one (μ := μ)
  degree : ∀ v m, m ≠ 1 → S.J.symm (field v) m = 0
  first : ∀ v (w : Word (Index E) 1), (S.J.symm (field v) 1).val w = MeridianDensity.coord e v (w 0)
  wickPolynomial : ∀ {m : ℕ} (v : Fin m → First E),
    ∃ f ∈ Algebra.adjoin ℂ (range (fun i => ⇑(field (v i)))),
      ⇑(S.J (lp.single 2 m (wick e v))) =ᵐ[μ] f

def Smooth.Covers (A : Smooth S) (e : OrthonormalBasis (Index E) ℂ E) : Prop :=
  ∀ (s : Smear) (i : Index E), ∃ j, A.smear j = s ∧ A.ring j = e i

namespace WienerIto
variable {e : OrthonormalBasis (Index E) ℂ E} (W : WienerIto S e)
  {A : Smooth S} (hc : A.Covers e)

theorem normalization (P : Rings E) (k : ℤ) (i : Index E) :
    P.weight 0 k i = Real.sqrt (2*π) * normal P k i := by
  have h : 0 < Real.sqrt (2*π) := Real.sqrt_pos.mpr Real.two_pi_pos
  simp only [MeridianDensity.Rings.weight,neg_zero,zero_mul,Real.exp_zero,one_div,normal,
    Real.sqrt_mul Real.two_pi_pos.le,mul_inv]
  rw [← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

theorem basis_field (A : Smooth S) (j : ι) :
    W.field (rawSmear (P.raw e) (P.raw_bound e) (A.smear j) (A.ring j)) =
      (↑(Real.sqrt (2*π)) : ℂ) • vector S false j := by
  apply S.J.symm.injective
  rw [map_smul]
  apply MeridianDensity.Symbol.ext
  intro m w
  by_cases hm : m = 1
  · subst m
    have he := (A.coordinates false j).coord w
    rw [W.first]
    change e.repr ((A.smear j).coeff (w 0).1 • P.rebase e (w 0).1
        (diagonal (P.basis (w 0).1)
          (fun i => (P.weight 0 (w 0).1 i : ℂ)) (A.ring j))) (w 0).2 =
      (Real.sqrt (2*π) : ℂ) * (S.J.symm (vector S false j) 1).val w
    rw [he]
    simp only [map_smul,PiLp.smul_apply,smul_eq_mul,rebase_apply,diagonal_apply,
      normalization,Complex.ofReal_mul,coeffSide,Bool.false_eq_true,ite_false]
    ring
  rw [W.degree _ m hm]
  have hh := (A.coordinates false j).degree m hm
  simp [hh]

include hc in
theorem raw_algebraic (s : Smear) (x : E) :
    Algebraic S (W.field (rawSmear (P.raw e) (P.raw_bound e) s x)) := by
  let T : E →ₗ[ℂ] First E := {
    toFun := rawSmear (P.raw e) (P.raw_bound e) s
    map_add' := by intro x y; apply lp.ext; funext k; simp [rawSmear,smul_add]
    map_smul' := by
      intro c x
      apply lp.ext
      funext k
      change s.coeff k • P.raw e k (c • x) = c • s.coeff k • P.raw e k x
      rw [map_smul,smul_comm] }
  change Algebraic S (W.field (T x))
  rw [← e.sum_repr x,map_sum,map_sum]
  apply Algebraic.sum
  intro i
  rw [map_smul,map_smul]
  apply Algebraic.scale
  obtain ⟨j,hj,he⟩ := hc s i
  have h := W.basis_field A j
  rw [hj,he] at h
  change Algebraic S (W.field (rawSmear (P.raw e) (P.raw_bound e) s (e i)))
  rw [h]
  exact (Algebraic.generator j).scale _

include hc in
theorem linear (x : Test E) : Algebraic S (W.field (P.unpropagated e x)) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; exact Algebraic.zero
  | add x y hx hy => rw [map_add,map_add]; exact hx.plus hy
  | single p c =>
    rw [unpropagated,Finsupp.linearCombination_single,map_smul]
    exact (W.raw_algebraic hc _ _).scale _

include W hc in
theorem polynomial (x : MeridianDensity.Polynomial E) : Algebraic S (S.J (P.rawPolynomial e x)) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; exact Algebraic.zero
  | add x y hx hy => rw [map_add,map_add]; exact hx.plus hy
  | single p c =>
    rw [rawPolynomial,Finsupp.linearCombination_single,map_smul]
    apply Algebraic.scale
    obtain ⟨f,hf,he⟩ := W.wickPolynomial (P.unpropagated e ∘ p.2)
    exact (Algebraic.of_adjoin (fun i => W.linear hc (p.2 i)) hf).congr he.symm

include W hc in
theorem realizes : S.Realizes e := by
  refine ⟨W.vacuum,fun x => ?_⟩
  obtain ⟨f,hf⟩ := W.polynomial hc x
  exact ⟨f,Lp.ext (hf.trans (S.boundary_ae f).symm)⟩

end WienerIto

end Ordered.MeridianApprox.FreeIntervals
end
