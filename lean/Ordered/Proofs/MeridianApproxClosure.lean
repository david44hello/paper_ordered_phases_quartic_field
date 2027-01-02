-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensity
public import Aesop.Main
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! Section 22. Polynomial approximation on Gaussian slices. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

variable {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ι → Ω → ℝ} {p : ℝ≥0∞} {f g : Ω → ℝ}

/-- Algebraic polynomials in finitely many of the designated smears. -/
inductive Poly (X : ι → Ω → ℝ) : (Ω → ℝ) → Prop where
  | const (c : ℝ) : Poly X (fun _ => c)
  | var (i : ι) : Poly X (X i)
  | add {f g : Ω → ℝ} : Poly X f → Poly X g → Poly X (f + g)
  | mul {f g : Ω → ℝ} : Poly X f → Poly X g → Poly X (f * g)

theorem Poly.measurable (hx : ∀ i, Measurable (X i)) (hf : Poly X f) : Measurable f := by
  induction hf with
  | const => exact measurable_const
  | var i => exact hx i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem twice (p : ℝ≥0∞) : ENNReal.HolderTriple (2*p) (2*p) p where
  inv_add_inv_eq_inv := by
    rw [← two_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num)]

theorem two_fact (p : ℝ≥0∞) [Fact (1 ≤ p)] : Fact (1 ≤ 2 * p) :=
  ⟨(Fact.out : 1 ≤ p).trans (by rw [two_mul]; exact le_self_add)⟩

/-- Joint continuity of multiplication between three Lp spaces. -/
def prodLp {𝕜 : Type} [RCLike 𝕜] (μ : Measure Ω) (p q r : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r] :
    Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q μ →L[𝕜] Lp 𝕜 r μ :=
  (ContinuousLinearMap.mul 𝕜 𝕜).holderL μ p q r

theorem prodLp_ae {𝕜 : Type} [RCLike 𝕜] {q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r]
    (a : Lp 𝕜 p μ) (b : Lp 𝕜 q μ) :
    ⇑(prodLp μ p q r a b) =ᵐ[μ] fun x => a x * b x :=
  (ContinuousLinearMap.mul 𝕜 𝕜).coeFn_holder a b

theorem prodLp_toLp {𝕜 : Type} [RCLike 𝕜] {q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r]
    {u v : Ω → 𝕜} (hu : MemLp u p μ) (hv : MemLp v q μ) (h : MemLp (u*v) r μ) :
    h.toLp _ = prodLp μ p q r (hu.toLp u) (hv.toLp v) := by
  apply Lp.ext
  refine h.coeFn_toLp.trans (EventuallyEq.trans ?_
    (prodLp_ae (r := r) (hu.toLp u) (hv.toLp v)).symm)
  exact (hu.coeFn_toLp.mul hv.coeFn_toLp).symm

/-- Dominated convergence on actual Lp vectors. -/
theorem dominated_lp [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : ℕ → Ω → ℝ} (hF : ∀ n, MemLp (F n) p μ) (hf : MemLp f p μ)
    (hg : MemLp g p μ) (hb : ∀ n x, ‖F n x‖ ≤ g x)
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp _) atTop (𝓝 (hf.toLp _)) := by
  have h0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr := ENNReal.toReal_pos h0 hp
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF f hf]
  let G := fun x => ‖g x‖ + ‖f x‖
  have hG : MemLp G p μ := hg.norm.add hf.norm
  have H : Tendsto (fun n => ∫⁻ x, ‖(F n - f) x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have hm (n) : AEMeasurable (fun x => ‖(F n - f) x‖ₑ ^ p.toReal) μ :=
      ((hF n).sub hf).aestronglyMeasurable.eNorm.pow_const _
    have he (n) : ∀ᵐ x ∂μ, ‖(F n - f) x‖ₑ ^ p.toReal ≤ ‖G x‖ₑ ^ p.toReal := by
      refine ae_of_all _ fun x => ENNReal.rpow_le_rpow ?_ hr.le
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
        ((add_le_add_left ((hb n x).trans (Real.le_norm_self _)) _).trans (Real.le_norm_self _)))
    have hl : ∀ᵐ x ∂μ, Tendsto (fun n => ‖(F n - f) x‖ₑ ^ p.toReal) atTop (𝓝 0) := by
      refine ae_of_all _ fun x => ?_
      have h := (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp ((ht x).sub_const (f x)).eNorm
      simpa [Function.comp_def,Pi.sub_apply,ENNReal.zero_rpow_of_pos hr] using h
    simpa using tendsto_lintegral_of_dominated_convergence' _ hm he
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top h0 hp hG.eLpNorm_lt_top).ne hl
  simp_rw [fun n => eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 hp
    ((hF n).sub hf).aestronglyMeasurable]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] using
    (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp H

def polynomials (μ : Measure Ω) (X : ι → Ω → ℝ) (p : ℝ≥0∞) : Set (Lp ℝ p μ) :=
  {v | ∃ f, Poly X f ∧ ⇑v =ᵐ[μ] f}

/-- Simultaneous membership in all finite Lp closures. This does not
require one fixed approximating sequence to work for every exponent. -/
structure Good (μ : Measure Ω) (X : ι → Ω → ℝ) (f : Ω → ℝ) : Prop where
  mem : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → MemLp f p μ
  close : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞),
    (mem p hp).toLp _ ∈ closure (polynomials μ X p)

namespace Good

theorem basic (hf : Poly X f) (hm : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → MemLp f p μ) :
    Good μ X f :=
  ⟨hm,fun p _ hp => subset_closure ⟨f,hf,(hm p hp).coeFn_toLp⟩⟩

theorem const [IsFiniteMeasure μ] (c : ℝ) : Good μ X (fun _ => c) :=
  basic (.const c) fun _ _ _ => memLp_const _

theorem add (hf : Good μ X f) (hg : Good μ X g) : Good μ X (f + g) := by
  refine ⟨fun p _ hp => (hf.mem p hp).add (hg.mem p hp),?_⟩
  intro p _ hp
  have hm : MapsTo (fun v : Lp ℝ p μ × Lp ℝ p μ => v.1 + v.2)
      (polynomials μ X p ×ˢ polynomials μ X p) (polynomials μ X p) := by
    rintro ⟨a,b⟩ ⟨⟨u,hu,ea⟩,v,hv,eb⟩
    exact ⟨_,hu.add hv,(Lp.coeFn_add a b).trans (ea.add eb)⟩
  rw [MemLp.toLp_add (hf.mem p hp) (hg.mem p hp)]
  exact hm.closure (continuous_fst.add continuous_snd)
    (show ((hf.mem p hp).toLp _,(hg.mem p hp).toLp _) ∈ _ by
      rw [closure_prod_eq]; exact ⟨hf.close p hp,hg.close p hp⟩)

theorem closure_mul {q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderTriple q q p] {u v : Lp ℝ q μ}
    (hu : u ∈ closure (polynomials μ X q)) (hv : v ∈ closure (polynomials μ X q)) :
    prodLp μ q q p u v ∈ closure (polynomials μ X p) := by
  let B := prodLp (𝕜 := ℝ) μ q q p
  have hm : MapsTo (fun x : Lp ℝ q μ × Lp ℝ q μ => B x.1 x.2)
      (polynomials μ X q ×ˢ polynomials μ X q) (polynomials μ X p) := by
    rintro ⟨a,b⟩ ⟨⟨r,hr,ea⟩,s,hs,eb⟩
    refine ⟨_,hr.mul hs,?_⟩
    exact (prodLp_ae (r := p) a b).trans (ea.mul eb)
  have hmem : (u,v) ∈ closure (polynomials μ X q ×ˢ polynomials μ X q) := by
    rw [closure_prod_eq]
    exact ⟨hu,hv⟩
  exact (hm.closure B.continuous₂) hmem

theorem mul (hf : Good μ X f) (hg : Good μ X g) : Good μ X (f * g) := by
  have hmem (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) : MemLp (f*g) p μ := by
    let := twice p
    let := two_fact p
    exact (hf.mem (2*p) (by finiteness)).mul (hg.mem (2*p) (by finiteness))
  refine ⟨hmem,?_⟩
  intro p _ hp
  let := twice p
  let := two_fact p
  have hp' : 2*p ≠ ∞ := by finiteness
  rw [prodLp_toLp (hf.mem (2*p) hp') (hg.mem (2*p) hp') (hmem p hp)]
  exact closure_mul (hf.close _ hp') (hg.close _ hp')

theorem limit {F : ℕ → Ω → ℝ} (hF : ∀ n, Good μ X (F n)) (hf : Measurable f)
    (hg : ∀ p [Fact (1 ≤ p)], p ≠ ∞ → MemLp g p μ)
    (hb : ∀ n x, ‖F n x‖ ≤ g x) (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Good μ X f := by
  have hm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) : MemLp f p μ :=
    (hg p hp).mono' hf.aestronglyMeasurable (ae_of_all _ fun x =>
      le_of_tendsto' (ht x).norm (fun n => hb n x))
  exact ⟨hm,fun p _ hp => isClosed_closure.mem_of_tendsto
    (dominated_lp hp (fun n => (hF n).mem p hp) (hm p hp) (hg p hp) hb ht)
    (Eventually.of_forall fun n => (hF n).close p hp)⟩

end Good

end Ordered.MeridianApprox
end
