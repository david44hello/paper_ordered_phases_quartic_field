-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-! Gaussianity of a closed real linear span in L². Only the scalar
characteristic function at one is needed, since we subsequently test
against every real linear functional. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals

open ProbabilityTheory
namespace GaussianSpan

variable {Ω I T : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

abbrev H (P : Measure Ω) := Lp ℝ 2 P

def phi (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

def Identity (P : Measure Ω) (f : Ω → ℝ) : Prop :=
  (∫ x, phi (f x) ∂P) =
    Complex.exp (((∫ x, f x ∂P : ℝ) : ℂ) * Complex.I - (variance f P : ℂ) / 2)

omit [IsProbabilityMeasure P] in
theorem congr {f g : Ω → ℝ} (h : Identity P f) (he : f =ᵐ[P] g) : Identity P g := by
  unfold Identity
  rw [← variance_congr he,← integral_congr_ae he,← h]
  exact integral_congr_ae (he.symm.fun_comp phi)

omit [IsProbabilityMeasure P] in
theorem of_gaussian {f : Ω → ℝ} (h : HasGaussianLaw f P) : Identity P f := by
  have hh := h.charFunDual_map_eq (ContinuousLinearMap.id ℝ ℝ)
  rw [charFunDual_apply,integral_map h.aemeasurable (by fun_prop)] at hh
  exact hh

theorem mean_continuous : Continuous (fun f : H P => ∫ x, f x ∂P) := by
  let e := (memLp_const (μ := P) (p := 2) (1:ℝ)).toLp _
  have he : ⇑e =ᵐ[P] fun _ => 1 := MemLp.coeFn_toLp _
  have h (f : H P) : (∫ x, f x ∂P) = ⟪e,f⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he] with x hx
    simp [hx]
  simp_rw [h]
  exact continuous_const.inner continuous_id

theorem variance_continuous : Continuous (fun f : H P => variance f P) := by
  have h (f : H P) : variance f P = ⟪f,f⟫_ℝ - (∫ x, f x ∂P)^2 := by
    rw [variance_eq_sub (Lp.memLp f),L2.inner_def]
    simp [pow_two]
  simp_rw [h]
  exact (continuous_id.inner continuous_id).sub (mean_continuous.pow 2)

theorem limit {f : ℕ → H P} {g : H P} (h : Tendsto f atTop (𝓝 g))
    (hf : ∀ n, Identity P (f n)) : Identity P g := by
  obtain ⟨n,hn,ha⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have ht : Tendsto (fun i => ∫ x, phi (f (n i) x) ∂P) atTop (𝓝 (∫ x, phi (g x) ∂P)) := by
    have hp : Continuous phi := by unfold phi; fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun i => hp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (integrable_const _) (fun i => ae_of_all _ fun x =>
        (Complex.norm_exp_ofReal_mul_I (f (n i) x)).le) ?_
    filter_upwards [ha] with x hx using (hp.tendsto _).comp hx
  have hm := (mean_continuous.tendsto g).comp (h.comp hn.tendsto_atTop)
  have hv := (variance_continuous.tendsto g).comp (h.comp hn.tendsto_atTop)
  refine tendsto_nhds_unique (ht.congr (fun i => hf (n i))) ?_
  exact (((Complex.continuous_ofReal.tendsto _ |>.comp hm).mul_const Complex.I).sub
    ((Complex.continuous_ofReal.tendsto _ |>.comp hv).div_const (2:ℂ))).cexp

variable {Y : T → Ω → ℝ} {z : T → H P}

omit [IsProbabilityMeasure P] in
/-- Finite linear combinations are finite-dimensional Gaussian images. -/
theorem finite (h : IsGaussianProcess Y P) (hz : ∀ t, ⇑(z t) =ᵐ[P] Y t)
    {u : H P} (hu : u ∈ Submodule.span ℝ (range z)) : Identity P u := by
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  let I := c.support
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun w := ∑ i : I, c i • w i
      map_add' := by intro a b; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _ }
  have hg := (h.hasGaussianLaw I).map L
  apply congr (of_gaussian hg)
  symm
  change ⇑(∑ i ∈ I, c i • z i) =ᵐ[P] _
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have he (i : T) : ⇑(c i • z i) =ᵐ[P] c i • Y i :=
    (Lp.coeFn_smul _ _).trans ((hz i).const_smul _)
  refine (eventuallyEq_sum (s := I) fun i _ => he i).trans (ae_of_all _ fun ω => ?_)
  rw [Finset.sum_apply]
  exact (Finset.sum_attach I (fun i => c i • Y i ω)).symm

theorem closed (h : IsGaussianProcess Y P) (hz : ∀ t, ⇑(z t) =ᵐ[P] Y t)
    {u : H P} (hu : u ∈ (Submodule.span ℝ (range z)).topologicalClosure) : Identity P u := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp
    (show u ∈ closure ((Submodule.span ℝ (range z)) : Set (H P)) from hu)
  exact limit ht fun i => finite h hz (hf i)

/-- A family of real L² limits is jointly Gaussian with arbitrary index set. -/
theorem process (h : IsGaussianProcess Y P) (hz : ∀ t, ⇑(z t) =ᵐ[P] Y t)
    {X : I → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hu : ∀ i, ∃ u ∈ (Submodule.span ℝ (range z)).topologicalClosure, ⇑u =ᵐ[P] X i) :
    IsGaussianProcess X P := by
  classical
  choose u hm he using hu
  constructor
  intro J
  let F := fun x => J.restrict (X · x)
  have hf : Measurable F := Measurable.of_eval fun _ => hX _
  apply (hasGaussianLaw_iff_charFunDual_map_eq hf.aemeasurable).mpr
  intro L
  let c := fun i : J => L (Pi.single i 1)
  have hm' : (∑ i : J, c i • u i) ∈ (Submodule.span ℝ (range z)).topologicalClosure :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm _)
  have h₁ : ⇑(∑ i : J, c i • u i) =ᵐ[P] L ∘ F := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have eq (i : J) : ⇑(c i • u i) =ᵐ[P] c i • X i :=
      (Lp.coeFn_smul _ _).trans ((he i).const_smul _)
    refine (eventuallyEq_sum (s := Finset.univ) fun i _ => eq i).trans (ae_of_all _ fun x => ?_)
    have hx : F x = ∑ i : J, X i x • Pi.single i (1:ℝ) := by
      funext j
      simp [F,Pi.single_apply,Finset.sum_apply]
    rw [Finset.sum_apply,Function.comp_apply,hx,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  have ht := congr (closed h hz hm') h₁
  rw [charFunDual_apply,integral_map hf.aemeasurable (by fun_prop)]
  exact ht

end GaussianSpan

end Ordered.MeridianApprox.FreeIntervals
end
