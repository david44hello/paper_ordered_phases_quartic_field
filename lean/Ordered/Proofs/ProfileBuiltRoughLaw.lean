-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRoughTame
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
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
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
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

/-! A random vector with the exponential moments of a centered Gaussian is
Gaussian, with the given covariance. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Ordered.Profile.Built.RoughPath

variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Fin k → ℝ} {K : Fin k → Fin k → ℝ}

/-- Exponential moments of the centered Gaussian of covariance K. -/
def Exponential (P : Measure Ω) (N : Ω → Fin k → ℝ) (K : Fin k → Fin k → ℝ) : Prop :=
  ∀ b : Fin k → ℝ, Integrable (fun x => Real.exp (∑ i, b i * N x i)) P ∧
    (∫ x, Real.exp (∑ i, b i * N x i) ∂P) = Real.exp ((∑ i, ∑ j, b i * b j * K i j)/2)

theorem Exponential.nonneg (h : Exponential P N K) (b : Fin k → ℝ) :
    0 ≤ ∑ i, ∑ j, b i * b j * K i j := by
  have h₁ := h b
  have h₂ := h (fun i => -b i)
  have e₁ (x) : (∑ i, -b i * N x i) = -∑ i, b i * N x i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : (∑ i, ∑ j, -b i * -b j * K i j) = ∑ i, ∑ j, b i * b j * K i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e₁,e₂] at h₂
  have h₃ : (∫ _, (2:ℝ) ∂P) ≤ ∫ x, (Real.exp (∑ i, b i * N x i) + Real.exp (-∑ i, b i * N x i)) ∂P :=
    integral_mono (integrable_const _) (h₁.1.add h₂.1) fun x => by
      have := Real.add_one_le_exp (∑ i, b i * N x i)
      have := Real.add_one_le_exp (-∑ i, b i * N x i)
      beta_reduce
      linarith
  rw [integral_add h₁.1 h₂.1,h₁.2,h₂.2,integral_const,probReal_univ,one_smul] at h₃
  have h₄ := Real.one_le_exp_iff.mp (by linarith : 1 ≤ Real.exp ((∑ i, ∑ j, b i * b j * K i j)/2))
  linarith

/-- The law of each linear form. -/
theorem Exponential.line (h : Exponential P N K) (hm : ∀ i, AEMeasurable (fun x => N x i) P)
    (b : Fin k → ℝ) : P.map (fun x => ∑ i, b i * N x i) =
      gaussianReal 0 (∑ i, ∑ j, b i * b j * K i j).toNNReal := by
  let q := ∑ i, ∑ j, b i * b j * K i j
  let f := fun x => ∑ i, b i * N x i
  have hf : AEMeasurable f P := Finset.aemeasurable_fun_sum _ fun i _ => (hm i).const_mul (b i)
  have hb (t : ℝ) : Integrable (fun x => Real.exp (t * f x)) P ∧
      (∫ x, Real.exp (t * f x) ∂P) = Real.exp (q*t^2/2) := by
    have h₁ := h (fun i => t * b i)
    have e₁ (x) : (∑ i, t * b i * N x i) = t * f x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e₂ : (∑ i, ∑ j, t * b i * (t * b j) * K i j) = q*t^2 := by
      simp only [q,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simpa only [e₁,e₂] using h₁
  have hs : integrableExpSet f P = univ := eq_univ_of_forall fun t => (hb t).1
  have hM : mgf f P = mgf id (gaussianReal 0 q.toNNReal) := by
    funext t
    rw [mgf_id_gaussianReal,mgf,(hb t).2,Real.coe_toNNReal _ (h.nonneg b)]
    congr 1
    change q*t^2/2 = 0*t + q*t^2/2
    ring
  have hc : complexMGF f P = complexMGF id (gaussianReal 0 q.toNNReal) := by
    funext z
    exact eqOn_complexMGF_of_mgf hM (by rw [hs,interior_univ]; exact mem_univ _)
  have := Measure.ext_of_complexMGF_eq hf aemeasurable_id hc
  rwa [Measure.map_id] at this

theorem Exponential.gaussian (h : Exponential P N K) (hN : AEMeasurable N P) :
    HasGaussianLaw N P := by
  have hm (i) : AEMeasurable (fun x => N x i) P := (measurable_pi_apply i).comp_aemeasurable hN
  refine ⟨hN,isGaussian_of_map_eq_gaussianReal fun l => ?_⟩
  refine ⟨0,(∑ i, ∑ j, l (Pi.single i 1) * l (Pi.single j 1) * K i j).toNNReal,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable l.continuous.measurable.aemeasurable hN,
    ← h.line hm fun i => l (Pi.single i 1)]
  congr 1
  funext x
  change l (N x) = _
  conv_lhs => rw [pi_eq_sum_univ' (N x)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]

theorem Exponential.mean (h : Exponential P N K) (hN : AEMeasurable N P) (b : Fin k → ℝ) :
    (∫ x, ∑ i, b i * N x i ∂P) = 0 ∧
      (∫ x, (∑ i, b i * N x i)^2 ∂P) = ∑ i, ∑ j, b i * b j * K i j := by
  have hm (i) : AEMeasurable (fun x => N x i) P := (measurable_pi_apply i).comp_aemeasurable hN
  have hf : AEMeasurable (fun x => ∑ i, b i * N x i) P :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hm i).const_mul (b i)
  have hl := h.line hm b
  have h0 : (∫ x, ∑ i, b i * N x i ∂P) = 0 := by
    have := integral_map hf (f := fun y : ℝ => y) aestronglyMeasurable_id
    rw [← this,hl,integral_id_gaussianReal]
  refine ⟨h0,?_⟩
  rw [← variance_of_integral_eq_zero hf h0]
  have hv := variance_map (X := id) (μ := P) (Y := fun x => ∑ i, b i * N x i) aemeasurable_id hf
  rw [hl,variance_id_gaussianReal,Real.coe_toNNReal _ (h.nonneg b)] at hv
  exact hv.symm

theorem Exponential.second (h : Exponential P N K) (hN : AEMeasurable N P)
    (hK : ∀ i j, K i j = K j i) (i j : Fin k) : (∫ x, N x i * N x j ∂P) = K i j := by
  have hg := h.gaussian hN
  have hl (i) : MemLp (fun x => N x i) 2 P :=
    (hg.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i)).memLp_two
  have hq (c : ℝ) : (∫ x, (N x i + c * N x j)^2 ∂P) = K i i + 2*c*K i j + c^2*K j j := by
    have h₁ := (h.mean hN (Pi.single i 1 + c • Pi.single j 1)).2
    have e₁ (x) : (∑ l, (Pi.single i 1 + c • Pi.single j 1 : Fin k → ℝ) l * N x l) =
        N x i + c * N x j := by
      simp [add_mul,Finset.sum_add_distrib,Pi.single_apply]
    have e₂ : (∑ l, ∑ m, (Pi.single i 1 + c • Pi.single j 1 : Fin k → ℝ) l *
        (Pi.single i 1 + c • Pi.single j 1 : Fin k → ℝ) m * K l m) =
        K i i + 2*c*K i j + c^2*K j j := by
      have e₃ (l) : (∑ m, (Pi.single i 1 + c • Pi.single j 1 : Fin k → ℝ) l *
          (Pi.single i 1 + c • Pi.single j 1 : Fin k → ℝ) m * K l m) =
          (Pi.single i 1 + c • Pi.single j 1 : Fin k → ℝ) l * (K l i + c * K l j) := by
        simp_rw [mul_assoc,← Finset.mul_sum]
        congr 1
        simp [add_mul,Finset.sum_add_distrib,Pi.single_apply]
      simp_rw [e₃]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
        Pi.single_apply,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
      rw [hK j i]
      ring
    simp only [e₁] at h₁
    exact h₁.trans e₂
  have h₁ := hq 1
  have h₂ := hq (-1)
  have i₁ := ((hl i).add ((hl j).const_mul 1)).integrable_sq
  have i₂ := ((hl i).add ((hl j).const_mul (-1))).integrable_sq
  have h₃ : (∫ x, 4*(N x i * N x j) ∂P) =
      (∫ x, (N x i + 1*N x j)^2 ∂P) - ∫ x, (N x i + -1*N x j)^2 ∂P := by
    refine Eq.trans ?_ (integral_sub i₁ i₂)
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [integral_const_mul,h₁,h₂] at h₃
  linarith

end Ordered.Profile.Built.RoughPath
end
