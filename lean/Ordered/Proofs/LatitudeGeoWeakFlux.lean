-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Aesop.Main
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.PiTensorProduct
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
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Sheaves.Init

/-! Smooth periodic solutions of the flux equation (fχ')' = q for a right side of mean zero, and approximation of square integrable functions on a period by trigonometric polynomials. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff ENNReal
namespace Ordered.Charts.PeriodicWeak

variable {T : ℝ}

section Flux
open intervalIntegral

theorem primitive{q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun t => ∫ s in (0:ℝ)..t, q s) ∧
      ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, q s) (q t) t := by
  have h (t : ℝ) : HasDerivAt (fun t => ∫ s in (0:ℝ)..t, q s) (q t) t :=
    (hq.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun t => (h t).differentiableAt, ?_⟩, h⟩
  rwa [funext fun t => (h t).deriv]

theorem primitive_periodic {q : ℝ → ℝ} (hq : Continuous q) (hp : Function.Periodic q T)
    (h0 : ∫ s in (0:ℝ)..T, q s = 0) :
    Function.Periodic (fun t => ∫ s in (0:ℝ)..t, q s) T := fun t => by
  have h1 := integral_add_adjacent_intervals (hq.intervalIntegrable (μ := volume) 0 t)
    (hq.intervalIntegrable t (t+T))
  have h2 := hp.intervalIntegral_add_eq t 0
  rw [zero_add, h0] at h2
  dsimp only
  rw [← h1, h2, add_zero]

/-- The flux equation (fχ')' = q for a smooth right side of mean zero. -/
theorem flux (hT : 0 < T) {f q : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f T)
    (f0 : ∀ t, 0 < f t) (hq : ContDiff ℝ ∞ q) (pq : Function.Periodic q T)
    (h0 : ∫ t in (0:ℝ)..T, q t = 0) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Function.Periodic χ T ∧
      (∀ t, deriv (fun u => f u * deriv χ u) t = q t) ∧
      (∀ t ∈ Icc 0 T, |χ t| ≤ 2*(∫ s in (0:ℝ)..T, (f s)⁻¹)*∫ s in (0:ℝ)..T, |q s|) ∧
      ∫ t in (0:ℝ)..T, q t * χ t ≤ 0 := by
  let F := ∫ s in (0:ℝ)..T, (f s)⁻¹
  let N := ∫ s in (0:ℝ)..T, |q s|
  let Q (t : ℝ) := ∫ s in (0:ℝ)..t, q s
  obtain ⟨sQ,dQ⟩ := primitive hq
  have pQ : Function.Periodic Q T := primitive_periodic hq.continuous pq h0
  have hi : ContDiff ℝ ∞ fun t => (f t)⁻¹ := hf.inv fun t => (f0 t).ne'
  have hF : 0 < F := intervalIntegral_pos_of_pos (hi.continuous.intervalIntegrable _ _)
    (fun t => inv_pos.mpr (f0 t)) hT
  have ci := hi.continuous
  have cQ : Continuous Q := sQ.continuous
  let c := -(∫ s in (0:ℝ)..T, Q s * (f s)⁻¹)/F
  have hN (t : ℝ) (ht : t ∈ Icc 0 T) : |Q t| ≤ N := by
    refine (abs_integral_le_integral_abs ht.1).trans ?_
    exact integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ => abs_nonneg _)
      (hq.continuous.abs.intervalIntegrable _ _)
  have hN0 : 0 ≤ N := integral_nonneg hT.le fun _ _ => abs_nonneg _
  have hc : |c| ≤ N := by
    rw [abs_div, abs_neg, abs_of_pos hF, div_le_iff₀ hF]
    refine (abs_integral_le_integral_abs hT.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on hT.le ((cQ.mul ci).abs.intervalIntegrable _ _)
      ((ci.const_mul N).intervalIntegrable _ _) fun t ht => ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr (f0 t))]
    exact mul_le_mul_of_nonneg_right (hN t ht) (inv_pos.mpr (f0 t)).le
  let W (t : ℝ) := Q t + c
  have sW : ContDiff ℝ ∞ W := sQ.add contDiff_const
  let p (t : ℝ) := W t * (f t)⁻¹
  have sp : ContDiff ℝ ∞ p := sW.mul hi
  have pp : Function.Periodic p T := fun t => by
    change (Q (t+T) + c) * (f (t+T))⁻¹ = (Q t + c) * (f t)⁻¹
    rw [pQ, pf]
  have p0 : ∫ t in (0:ℝ)..T, p t = 0 := by
    change ∫ t in (0:ℝ)..T, (Q t + c) * (f t)⁻¹ = 0
    simp only [add_mul]
    rw [intervalIntegral.integral_add (f := fun t => Q t * (f t)⁻¹) (g := fun t => c * (f t)⁻¹)
      ((cQ.mul ci).intervalIntegrable _ _) ((ci.const_mul c).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    change _ + -(∫ s in (0:ℝ)..T, Q s * (f s)⁻¹)/F * F = 0
    rw [div_mul_cancel₀ _ hF.ne', add_neg_cancel]
  let χ (t : ℝ) := ∫ s in (0:ℝ)..t, p s
  obtain ⟨sχ,dχ⟩ := primitive sp
  have pχ : Function.Periodic χ T := primitive_periodic sp.continuous pp p0
  have e1 (t : ℝ) : f t * deriv χ t = W t := by
    rw [(dχ t).deriv]
    change f t * (W t * (f t)⁻¹) = W t
    rw [mul_left_comm, mul_inv_cancel₀ (f0 t).ne', mul_one]
  have dW (t : ℝ) : HasDerivAt W (q t) t := (dQ t).add_const c
  refine ⟨χ, sχ, pχ, fun t => ?_, fun t ht => ?_, ?_⟩
  · rw [funext e1, (dW t).deriv]
  · refine (abs_integral_le_integral_abs ht.1).trans ?_
    refine (integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ => abs_nonneg _)
      (sp.continuous.abs.intervalIntegrable _ _)).trans ?_
    rw [show 2*F*N = ∫ s in (0:ℝ)..T, 2*N*(f s)⁻¹ by
      rw [intervalIntegral.integral_const_mul]; ring]
    refine integral_mono_on hT.le (sp.continuous.abs.intervalIntegrable _ _)
      ((ci.const_mul (2*N)).intervalIntegrable _ _) fun s hs => ?_
    change |(Q s + c) * (f s)⁻¹| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr (f0 s))]
    refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr (f0 s)).le
    linarith [abs_add_le (Q s) c, hN s hs]
  · have h1 : ∫ t in (0:ℝ)..T, (q t * χ t + W t * p t) = 0 := by
      rw [integral_eq_sub_of_hasDerivAt (f := fun t => W t * χ t)
        (f' := fun t => q t * χ t + W t * p t) (fun t _ => (dW t).mul (dχ t))
        (((hq.continuous.mul sχ.continuous).add
          (sW.continuous.mul sp.continuous)).intervalIntegrable _ _)]
      have hz : χ 0 = 0 := integral_same
      have hz' : χ T = 0 := by have := pχ 0; rwa [zero_add, hz] at this
      change W T * χ T - W 0 * χ 0 = 0
      rw [hz, hz', mul_zero, mul_zero, sub_zero]
    have h2 : 0 ≤ ∫ t in (0:ℝ)..T, W t * p t := integral_nonneg hT.le fun t _ => by
      change 0 ≤ W t * (W t * (f t)⁻¹)
      rw [← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) (inv_pos.mpr (f0 t)).le
    rw [intervalIntegral.integral_add (f := fun t => q t * χ t) (g := fun t => W t * p t)
      ((hq.continuous.mul sχ.continuous).intervalIntegrable _ _)
      ((sW.continuous.mul sp.continuous).intervalIntegrable _ _)] at h1
    linarith

end Flux

/-- Trigonometric polynomials approximate square integrable functions on a period. -/
theorem approximate (hT : 0 < T) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioc 0 T)))
    {ε : ℝ} (hε : 0 < ε) : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ Function.Periodic q T ∧
      ∫ t in Ioc 0 T, (g t - q t)^2 ≤ ε := by
  have : Fact (0 < T) := ⟨hT⟩
  let G : AddCircle T → ℂ := AddCircle.liftIoc T 0 fun t => (g t : ℂ)
  have hG : MemLp G (ENNReal.ofReal 2) := by
    rw [ENNReal.ofReal_ofNat]
    apply MemLp.memLp_liftIoc
    rw [zero_add]
    exact hg.ofReal
  obtain ⟨h,hh,hm⟩ := hG.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (show 0 < ε/4 by positivity)
  let δ := √(ε/(4*T))
  have hδ : 0 < δ := sqrt_pos.mpr (by positivity)
  have hδ2 : δ^2 = ε/(4*T) := sq_sqrt (by positivity)
  have hc : (h.toContinuousMap : C(AddCircle T, ℂ)) ∈
      closure (Submodule.span ℂ (range (@AddCircle.fourier T)) : Set C(AddCircle T, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨F,hF,hd⟩ := Metric.mem_closure_iff.mp hc δ hδ
  have hs : ContDiff ℝ ∞ (fun t : ℝ => F (t : AddCircle T)) := by
    clear hd
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,rfl⟩ := hx
      simp only [AddCircle.fourier_coe_apply]
      have h1 : ContDiff ℝ ∞ (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
      exact ((contDiff_const.mul h1).div_const _).cexp
    | zero => exact contDiff_const
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx => exact contDiff_const.mul hx
  refine ⟨fun t => (F (t : AddCircle T)).re, Complex.reCLM.contDiff.comp hs, fun t => by
    dsimp only; rw [AddCircle.coe_add_period], ?_⟩
  have hb (x : AddCircle T) : ‖h x - F x‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist (f := h.toContinuousMap) (g := F) x).trans hd.le
  have hi : Integrable (fun x => ‖G x - h x‖^2) := by
    have := (hG.sub hm).integrable_norm_rpow (by norm_num) (by finiteness)
    simpa [ENNReal.toReal_ofReal] using this
  have h2 : ∫ x, ‖G x - F x‖^2 ≤ ε := by
    have hv : volume.real (univ : Set (AddCircle T)) = T := by
      rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal hT.le]
    calc _ ≤ ∫ x : AddCircle T, (2*‖G x - h x‖^2 + 2*δ^2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
            ((hi.const_mul 2).add (integrable_const _)) (ae_of_all _ fun x => ?_)
          have t1 := norm_add_le (G x - h x) (h x - F x)
          rw [sub_add_sub_cancel] at t1
          have t2 := hb x
          have t3 := norm_nonneg (G x - F x)
          have t4 := norm_nonneg (h x - F x)
          have t5 := norm_nonneg (G x - h x)
          dsimp only
          nlinarith [sq_nonneg (‖G x - h x‖ - ‖h x - F x‖), pow_le_pow_left₀ t3 t1 2,
            pow_le_pow_left₀ t4 t2 2]
      _ = 2*(∫ x, ‖G x - h x‖^2) + 2*δ^2*T := by
          rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, hv, smul_eq_mul]
          ring
      _ ≤ 2*(ε/4) + 2*δ^2*T := by
          have : ∫ x, ‖G x - h x‖^2 ≤ ε/4 := by simpa using hh
          linarith
      _ = ε := by rw [hδ2]; field_simp; ring
  have h3 := AddCircle.integral_preimage T 0 (fun x => ‖G x - F x‖^2)
  rw [zero_add] at h3
  rw [← h3] at h2
  refine le_trans ?_ h2
  have hi2 : IntegrableOn (fun t : ℝ => ‖G t - F t‖^2) (Ioc 0 T) := by
    have h4 : Integrable (fun x => ‖G x - F x‖^2) := by
      have h5 : MemLp (F : AddCircle T → ℂ) (ENNReal.ofReal 2) :=
        MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)
      have := (hG.sub h5).integrable_norm_rpow (by norm_num) (by finiteness)
      simpa [ENNReal.toReal_ofReal] using this
    have h6 := (AddCircle.measurePreserving_mk T 0).integrable_comp_of_integrable h4
    rwa [zero_add] at h6
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have e1 : G t = g t := AddCircle.liftIoc_coe_apply (by rwa [zero_add])
  have e2 := Complex.abs_re_le_norm (G t - F t)
  rw [Complex.sub_re, e1, Complex.ofReal_re] at e2
  rw [e1, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) e2 2

end Ordered.Charts.PeriodicWeak
end
