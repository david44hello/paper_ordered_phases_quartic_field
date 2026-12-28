-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorKernel
public import Ordered.Proofs.LineOperatorDensity

/-! Section 22. An endpoint moment strictly above two suffices.
The conjugate exponent belongs to the free density under the line law,
so the exponent on the line is one smaller than on the product. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {μ : Measure X} {p q : ℝ}

theorem lp_iff {f : Ω → ℝ} (hf : Measurable f) (hp : 0 < p) :
    MemLp f (ENNReal.ofReal p) P ↔ Integrable (fun ω => ‖f ω‖ ^ p) P := by
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]

theorem pow_sq (x : ℝ) (q : ℝ) : (x^2) ^ q = ‖x‖ ^ (2*q) := by
  rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem square_mem {f : Ω → ℝ} (hf : Measurable f) (hq : 0 < q)
    (h : MemLp f (ENNReal.ofReal (2*q)) P) :
    MemLp (fun ω => f ω ^ 2) (ENNReal.ofReal q) P := by
  rw [lp_iff (hf.pow_const _) hq]
  simp only [Real.norm_of_nonneg (sq_nonneg _), pow_sq]
  exact (lp_iff hf (by positivity : 0 < 2*q)).mp h

theorem lp_value {f : Ω → ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    (eLpNorm f (ENNReal.ofReal p) P).toReal = (∫ ω, ‖f ω‖ ^ p ∂P) ^ (1/p) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by positivity), one_div]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

namespace Law
variable (l : Law P μ) (w v : Weight P)

theorem line_moment (hp : 0 < p) (hh : MemLp l.free (ENNReal.ofReal (p+1)) (μ.prod μ)) :
    MemLp (l.free ∘ l.x) (ENNReal.ofReal p) P := by
  have h := (lp_iff l.free_meas (by positivity : 0 < p+1)).mp hh
  have h₀ := (l.free_meas.comp l.meas).norm.pow_const p
  rw [lp_iff (l.free_meas.comp l.meas) hp]
  refine (lintegral_ofReal_ne_top_iff_integrable h₀.aestronglyMeasurable
    (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)).mp ?_
  have he := l.lint_change (f := fun u => ‖l.free u‖ ^ p) (l.free_meas.norm.pow_const p)
  refine ne_of_lt (he.symm.trans_lt ?_)
  have he' : (fun u => l.free u * ‖l.free u‖ ^ p) = fun u => ‖l.free u‖ ^ (p+1) := by
    funext u
    rw [Real.rpow_add_of_nonneg (norm_nonneg _) hp.le zero_le_one, Real.rpow_one,
      Real.norm_of_nonneg (l.free_nn u), mul_comm]
  have hi : Integrable (fun u => l.free u * ‖l.free u‖ ^ p) (μ.prod μ) := he'.symm ▸ h
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun u => mul_nonneg (l.free_nn u) (Real.rpow_nonneg (norm_nonneg _) _))]
  exact ENNReal.ofReal_lt_top

theorem two_inputs (hpq : p.HolderConjugate q)
    (hh : MemLp l.free (ENNReal.ofReal (p+1)) (μ.prod μ))
    {f : Ω → ℝ} (hf : Measurable f) (h : MemLp f (ENNReal.ofReal (2*q)) P) :
    Integrable (fun ω => f ω ^ 2) P ∧
    Integrable (fun ω => l.free (l.x ω) * f ω ^ 2) P := by
  have hs := square_mem hf hpq.symm.pos h
  have := hpq.ennrealOfReal
  exact ⟨hs.integrable (by simpa using ENNReal.ofReal_le_ofReal hpq.symm.lt.le),
    (l.line_moment hpq.pos hh).integrable_mul hs⟩

theorem kernel_mem (hpq : p.HolderConjugate q)
    (hh : MemLp l.free (ENNReal.ofReal (p+1)) (μ.prod μ))
    (hw : MemLp w.W (ENNReal.ofReal (2*q)) P) : MemLp (l.kernel w) 2 (μ.prod μ) :=
  let h := l.two_inputs hpq hh w.meas hw
  l.mem_two w h.1 h.2

/-- Explicit L² kernel estimate. The exponent on the weights is twice
the conjugate of the free density exponent under the line law. -/
theorem hs_bound (hpq : p.HolderConjugate q)
    (hh : MemLp l.free (ENNReal.ofReal (p+1)) (μ.prod μ))
    (hw : MemLp w.W (ENNReal.ofReal (2*q)) P) (hv : MemLp v.W (ENNReal.ofReal (2*q)) P) :
    HS.size μ (l.kernel w - l.kernel v) ≤
      Real.sqrt (eLpNorm (l.free ∘ l.x) (ENNReal.ofReal p) P).toReal *
        (eLpNorm (w.W - v.W) (ENNReal.ofReal (2*q)) P).toReal := by
  let f := w.W - v.W
  have hf : Measurable f := w.meas.sub v.meas
  have hm : MemLp f (ENNReal.ofReal (2*q)) P := hw.sub hv
  obtain ⟨h₁,h₂⟩ := l.two_inputs hpq hh hf hm
  have h₃ := l.square_le w v h₁ h₂
  have hd := (l.kernel_mem w hpq hh hw).sub (l.kernel_mem v hpq hh hv)
  have h₄ : (∫ u, (l.kernel w u - l.kernel v u)^2 ∂μ.prod μ) ≤
      ∫ ω, l.free (l.x ω) * f ω ^ 2 ∂P := by
    have hi : Integrable (fun u => (l.kernel w u - l.kernel v u)^2) (μ.prod μ) :=
      hd.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)] at h₃
    exact (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun ω => mul_nonneg (l.free_nn _) (sq_nonneg _))).mp h₃
  have hline := l.line_moment hpq.pos hh
  have h₅ := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (show 0 ≤ᵐ[P] (l.free ∘ l.x) from ae_of_all _ fun ω => l.free_nn _)
    (show 0 ≤ᵐ[P] (fun ω => f ω ^ 2) from ae_of_all _ fun _ => sq_nonneg _)
    hline (square_mem hf hpq.symm.pos hm)
  refine (Real.sqrt_le_sqrt (h₄.trans h₅)).trans_eq ?_
  have hp₀ := hpq.pos
  have hq₀ := hpq.symm.pos
  rw [lp_value hp₀ hline,lp_value (by positivity : 0 < 2*q) hm]
  have hnn : ∀ ω, 0 ≤ (l.free ∘ l.x) ω := fun _ => l.free_nn _
  simp only [Real.norm_of_nonneg (hnn _), pow_sq]
  rw [Real.sqrt_mul (Real.rpow_nonneg
    (integral_nonneg fun ω => Real.rpow_nonneg (hnn ω) _) _), Real.sqrt_eq_rpow
      ((∫ ω, ‖f ω‖ ^ (2*q) ∂P) ^ (1/q))]
  rw [← Real.rpow_mul (by positivity : 0 ≤ ∫ ω, ‖f ω‖ ^ (2*q) ∂P)]
  congr 2
  ring

end Law
end Ordered.LineOperator
end
