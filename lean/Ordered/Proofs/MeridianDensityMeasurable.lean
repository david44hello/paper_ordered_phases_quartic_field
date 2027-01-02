-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityPencil

/-! Section 22. Basis-independent measurability of the frequency spectral sums. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
namespace Rings.TimeSpectrum
variable {P : Rings E} (Q : TimeSpectrum P)

def spectral (x y : E) (g : ℝ → ℂ) (ξ : ℝ) :=
  ∑ i, entry (Q.e ξ) x y i * g (Q.l ξ i)

theorem moment (ξ : ℝ) (x y : E) (n : ℕ) :
    Q.spectral x y (fun t => (t:ℂ)^n) ξ = ⟪x,(P.timePencil ξ ^ n) y⟫_ℂ := by
  have he (m : ℕ) (i : Index E) :
      (Q.e ξ).repr ((P.timePencil ξ ^ m) y) i =
        (Q.l ξ i : ℂ)^m * (Q.e ξ).repr y i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ']
      change (Q.e ξ).repr (P.timePencil ξ ((P.timePencil ξ ^ m) y)) i = _
      rw [Q.diag,ih,mul_assoc]
  rw [← (Q.e ξ).sum_inner_mul_inner x ((P.timePencil ξ ^ n) y), spectral]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← OrthonormalBasis.repr_apply_apply,he,entry,OrthonormalBasis.repr_apply_apply _ x,
    inner_conj_symm]
  ring

theorem spectral_poly (x y : E) (p : _root_.Polynomial ℝ) :
    Continuous (fun ξ => Q.spectral x y (fun t => ((p.eval t : ℝ) : ℂ)) ξ) := by
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [spectral,_root_.Polynomial.eval_add,Complex.ofReal_add,mul_add,Finset.sum_add_distrib]
      using! hp.add hq
  | monomial n a =>
    have hc (m : ℕ) : Continuous (fun ξ => (P.timePencil ξ ^ m) y) := by
      induction m with
      | zero => simp [continuous_const]
      | succ m ih =>
        simp_rw [pow_succ']
        change Continuous (fun ξ => P.timePencil ξ ((P.timePencil ξ ^ m) y))
        simp_rw [P.time_apply]
        have hT := P.T.continuous.comp ih
        exact P.T.continuous.comp ((P.B.toContinuousLinearMap.continuous.comp hT).add
          ((show Continuous (fun ξ => (((freq ξ)^2:ℝ) : ℂ)) by unfold freq; fun_prop).smul hT))
    have ht : Continuous (fun ξ => Q.spectral x y (fun t => (t:ℂ)^n) ξ) := by
      simp_rw [Q.moment]
      exact continuous_const.inner (hc n)
    convert ht.mul (continuous_const (y := (a : ℂ))) using 1
    funext ξ
    simp only [Pi.mul_apply,spectral,_root_.Polynomial.eval_monomial,Complex.ofReal_mul,Complex.ofReal_pow,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem l_lower (Q : TimeSpectrum P) (ξ : ℝ) (i : Index E) : P.scale^2 ≤ Q.l ξ i :=
  (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
    (Q.lower ξ i)

/-- Weierstrass approximation on expanding compact intervals avoids imposing
a measurable choice of eigenbasis at repeated eigenvalues. -/
theorem spectral_real (x y : E) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici (P.scale^2))) :
    Measurable (fun ξ => Q.spectral x y (fun t => (g t:ℂ)) ξ) := by
  choose p hp using fun n : ℕ =>
    exists_polynomial_near_of_continuousOn (P.scale^2) n g
      (hg.mono Icc_subset_Ici_self) (1/((n:ℝ)+1)) (by positivity)
  refine measurable_of_tendsto_metrizable
    (fun n => (Q.spectral_poly x y (p n)).measurable) ?_
  rw [tendsto_pi_nhds]
  intro ξ
  apply tendsto_finsetSum
  intro i _
  have ht : Tendsto (fun n => (p n).eval (Q.l ξ i)) atTop (𝓝 (g (Q.l ξ i))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Q.l ξ i)),
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
      with n hn hn'
    rw [Real.dist_eq]
    exact (hp n _ ⟨Q.l_lower ξ i, hn⟩).trans hn'
  exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)

theorem spectral_meas (x y : E) {g : ℝ → ℂ} (hg : ContinuousOn g (Ici (P.scale^2))) :
    Measurable (Q.spectral x y g) := by
  have hre := Q.spectral_real x y (Complex.continuous_re.comp_continuousOn hg)
  have him := Q.spectral_real x y (Complex.continuous_im.comp_continuousOn hg)
  convert hre.add (him.mul_const Complex.I) using 1
  funext ξ
  simp only [Pi.add_apply, spectral, Function.comp_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,← mul_add,Complex.re_add_im]

end Rings.TimeSpectrum

end Ordered.MeridianDensity
end
