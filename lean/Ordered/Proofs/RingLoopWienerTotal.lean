-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingLoopWienerGaussian

/-! Section 22. The normalized exponentials are total in the complex L²
space of the countable Gaussian product. The proof is uniqueness of the
characteristic function on the sequence space. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate PiCountable
namespace Ordered.RingLoop.Wiener
open ProbabilityTheory MeridianApprox.FreeIntervals
open OU (State μ)

/-- Pairing of a sequence with a finitely supported real sequence. -/
def pairing : State →ₗ[ℝ] (ℕ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.bilinearCombination ℝ ℝ

theorem pairing_apply (s : State) (t : ℕ →₀ ℝ) : pairing s t = t.sum fun i c => c * s i := rfl

theorem pairing_continuous (t : ℕ →₀ ℝ) : Continuous fun s : State => pairing s t := by
  simp only [pairing_apply,Finsupp.sum]
  fun_prop

/-- Finite measures on sequences are determined by their finite Fourier transforms. -/
theorem measure_ext {P Q : Measure State} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ t : ℕ →₀ ℝ, (∫ s, Complex.exp (pairing s t * Complex.I) ∂P) =
      ∫ s, Complex.exp (pairing s t * Complex.I) ∂Q) : P = Q := by
  let : TopologicalSpace (ℕ →₀ ℝ) := ⊥
  have : DiscreteTopology (ℕ →₀ ℝ) := ⟨rfl⟩
  refine ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one (L := pairing)
    ?_ ?_ h
  · intro s hs he
    apply hs
    funext i
    have hi := congrArg (fun L => L (Finsupp.single i 1)) he
    simpa [pairing_apply] using hi
  · exact continuous_prod_of_discrete_right.mpr pairing_continuous

theorem phase_norm (s : State) (t : ℕ →₀ ℝ) :
    ‖Complex.exp (pairing s t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_measurable (t : ℕ →₀ ℝ) :
    Measurable (fun s : State => Complex.exp (pairing s t * Complex.I)) := by
  have := (pairing_continuous t).measurable
  fun_prop

theorem phase_integrable (t : ℕ →₀ ℝ) {F : State → ℂ} (hF : Integrable F μ) :
    Integrable (fun s => Complex.exp (pairing s t * Complex.I) * F s) μ :=
  hF.bdd_mul (phase_measurable t).aestronglyMeasurable (ae_of_all _ fun s => (phase_norm s t).le)

/-- A real integrable function with vanishing Fourier transform is zero. -/
theorem real_zero {f : State → ℝ} (hm : Measurable f) (hi : Integrable f μ)
    (h : ∀ t : ℕ →₀ ℝ, (∫ s, Complex.exp (pairing s t * Complex.I) * (f s : ℂ) ∂μ) = 0) :
    f =ᵐ[μ] 0 := by
  have hn : Measurable (fun s => -f s) := hm.neg
  let P := μ.withDensity fun s => ENNReal.ofReal (f s)
  let Q := μ.withDensity fun s => ENNReal.ofReal (-f s)
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hi.2
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hPQ : P = Q := by
    apply measure_ext
    intro t
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hn.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← sub_eq_zero]
    have hp : Integrable (fun s => (ENNReal.ofReal (f s)).toReal •
        Complex.exp (pairing s t * Complex.I)) μ := by
      refine (phase_integrable t (F := fun s => ((max (f s) 0 : ℝ) : ℂ)) hi.pos_part.ofReal).congr
        (ae_of_all _ fun s => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal',Complex.real_smul,mul_comm]
    have hq : Integrable (fun s => (ENNReal.ofReal (-f s)).toReal •
        Complex.exp (pairing s t * Complex.I)) μ := by
      refine (phase_integrable t (F := fun s => ((max (-f s) 0 : ℝ) : ℂ)) hi.neg_part.ofReal).congr
        (ae_of_all _ fun s => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal',Complex.real_smul,mul_comm]
    rw [← integral_sub hp hq,← h t]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal',ENNReal.toReal_ofReal',← sub_smul,Complex.real_smul,mul_comm]
    congr 2
    rcases le_total (f s) 0 with hs|hs
    · rw [max_eq_right hs,max_eq_left (neg_nonneg.mpr hs)]
      ring
    · rw [max_eq_left hs,max_eq_right (neg_nonpos.mpr hs)]
      ring
  have he := (withDensity_eq_iff_of_sigmaFinite hm.ennreal_ofReal.aemeasurable
    hn.ennreal_ofReal.aemeasurable).mp hPQ
  filter_upwards [he] with s hs
  rcases lt_trichotomy (f s) 0 with hf|hf|hf
  · rw [ENNReal.ofReal_of_nonpos hf.le,eq_comm,ENNReal.ofReal_eq_zero] at hs
    exact absurd hf (not_lt.mpr (neg_nonpos.mp hs))
  · exact hf
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hf.le),ENNReal.ofReal_eq_zero] at hs
    exact absurd hf (not_lt.mpr hs)

def imaginary (t : ℕ →₀ ℝ) : Coef := t.mapRange (fun c : ℝ => (c : ℂ) * Complex.I) (by simp)

theorem form_imaginary (t : ℕ →₀ ℝ) (s : State) :
    form (imaginary t) s = pairing s t * Complex.I := by
  rw [form_on (imaginary t) (I := t.support) Finsupp.support_mapRange,pairing_apply,Finsupp.sum,Complex.ofReal_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [imaginary,Finsupp.mapRange_apply]
  push_cast
  ring

theorem coherent_total (x : SlabTransfer.H μ) (h : ∀ g, ⟪coherentLp g,x⟫_ℂ = 0) : x = 0 := by
  have hi : Integrable x μ := (Lp.memLp x).integrable (by norm_num)
  have hz (t : ℕ →₀ ℝ) : (∫ s, Complex.exp (pairing s t * Complex.I) * x s ∂μ) = 0 := by
    have hh := h (imaginary (-t))
    rw [L2.inner_def] at hh
    have he : (fun s => ⟪coherentLp (imaginary (-t)) s,x s⟫_ℂ) =ᵐ[μ] fun s =>
        Complex.exp (-(conj (square (imaginary (-t))) / 2)) *
          (Complex.exp (pairing s t * Complex.I) * x s) := by
      filter_upwards [coherent_ae (imaginary (-t))] with s hs
      rw [RCLike.inner_apply',hs,coherent_eq,map_mul,← Complex.exp_conj,← Complex.exp_conj,
        form_imaginary,map_neg,map_neg,map_mul,Complex.conj_ofReal,Complex.conj_I,map_div₀,
        show conj (2:ℂ) = 2 from Complex.conj_ofReal 2]
      push_cast
      rw [show -(pairing s t : ℂ) * -Complex.I = pairing s t * Complex.I by ring]
      ring
    rw [integral_congr_ae he,integral_const_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Complex.exp_ne_zero _)
  have hx := (Lp.stronglyMeasurable x).measurable
  have hc (t : ℕ →₀ ℝ) :
      (∫ s, Complex.exp (pairing s t * Complex.I) * conj (x s) ∂μ) = 0 := by
    have hh := congrArg conj (hz (-t))
    rw [← integral_conj,map_zero] at hh
    rw [← hh]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [map_mul,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,map_neg]
    push_cast
    rw [show -(pairing s t : ℂ) * -Complex.I = pairing s t * Complex.I by ring]
  have hic : Integrable (fun s => conj (x s)) μ := by
    refine hi.norm.mono' (Complex.continuous_conj.measurable.comp hx).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [Complex.norm_conj]
  have hr : (fun s => (x s).re) =ᵐ[μ] 0 := by
    refine real_zero (Complex.measurable_re.comp hx) hi.re fun t => ?_
    have ha := integral_add (phase_integrable t hi) (phase_integrable t hic)
    rw [hz,hc,add_zero] at ha
    have he (s : State) : Complex.exp (pairing s t * Complex.I) * x s +
        Complex.exp (pairing s t * Complex.I) * conj (x s) =
        2 * (Complex.exp (pairing s t * Complex.I) * ((x s).re : ℂ)) := by
      rw [← mul_add,Complex.add_conj]
      push_cast
      ring
    simp_rw [he] at ha
    rw [integral_const_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_left two_ne_zero
  have hj : (fun s => (x s).im) =ᵐ[μ] 0 := by
    refine real_zero (Complex.measurable_im.comp hx) hi.im fun t => ?_
    have ha := integral_sub (phase_integrable t hi) (phase_integrable t hic)
    rw [hz,hc,sub_zero] at ha
    have he (s : State) : Complex.exp (pairing s t * Complex.I) * x s -
        Complex.exp (pairing s t * Complex.I) * conj (x s) =
        (2 * Complex.I) * (Complex.exp (pairing s t * Complex.I) * ((x s).im : ℂ)) := by
      rw [← mul_sub,Complex.sub_conj]
      push_cast
      ring
    simp_rw [he] at ha
    rw [integral_const_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
  filter_upwards [hr,hj] with s h₁ h₂
  exact Complex.ext h₁ h₂

end Ordered.RingLoop.Wiener
end
