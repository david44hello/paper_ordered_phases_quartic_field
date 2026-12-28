-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchUnique

/-! The quadratic adjustment of a change of metric is the potential of the square root of the factor. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Charts Curvature

variable {R lam : ℝ} {Q : Ring R lam}

/-- The exponent in the change of variables, without the constant. -/
def matchShift (Q : Ring R lam) (f V : Fin Q.n → ℝ) (x : Fin Q.n → ℝ) : ℝ :=
  ∑ i, Q.G.w i * (((V i-1)/2) * f i^2 * wick2 (Q.F i).γ (Real.sqrt (f i) * x i))

theorem matchShift_cont (f V : Fin Q.n → ℝ) : Continuous (matchShift Q f V) := by
  unfold matchShift wick2; fun_prop

/-- The Gaussian identity with the potential of the change. -/
theorem match_change {J : Fin Q.n → Fin Q.n → ℝ} (h : Free Q.G J) {f : Fin Q.n → ℝ}
    (hf : ∀ i, 0 < f i) {μ : Measure (Fin Q.n → ℝ)} [IsProbabilityMeasure μ] {z' : ℝ≥0∞}
    (hμ : μ = z' • volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-quadratic
      (fun i => Q.G.w i * f i^3) (fun i j => Real.sqrt (f i * f j) * J i j) x)))) :
    ∃ c₀ : ℝ, ∀ g : (Fin Q.n → ℝ) → ℝ, Measurable g → (∫ y, g y ∂Q.G.μ) =
      ∫ x, Real.exp (c₀ - matchShift Q f (ringPotential Q.G.w f J) x) *
        g (fun i => Real.sqrt (f i) * x i) ∂μ := by
  let w' := fun i => Q.G.w i * f i^3
  let J' := fun i j => Real.sqrt (f i * f j) * J i j
  have hw' (i : Fin Q.n) : 0 < w' i := mul_pos (h.positive i) (pow_pos (hf i) 3)
  have hJ' (i j : Fin Q.n) : 0 ≤ J' i j := mul_nonneg (Real.sqrt_nonneg _) (h.nonneg i j)
  let V := ringPotential Q.G.w f J
  let κ := ∑ i, Q.G.w i * ((V i - 1)/2 * f i^2 * (Q.F i).γ)
  let a₀ := ∫ x : Fin Q.n → ℝ, Real.exp (-quadratic Q.G.w J x)
  let a₁ := ∫ x : Fin Q.n → ℝ, Real.exp (-quadratic w' J' x)
  have h₀ : 0 < a₀ := ring_weight_pos h.positive h.nonneg
  have h₁ : 0 < a₁ := ring_weight_pos hw' hJ'
  obtain ⟨c,hc,hv⟩ := ScaleEvolution.Conformal.scaled_volume hf
  obtain ⟨z,hz⟩ := h.density
  have _ := h.prob
  refine ⟨Real.log (a₁ / (a₀*c)) - κ,fun g hg => ?_⟩
  rw [ring_free_integral hz,ring_free_integral hμ]
  have hm : Measurable (fun y => Real.exp (-quadratic Q.G.w J y) * g y) :=
    (Real.continuous_exp.comp (ring_quadratic_continuous _ _).neg).measurable.mul hg
  have he := hv _ hm
  have hp (x : Fin Q.n → ℝ) : Real.exp (-quadratic w' J' x) *
      (Real.exp ((Real.log (a₁ / (a₀*c)) - κ) - matchShift Q f V x) *
        g (fun i => Real.sqrt (f i) * x i)) =
      a₁ / (a₀*c) * (Real.exp (-quadratic Q.G.w J (Charts.Mesh.liftField f x)) *
        g (Charts.Mesh.liftField f x)) := by
    have hsum : matchShift Q f V x =
        ∑ i, Q.G.w i * ((V i - 1)/2 * f i^2 * (Real.sqrt (f i) * x i)^2) - κ := by
      unfold matchShift
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold wick2; ring
    have hq := ring_quadratic_change h.positive h.symm hf x
    change quadratic Q.G.w J (Charts.Mesh.liftField f x) = quadratic w' J' x + _ at hq
    rw [hsum,hq,← mul_assoc,← mul_assoc,← Real.exp_add]
    refine congrArg (· * g (Charts.Mesh.liftField f x)) ?_
    conv_rhs => rw [← Real.exp_log (div_pos h₁ (mul_pos h₀ hc))]
    rw [← Real.exp_add]
    congr 1
    ring
  change _ = (∫ x, Real.exp (-quadratic w' J' x))⁻¹ * ∫ x, Real.exp (-quadratic w' J' x) *
    (Real.exp ((Real.log (a₁ / (a₀*c)) - κ) - matchShift Q f V x) *
        g (fun i => Real.sqrt (f i) * x i))
  simp only [hp]
  rw [integral_const_mul]
  change a₀⁻¹ * _ = a₁⁻¹ * (a₁/(a₀*c) * ∫ x, Real.exp (-quadratic Q.G.w J (Charts.Mesh.liftField f x)) *
    g (Charts.Mesh.liftField f x))
  rw [he]
  field_simp

theorem match_potential (Z : Q.Conformal) {J : Fin Q.n → Fin Q.n → ℝ} (h : Free Q.G J)
    (h' : Free Z.G (fun i j => Real.sqrt (Z.f i * Z.f j) * J i j)) :
    Z.V = ringPotential Q.G.w Z.f J := by
  obtain ⟨z',hz'⟩ := h'.density
  have hp := h.prob
  have hp' := h'.prob
  have hw : Z.G.w = fun i => Q.G.w i * Z.f i^3 := funext Z.volume
  have hμ := hz'
  rw [hw] at hμ
  obtain ⟨c₀,hc⟩ := match_change h Z.positive hμ
  let V₀ := ringPotential Q.G.w Z.f J
  let A := fun x => Real.exp (Z.norm - matchShift Q Z.f Z.V x)
  let A₀ := fun x => Real.exp (c₀ - matchShift Q Z.f V₀ x)
  have cA : Continuous A := Real.continuous_exp.comp (continuous_const.sub (matchShift_cont _ _))
  have cA₀ : Continuous A₀ := Real.continuous_exp.comp (continuous_const.sub (matchShift_cont _ _))
  have hA (g : (Fin Q.n → ℝ) → ℝ) (hg : Measurable g) : (∫ y, g y ∂Q.G.μ) =
      ∫ x, A x * g (fun i => Real.sqrt (Z.f i) * x i) ∂Z.G.μ := Z.free g hg
  have one (B : (Fin Q.n → ℝ) → ℝ) (hB : ∀ g : (Fin Q.n → ℝ) → ℝ, Measurable g → (∫ y, g y ∂Q.G.μ) =
      ∫ x, B x * g (fun i => Real.sqrt (Z.f i) * x i) ∂Z.G.μ) : Integrable B Z.G.μ := by
    have h := hB (fun _ => 1) measurable_const
    simp only [integral_const,probReal_univ,one_smul,mul_one] at h
    by_contra hn
    rw [integral_undef hn] at h
    exact one_ne_zero h
  have hae : A =ᵐ[Z.G.μ] A₀ := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (one A hA) (one A₀ hc) fun s hs _ => ?_
    let T := fun y : Fin Q.n → ℝ => fun i => y i / Real.sqrt (Z.f i)
    have hT : Measurable T := by unfold T; fun_prop
    have hinv (x : Fin Q.n → ℝ) : T (fun i => Real.sqrt (Z.f i) * x i) = x := by
      funext i
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (Z.positive i)).ne'
    let g := (T ⁻¹' s).indicator fun _ => (1:ℝ)
    have hg : Measurable g := measurable_const.indicator (hT hs)
    have hi (B : (Fin Q.n → ℝ) → ℝ) : (∫ x, B x * g (fun i => Real.sqrt (Z.f i) * x i) ∂Z.G.μ) =
        ∫ x in s, B x ∂Z.G.μ := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hm : (fun i => Real.sqrt (Z.f i) * x i) ∈ T ⁻¹' s ↔ x ∈ s := by
        rw [mem_preimage,hinv]
      by_cases hx : x ∈ s
      · simp only [g,indicator_of_mem (hm.mpr hx),indicator_of_mem hx,mul_one]
      · simp only [g,indicator_of_notMem (fun h => hx (hm.mp h)),indicator_of_notMem hx,mul_zero]
    rw [← hi A,← hi A₀,← hA g hg]
    exact hc g hg
  have hvol : A =ᵐ[volume] A₀ := by
    have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-quadratic Z.G.w
        (fun i j => Real.sqrt (Z.f i * Z.f j) * J i j) x))) :=
      (Real.continuous_exp.comp (ring_quadratic_continuous _ _).neg).measurable.ennreal_ofReal
    have h₁ : (volume : Measure (Fin Q.n → ℝ)) ≪ volume.withDensity (fun x => ENNReal.ofReal
        (Real.exp (-quadratic Z.G.w (fun i j => Real.sqrt (Z.f i * Z.f j) * J i j) x))) :=
      withDensity_absolutelyContinuous' hm.aemeasurable (ae_of_all _ fun x =>
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    have hz : z' ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hz'
      have h := measure_univ (μ := Z.G.μ)
      rw [hz'] at h
      simp at h
    have h₂ : (volume : Measure (Fin Q.n → ℝ)) ≪ Z.G.μ := by
      rw [hz']
      exact h₁.trans (Measure.absolutelyContinuous_smul hz)
    exact h₂.ae_le hae
  have he := (Continuous.ae_eq_iff_eq volume cA cA₀).mp hvol
  have hx (x : Fin Q.n → ℝ) : Z.norm - matchShift Q Z.f Z.V x = c₀ - matchShift Q Z.f V₀ x :=
    Real.exp_injective (congrFun he x)
  funext i
  have hs (V : Fin Q.n → ℝ) : matchShift Q Z.f V (Pi.single i 1) - matchShift Q Z.f V 0 =
      Q.G.w i * (((V i - 1)/2) * Z.f i^2 * Z.f i) := by
    unfold matchShift
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same,Pi.zero_apply,mul_one,mul_zero,wick2]
      rw [Real.sq_sqrt (Z.positive i).le]
      ring
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,Pi.zero_apply,sub_self]
    · exact fun hn => absurd (Finset.mem_univ i) hn
  have h₁ := hs Z.V
  have h₂ := hs V₀
  have h₃ := hx (Pi.single i 1)
  have h₄ := hx 0
  have h₅ : Q.G.w i * (((Z.V i - 1)/2) * Z.f i^2 * Z.f i) =
      Q.G.w i * (((V₀ i - 1)/2) * Z.f i^2 * Z.f i) := by linarith
  have h₆ := mul_left_cancel₀ (h.positive i).ne' h₅
  have h₇ := mul_right_cancel₀ (Z.positive i).ne' h₆
  have h₈ := mul_right_cancel₀ (pow_pos (Z.positive i) 2).ne' h₇
  change Z.V i = V₀ i
  linarith

/-- The potential in the notation of the meshes. -/
theorem match_potential_mesh {k : ℕ} {w f : Fin k → ℝ} {J : Fin k → Fin k → ℝ}
    (hw : ∀ i, 0 < w i) (hf : ∀ i, 0 < f i) :
    ringPotential w f J = (⟨w,J⟩ : Mesh (Fin k)).pot f := by
  funext i
  have h₁ := hw i
  have h₂ := Real.sqrt_pos.mpr (hf i)
  have h₃ : f i = Real.sqrt (f i) * Real.sqrt (f i) := (Real.mul_self_sqrt (hf i).le).symm
  unfold ringPotential Mesh.pot Mesh.lap
  have h₄ : ∑ j, J i j * (f i - Real.sqrt (f i * f j)) =
      Real.sqrt (f i) * ∑ j, J i j * (Real.sqrt (f i) - Real.sqrt (f j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.sqrt_mul (hf i).le]
    nth_rewrite 1 [h₃]
    ring
  rw [h₄]
  change _ = (Real.sqrt (f i) + (∑ j, J i j * (Real.sqrt (f i) - Real.sqrt (f j))) / w i) / _
  generalize (∑ j, J i j * (Real.sqrt (f i) - Real.sqrt (f j))) = T
  generalize Real.sqrt (f i) = s at *
  rw [h₃]
  have h₆ := h₁.ne'
  have h₇ := h₂.ne'
  field_simp

end Ordered.Profile.Built
end
