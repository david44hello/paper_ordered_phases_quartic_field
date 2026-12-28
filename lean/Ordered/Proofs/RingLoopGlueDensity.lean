-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorProduct

/-! Section 22, sewing. The free loop at two opposite times has the squared
line density, up to normalization. The finite likelihoods satisfy this
exactly in every signed coordinate, and they converge almost everywhere. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.LineOperator
open SlabTransfer

section Limit
variable {Z : Type} [m : MeasurableSpace Z] {ν ρ : Measure Z}
    [IsProbabilityMeasure ν] {p : ℝ≥0∞} {f : ℕ → Z → ℝ}

/-- The likelihoods converge almost everywhere to the full density. -/
theorem stages_tendsto [IsFiniteMeasure ρ] (ℱ : Filtration ℕ m)
    (hgen : (⨆ n, ℱ n) = m) (had : StronglyAdapted ℱ f)
    (hn : ∀ n z, 0 ≤ f n z)
    (hrect : ∀ n s, MeasurableSet[ℱ n] s → ρ s = ∫⁻ z in s, ENNReal.ofReal (f n z) ∂ν)
    (hp : 1 < p) (hp' : p ≠ ∞) (hb : (⨆ n, eLpNorm (f n) p ν) < ∞) :
    ρ ≪ ν ∧ ∀ᵐ z ∂ν, Tendsto (fun n => f n z) atTop (𝓝 (ρ.rnDeriv ν z).toReal) := by
  obtain ⟨hac,_⟩ := from_stages ℱ hgen had hn hrect hp hp' hb
  refine ⟨hac,?_⟩
  let g := fun z => (ρ.rnDeriv ν z).toReal
  have hg : Integrable g ν := Measure.integrable_toReal_rnDeriv
  have hf (n) := ((had n).mono (ℱ.le n)).aestronglyMeasurable (μ := ν)
  have hi (n) : Integrable (f n) ν :=
    ((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)).mpr
      ((le_iSup (fun i => eLpNorm (f i) p ν) n).trans_lt hb)).integrable hp.le
  have he (n) : f n =ᵐ[ν] ν[g | ℱ n] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hg
      (fun _ _ _ => (hi n).integrableOn) ?_ (had n).aestronglyMeasurable
    intro s hs _
    rw [Measure.setIntegral_toReal_rnDeriv hac,measureReal_def,hrect n s hs,
      ← ofReal_integral_eq_lintegral_ofReal (hi n).integrableOn (ae_of_all _ (hn n)),
      ENNReal.toReal_ofReal (integral_nonneg (hn n))]
  have hl : ν[g | ⨆ n, ℱ n] = g := by
    rw [hgen]
    exact condExp_of_stronglyMeasurable le_rfl
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable hg
  filter_upwards [tendsto_ae_condExp (μ := ν) (ℱ := ℱ) g,ae_all_iff.mpr he] with z hz hez
  rw [hl] at hz
  exact hz.congr fun n => (hez n).symm

end Limit

namespace Oscillator
open ProbabilityTheory

/-- The variance shift of a loop coordinate, from the line correlation a. -/
def doubled (a : ℝ) := 2*a/(1-a)

theorem doubled_add {a : ℝ} (h : 0 < 1-a) : 1 + doubled a = (1+a)/(1-a) := by
  unfold doubled
  field_simp
  ring

theorem ratio_square {a : ℝ} (h₁ : 0 < 1+a) (h₂ : 0 < 1-a) (x : ℝ) :
    ratio (doubled a) x = √(1-a^2) * ratio a x ^ 2 := by
  rw [Real.sqrt_eq_rpow,show 1-a^2 = (1+a)*(1-a) by ring,Real.rpow_def_of_pos (mul_pos h₁ h₂),
    Real.log_mul h₁.ne' h₂.ne',ratio,ratio,← Real.exp_natCast_mul,← Real.exp_add,
    doubled_add h₂,Real.log_div h₁.ne' h₂.ne']
  congr 1
  unfold doubled
  push_cast
  field_simp
  ring

namespace Coordinates
variable {Z : Type} [m : MeasurableSpace Z] {ν ρ ρ' : Measure Z}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] {s : Spectrum}
    (c : Coordinates ν ρ s)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem minor (s : Spectrum) (k : ℕ) : 0 < 1 - s.a k := by
  linarith [(abs_le.mp (s.cap k)).2,s.lt]

def scale (s : Spectrum) (n : ℕ) := ∏ k : Fin n, √(1 - s.a k.val ^ 2)

theorem scale_nonneg (s : Spectrum) (n : ℕ) : 0 ≤ scale s n :=
  Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

theorem scale_le (s : Spectrum) (n : ℕ) : scale s n ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => Real.sqrt_nonneg _) fun k _ =>
    Real.sqrt_le_one.mpr (by linarith [sq_nonneg (s.a k.val)])

def squared (n : ℕ) (z : Z) := scale s n * c.likelihood n z ^ 2

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem squared_nonneg (n : ℕ) (z : Z) : 0 ≤ c.squared n z :=
  mul_nonneg (scale_nonneg s n) (sq_nonneg _)

theorem finite_square (n : ℕ) (u : Fin n → ℝ) :
    (∏ k, ratio (doubled (s.a k.val)) (u k)) = scale s n * s.finite n u ^ 2 := by
  rw [scale,Spectrum.finite,← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => ratio_square (s.variance _) (minor s _) _

section Stage
variable (hi : iIndepFun c.z ρ') (hl : ∀ k, ρ'.map (c.z k) = shifted (doubled (s.a k)))
include hi hl

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] in
theorem loop_proj (n : ℕ) : ρ'.map (c.proj n) =
    density (Measure.pi (fun _ : Fin n => standard)) (fun u => scale s n * s.finite n u ^ 2) := by
  have h := hi.precomp (show Function.Injective (@Fin.val n) from Fin.val_injective)
  refine ((h.map_fun_eq_pi_map (fun k => (c.meas _).aemeasurable)).trans
    (congrArg Measure.pi (funext fun k => hl _))).trans ?_
  have hd := pi_density (ι := Fin n) (Z := fun _ => ℝ) (fun _ => standard)
    (fun k => shifted (doubled (s.a k.val))) (fun k => ratio (doubled (s.a k.val)))
    (fun _ => ratio_meas _) (fun _ _ => (ratio_pos _ _).le)
    (fun k => density_eq (by
      rw [doubled_add (minor s k.val)]
      exact div_pos (s.variance _) (minor s _)))
  exact hd.trans (congrArg _ (funext fun u => finite_square n u))

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] in
theorem loop_stage (n : ℕ) (E : Set Z) (hE : MeasurableSet[c.filtration n] E) :
    ρ' E = ∫⁻ z in E, ENNReal.ofReal (c.squared n z) ∂ν := by
  obtain ⟨t,ht,rfl⟩ := hE
  have hm : Measurable (fun u => scale s n * s.finite n u ^ 2) :=
    ((s.finite_meas n).pow_const 2).const_mul _
  rw [← Measure.map_apply (c.proj_meas n) ht,c.loop_proj hi hl,density,
    withDensity_apply _ ht,← c.base_proj,setLIntegral_map ht hm.ennreal_ofReal (c.proj_meas n)]
  rfl

end Stage

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem likelihood_meas (n : ℕ) : Measurable (c.likelihood n) :=
  (s.finite_meas n).comp (c.proj_meas n)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem squared_bounded :
    (⨆ n, eLpNorm (c.squared n) (ENNReal.ofReal (s.power/2)) ν) < ∞ := by
  let B := ⨆ n, eLpNorm (c.likelihood n) (ENNReal.ofReal s.power) ν
  have hB : B < ∞ := c.bounded
  refine lt_of_le_of_lt (b := B ^ (2:ℝ)) (iSup_le fun n => ?_)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB.ne)
  have h₁ : eLpNorm (c.squared n) (ENNReal.ofReal (s.power/2)) ν ≤
      eLpNorm (fun z => ‖c.likelihood n z‖ ^ (2:ℝ)) (ENNReal.ofReal (s.power/2)) ν := by
    refine eLpNorm_mono
      (((c.likelihood_meas n).pow_const 2).const_mul _).aestronglyMeasurable fun z => ?_
    rw [squared,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (scale_nonneg s n),
      Real.rpow_two,Real.norm_eq_abs,sq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (scale_le s n)
  refine h₁.trans ?_
  rw [eLpNorm_norm_rpow _ (c.likelihood_meas n).aestronglyMeasurable two_pos,
    ← ENNReal.ofReal_mul (by linarith [s.two_lt]),div_mul_cancel₀ _ two_ne_zero]
  exact ENNReal.rpow_le_rpow (le_iSup (fun i => eLpNorm (c.likelihood i) _ ν) n) (by norm_num)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] in
theorem likelihood_adapted (n : ℕ) : StronglyMeasurable[c.filtration n] (c.likelihood n) :=
  ((s.finite_meas n).comp
    (show Measurable[c.filtration n] (c.proj n) from Measurable.of_comap_le le_rfl)).stronglyMeasurable

theorem likelihood_tendsto :
    ρ ≪ ν ∧ ∀ᵐ z ∂ν, Tendsto (fun n => c.likelihood n z) atTop (𝓝 (ρ.rnDeriv ν z).toReal) := by
  have hp : 1 < s.power := by linarith [s.two_lt]
  refine stages_tendsto c.filtration c.exhaustive c.likelihood_adapted
    (fun n z => (s.finite_pos n _).le) c.stage ?_ ENNReal.ofReal_ne_top c.bounded
  simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp) |>.mpr hp)

/-- A second law with the loop variances has the squared density. -/
theorem square_density (hi : iIndepFun c.z ρ')
    (hl : ∀ k, ρ'.map (c.z k) = shifted (doubled (s.a k))) {F : ℝ} (hF : 0 < F)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (fun N => scale s (φ N)) atTop (𝓝 F⁻¹)) :
    ρ' ≪ ν ∧ ∀ᵐ z ∂ν, ENNReal.ofReal F * ρ'.rnDeriv ν z = ρ.rnDeriv ν z ^ 2 := by
  have hp : 1 < s.power/2 := by linarith [s.two_lt]
  obtain ⟨hac,hs⟩ := stages_tendsto (ρ := ρ') c.filtration c.exhaustive
    (f := c.squared) (fun n => ((c.likelihood_adapted n).pow 2).const_mul _)
    c.squared_nonneg (c.loop_stage hi hl)
    (by simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp) |>.mpr hp))
    ENNReal.ofReal_ne_top c.squared_bounded
  refine ⟨hac,?_⟩
  filter_upwards [hs,c.likelihood_tendsto.2,Measure.rnDeriv_lt_top ρ' ν,
    Measure.rnDeriv_lt_top ρ ν] with z h₁ h₂ f₁ f₂
  have he : (ρ'.rnDeriv ν z).toReal = F⁻¹ * (ρ.rnDeriv ν z).toReal ^ 2 :=
    tendsto_nhds_unique (h₁.comp hφ) (ht.mul ((h₂.comp hφ).pow 2))
  rw [← ENNReal.ofReal_toReal f₁.ne,← ENNReal.ofReal_toReal f₂.ne,he,
    ← ENNReal.ofReal_mul hF.le,← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    mul_inv_cancel_left₀ hF.ne']

end Coordinates
end Oscillator
end Ordered.LineOperator
end
