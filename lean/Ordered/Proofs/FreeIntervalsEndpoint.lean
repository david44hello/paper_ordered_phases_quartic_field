-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsPath

/-! §22. Recover the endpoint law and its moment directly from the slice's
free kernels. No second Gaussian-coordinate description of the line is required. -/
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

theorem ind_moments {s : Set Ω} (hs : MeasurableSet s) : AllLp μ (ind μ hs) := by
  intro p _ _
  have he : ⇑(ind μ hs) =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  exact ((memLp_const _).indicator hs.nullMeasurableSet).ae_eq he.symm

section
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} {x y : Z → Ω}

theorem rectangle (hx : QuasiMeasurePreserving x ρ μ) (hy : QuasiMeasurePreserving y ρ μ)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (he : MeasurableSet ((fun z => (x z,y z)) ⁻¹' (s ×ˢ t))) :
    (∫ z, conj (ind μ hs (x z)) * ind μ ht (y z) ∂ρ) =
      (ρ.real ((fun z => (x z,y z)) ⁻¹' (s ×ˢ t)) : ℂ) := by
  let A := (fun z => (x z,y z)) ⁻¹' (s ×ˢ t)
  have h₁ := hx.ae_eq_comp (show ⇑(ind μ hs) =ᵐ[μ] s.indicator
    (fun _ => (1:ℂ)) from indicatorConstLp_coeFn)
  have h₂ := hy.ae_eq_comp (show ⇑(ind μ ht) =ᵐ[μ] t.indicator
    (fun _ => (1:ℂ)) from indicatorConstLp_coeFn)
  have h₃ : (∫ z, A.indicator (fun _ => (1:ℂ)) z ∂ρ) = (ρ.real A : ℂ) := by
    rw [integral_indicator he,setIntegral_const]
    simp [A]
  refine (integral_congr_ae ?_).trans h₃
  filter_upwards [h₁,h₂] with z hu hv
  simp only [Function.comp_apply] at hu hv
  rw [hu,hv]
  have hz : z ∈ A ↔ x z ∈ s ∧ y z ∈ t := Iff.rfl
  by_cases h : x z ∈ s <;> by_cases k : y z ∈ t <;> simp [hz,h,k]

end

namespace Flow
variable {F : Flow S ν} {a b : ℝ} {w : Λ → ℝ} {K : Op μ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Formula.matrix (h : F.Formula a b w K) (u v : H μ) (hu : AllLp μ u) :
    ⟪u,K v⟫_ℂ = ∫ ω, (w ω : ℂ) * (conj (u (F.x a ω)) * v (F.x b ω)) ∂ν := by
  have he := h.test (fun ω => conj (u (F.x a ω)))
    (Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable u).measurable.comp (F.adapted a)))
    (hu.conj.pull (F.stationary a)) v
  have hm : Measurable (fun x => conj (u x) * K v x) :=
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable u).measurable).mul
      (Lp.stronglyMeasurable _).measurable
  have hp := integral_map (F.stationary a).measurable.aemeasurable
    (μ := ν) hm.aestronglyMeasurable
  rw [(F.stationary a).map_eq] at hp
  simp only [L2.inner_def,RCLike.inner_apply']
  refine hp.trans (he.symm.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)))
  ring

variable (F)

def pair (a b : ℝ) (ω : Λ) := (F.x a ω,F.x b ω)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pair_meas (a b : ℝ) : Measurable (F.pair a b) :=
  (F.stationary a).measurable.prodMk (F.stationary b).measurable

/-- The positive kernel on the slice really is the density of the pair
of endpoints on the specified free probability space. -/
theorem endpoints (h : a < b) :
    ν.map (F.pair a b) = SlabTransfer.density (μ.prod μ) (S.kernel _ (sub_pos.mpr h)).K := by
  let A := untwisted P S.J (sub_pos.mpr h)
  let R := S.kernel _ (sub_pos.mpr h)
  let ρ := SlabTransfer.density (μ.prod μ) R.K
  let D : EndpointLaw ρ μ μ R.K :=
    ⟨Prod.fst,Prod.snd,measurable_fst,measurable_snd,Measure.map_id⟩
  have : IsFiniteMeasure ρ := D.finite R.rows.represents
  have : IsProbabilityMeasure (ν.map (F.pair a b)) :=
    (Measure.isProbabilityMeasure_map_iff (F.pair_meas a b).aemeasurable).mpr inferInstance
  change ν.map (F.pair a b) = ρ
  apply Measure.ext_prod
  intro s t hs ht
  have he := (F.link a b (sub_pos.mpr h) rfl (Link.bare A) rfl).matrix
    (ind μ hs) (ind μ ht) (ind_moments hs)
  simp only [Link.bare,Function.comp_apply,Complex.ofReal_one,one_mul] at he
  have h₁ := rectangle (F.stationary a).quasiMeasurePreserving
    (F.stationary b).quasiMeasurePreserving hs ht ((F.pair_meas a b) (hs.prod ht))
  have h₂ := rectangle (show QuasiMeasurePreserving D.i ρ μ from ⟨D.hi.aemeasurable,D.left_ac⟩)
    (show QuasiMeasurePreserving D.j ρ μ from ⟨D.hj.aemeasurable,D.right_ac⟩)
    hs ht ((D.hi.prodMk D.hj) (hs.prod ht))
  have e : (ν.real (F.pair a b ⁻¹' (s ×ˢ t)) : ℂ) = (ρ.real (s ×ˢ t) : ℂ) :=
    h₁.symm.trans (he.symm.trans ((D.matrix R.rows.represents _ _).trans h₂))
  rw [Measure.map_apply (F.pair_meas a b) (hs.prod ht)]
  rw [Complex.ofReal_inj] at e
  exact (ofReal_measureReal (measure_ne_top ν _)).symm.trans
    ((congrArg ENNReal.ofReal e).trans (ofReal_measureReal (measure_ne_top ρ _)))

def law (h : a < b) : Law ν μ where
  x := F.pair a b
  meas := F.pair_meas a b
  ac := by rw [F.endpoints h]; exact withDensity_absolutelyContinuous _ _

theorem free_ae (h : a < b) :
    (F.law h).free =ᵐ[μ.prod μ] (S.kernel _ (sub_pos.mpr h)).K := by
  change jointKernel μ μ (ν.map (F.pair a b)) =ᵐ[μ.prod μ] _
  rw [F.endpoints h]
  let R := S.kernel _ (sub_pos.mpr h)
  filter_upwards [Measure.rnDeriv_withDensity (μ.prod μ) R.rows.meas.ennreal_ofReal] with p hp
  exact (congrArg ENNReal.toReal hp).trans (ENNReal.toReal_ofReal (R.rows.nonneg _))

def power (h : a < b) := (S.kernel _ (sub_pos.mpr h)).p.toReal - 1
def dual (h : a < b) := Real.conjExponent (power (S := S) h)
def exponent (h : a < b) := ENNReal.ofReal (2 * dual (S := S) h)

omit [IsProbabilityMeasure μ] in
theorem conjugate (h : a < b) :
    (power (S := S) h).HolderConjugate (dual (S := S) h) := by
  apply Real.HolderConjugate.conjExponent
  let R := S.kernel _ (sub_pos.mpr h)
  have he := (ENNReal.toReal_lt_toReal (by norm_num) R.finite).mpr R.gt
  norm_num at he
  change 1 < R.p.toReal - 1
  linarith

omit [IsProbabilityMeasure μ] in
theorem one_le (h : a < b) : 1 ≤ exponent (S := S) h := by
  have he := (conjugate (S := S) h).symm.lt
  exact ENNReal.one_le_ofReal.mpr (by linarith)

theorem free_moment (h : a < b) :
    MemLp (F.law h).free (ENNReal.ofReal (power (S := S) h + 1)) (μ.prod μ) := by
  rw [power,sub_add_cancel,ENNReal.ofReal_toReal (S.kernel _ (sub_pos.mpr h)).finite]
  exact (S.kernel _ (sub_pos.mpr h)).moment.ae_eq (F.free_ae h).symm

def weighted (h : a < b) (W : Weight ν) (hm : MemLp W.W (exponent (S := S) h) ν) :=
  (F.law h).operator W (conjugate h) (F.free_moment h) hm

variable {F}

/-- Equality on indicators on the left and arbitrary L² tests on the
right suffices to identify the operator on the original slice space. -/
theorem Formula.identify {W : Weight ν} (g : F.Formula a b W.W K)
    (h : a < b) (hm : MemLp W.W (exponent (S := S) h) ν) :
    K = F.weighted h W hm := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  have h₁ := (Lp.memLp (K v)).integrable (by norm_num)
  have h₂ := (Lp.memLp (F.weighted h W hm v)).integrable (by norm_num)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => h₁.integrableOn) (fun _ _ _ => h₂.integrableOn) ?_
  intro s hs _
  rw [← ind_inner hs,← ind_inner hs,g.matrix _ _ (ind_moments hs)]
  exact ((F.law h).matrix W (conjugate h) (F.free_moment h) hm _ _).symm

end Flow

end Ordered.MeridianApprox.FreeIntervals
end
