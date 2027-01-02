-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsResult

/-! §§22–23. An ordinary reflected bridge for the two half-weights.
Disintegrate the real weight itself. This works on the Brownian product
space even though its full path sigma field need not be standard Borel. -/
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

open ProbabilityTheory
namespace Bridge
variable (L : Law ν μ) (w : Weight ν)

def conditional := condDistrib w.W L.x ν

instance : IsMarkovKernel (conditional L w) := by unfold conditional; infer_instance

def charge (p : Ω × Ω) := ∫⁻ x, ENNReal.ofReal x ∂conditional L w p

omit [IsProbabilityMeasure μ] in
theorem charge_meas : Measurable (charge L w) :=
  measurable_id.ennreal_ofReal.lintegral_kernel

omit [IsProbabilityMeasure μ] in
theorem joint : (ν.map L.x).withDensity (charge L w) = L.endpoints w := by
  refine Measure.ext fun s hs => ?_
  let f := fun p : (Ω × Ω) × ℝ => ENNReal.ofReal p.2
  have hf : Measurable f := measurable_snd.ennreal_ofReal
  have he := Measure.setLIntegral_compProd (μ := ν.map L.x) (κ := conditional L w) hf hs
    MeasurableSet.univ
  rw [conditional,compProd_map_condDistrib L.meas.aemeasurable w.meas.aemeasurable,
    setLIntegral_map (hs.prod MeasurableSet.univ) hf (L.meas.prodMk w.meas)] at he
  simp only [Measure.restrict_univ,show
    (fun a => (L.x a,w.W a)) ⁻¹' (s ×ˢ (univ : Set ℝ)) = L.x ⁻¹' s by ext; simp] at he
  rw [withDensity_apply _ hs,Law.endpoints,Measure.map_apply L.meas hs,Weight.weighted,
    withDensity_apply _ (L.meas hs)]
  exact he.symm

theorem charge_eq :
    (fun p => ENNReal.ofReal (L.kernel w p)) =ᵐ[μ.prod μ]
      fun p => ENNReal.ofReal (L.free p) * charge L w p := by
  apply (withDensity_eq_iff_of_sigmaFinite (L.kernel_meas w).ennreal_ofReal.aemeasurable
    (L.free_meas.ennreal_ofReal.mul (charge_meas L w)).aemeasurable).mp
  change SlabTransfer.density (μ.prod μ) (L.kernel w) =
    (μ.prod μ).withDensity ((fun p => ENNReal.ofReal (L.free p)) * charge L w)
  rw [withDensity_mul _ L.free_meas.ennreal_ofReal (charge_meas L w),← L.law w,
    ← joint L w,L.free_law]
  rfl

def both := conditional L w ×ₖ conditional L w

/-- Two independent copies conditional on the same ordered pair of
endpoints. Reflect the second copy in time when traversing the loop. -/
def halves : Measure (ℝ × ℝ) :=
  ((μ.prod μ).withDensity (fun p => ENNReal.ofReal (L.free p ^ 2))).bind (both L w)

def weightPair (z : ℝ × ℝ) := ENNReal.ofReal z.1 * ENNReal.ofReal z.2

theorem integral : (∫⁻ z, weightPair z ∂halves L w) =
    ∫⁻ p, ENNReal.ofReal (L.kernel w p ^ 2) ∂μ.prod μ := by
  have hm : Measurable weightPair := measurable_fst.ennreal_ofReal.mul measurable_snd.ennreal_ofReal
  have hf : Measurable (fun p => ENNReal.ofReal (L.free p ^ 2)) :=
    (L.free_meas.pow_const _).ennreal_ofReal
  rw [halves,Measure.lintegral_bind (both L w).aemeasurable hm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hf (hm.lintegral_kernel (κ := both L w))]
  refine lintegral_congr_ae ?_
  filter_upwards [charge_eq L w] with p hp
  simp only [Pi.mul_apply,both,Kernel.prod_apply,weightPair,pow_two,
    lintegral_prod_mul (f := ENNReal.ofReal) (g := ENNReal.ofReal) measurable_id.ennreal_ofReal.aemeasurable
      measurable_id.ennreal_ofReal.aemeasurable,
    ENNReal.ofReal_mul (L.kernel_nn _ _),ENNReal.ofReal_mul (L.free_nn _),hp]
  unfold charge
  ac_rfl

omit [IsProbabilityMeasure μ] in
theorem mass : (halves L w) univ = ∫⁻ p, ENNReal.ofReal (L.free p ^ 2) ∂μ.prod μ := by
  rw [halves,Measure.bind_apply MeasurableSet.univ (both L w).aemeasurable]
  have h (p) : both L w p univ = 1 := by rw [both,Kernel.prod_apply,measure_univ]
  simp_rw [h]
  rw [lintegral_one,withDensity_apply _ .univ,Measure.restrict_univ]

theorem finite_positive (h : MemLp L.free 2 (μ.prod μ)) :
    (halves L w) univ ≠ 0 ∧ (halves L w) univ ≠ ∞ := by
  rw [mass,← ofReal_integral_eq_lintegral_ofReal h.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]
  refine ⟨(ENNReal.ofReal_pos.mpr ?_).ne',ENNReal.ofReal_ne_top⟩
  by_contra! hn
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    h.integrable_sq).mp (le_antisymm hn (integral_nonneg fun _ => sq_nonneg _))
  have hz : (fun p => ENNReal.ofReal (L.free p)) =ᵐ[μ.prod μ] 0 := by
    filter_upwards [he] with p hp
    have hh : L.free p = 0 := by simpa using hp
    simp [hh]
  have hzero : (ν.map L.x) univ = 0 := by
    rw [L.free_law,SlabTransfer.density,withDensity_congr_ae hz]
    simp
  rw [Measure.map_apply L.meas MeasurableSet.univ,preimage_univ,measure_univ] at hzero
  exact one_ne_zero hzero

def normalized (h : MemLp L.free 2 (μ.prod μ)) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨((halves L w) univ)⁻¹ • halves L w,by
    constructor
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel
      (finite_positive L w h).1 (finite_positive L w h).2]⟩

def partition (h : MemLp L.free 2 (μ.prod μ)) :=
  (halves L w).real univ * (∫⁻ z, weightPair z ∂(normalized L w h).toMeasure).toReal

theorem partition_eq (h : MemLp L.free 2 (μ.prod μ)) (hm : MemLp (L.kernel w) 2 (μ.prod μ)) :
    partition L w h = ∫ p, L.kernel w p ^ 2 ∂μ.prod μ := by
  have he : (halves L w) univ • (normalized L w h).toMeasure = halves L w := by
    change (halves L w) univ • (((halves L w) univ)⁻¹ • halves L w) = _
    rw [smul_smul,ENNReal.mul_inv_cancel (finite_positive L w h).1 (finite_positive L w h).2,
      one_smul]
  rw [partition,Measure.real,← ENNReal.toReal_mul,← smul_eq_mul ((halves L w) univ),
    ← lintegral_smul_measure,he,integral,← ofReal_integral_eq_lintegral_ofReal
      hm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

end Bridge

namespace Flow
variable (F : Flow S ν) {a b : ℝ} {V : ℝ → Energy S}

theorem free_two (h : a < b) : MemLp (F.law h).free 2 (μ.prod μ) :=
  ((S.kernel _ (sub_pos.mpr h)).moment.mono_exponent
    (S.kernel _ (sub_pos.mpr h)).gt.le).ae_eq (F.free_ae h).symm

def reflectedPartition (D : Profile ν (F.density V)) (h : a < b) :=
  Bridge.partition (F.law h) (D.exactWeight h) (F.free_two h)

theorem reflected_eq (D : Profile ν (F.density V)) (h : a < b) :
    F.reflectedPartition D h = ∫ p, F.kernel D h p ^ 2 ∂μ.prod μ :=
  Bridge.partition_eq (F.law h) (D.exactWeight h) (F.free_two h) (F.kernel_mem D h)

namespace Regular
variable {F} (G : F.Regular V) {D : Traces} {R : ℝ}

theorem of_partitions (hR : 0 < R)
    (h : F.reflectedPartition G.profile (halfTime_pos hR) = D.loop)
    (hc : ∀ a ∈ Icc 0 (halfTime R), F.reflectedPartition (G.frozen a)
      (half_pos (halfTime_pos hR)) = D.short (rise R a)) : G.Scalars D hR := by
  refine ⟨(F.reflected_eq _ _).symm.trans h,fun a ha => ?_⟩
  exact (F.reflected_eq _ _).symm.trans (hc a ha)

end Regular
end Flow

end Ordered.MeridianApprox.FreeIntervals
end
