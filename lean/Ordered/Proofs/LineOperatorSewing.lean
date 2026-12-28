-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorDiagonal
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Probability.Kernel.CondDistrib
public import Ordered.Proofs.LineOperatorDensity

/-! Section 22. Sew two conditionally independent line bridges
over a reversed endpoint pair. Their weighted loop mass is the trace
of the product of the two integral operators. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

open ProbabilityTheory

namespace Law

variable {Ω Ψ X : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace X]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ψ] [Nonempty Ψ]
    {P : Measure Ω} {Q : Measure Ψ} {μ : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
    (l : Law P μ) (r : Law Q μ) (w : Weight P) (v : Weight Q)

def bridge := condDistrib id l.x P

instance bridgeMarkov : IsMarkovKernel l.bridge := by unfold bridge; infer_instance

def charged (p : X × X) := ∫⁻ ω, ENNReal.ofReal (w.W ω) ∂l.bridge p

omit [IsProbabilityMeasure μ] in
theorem charged_meas : Measurable (l.charged w) := w.meas.ennreal_ofReal.lintegral_kernel

omit [IsProbabilityMeasure μ] in
theorem bridge_law : (P.map l.x).withDensity (l.charged w) = l.endpoints w := by
  refine Measure.ext fun s hs => ?_
  let f := fun u : (X × X) × Ω => ENNReal.ofReal (w.W u.2)
  have hf : Measurable f := w.meas.ennreal_ofReal.comp measurable_snd
  have he := Measure.setLIntegral_compProd (μ := P.map l.x) (κ := l.bridge)
    hf hs MeasurableSet.univ
  rw [bridge, compProd_map_condDistrib l.meas.aemeasurable aemeasurable_id,
    setLIntegral_map (hs.prod MeasurableSet.univ) hf (l.meas.prodMk measurable_id)] at he
  simp only [Measure.restrict_univ,show
    (fun a => (l.x a,id a)) ⁻¹' (s ×ˢ (univ : Set Ω)) = l.x ⁻¹' s by ext; simp] at he
  rw [withDensity_apply _ hs,endpoints,Measure.map_apply l.meas hs,Weight.weighted,
    withDensity_apply _ (l.meas hs)]
  exact he.symm

theorem charged_eq :
    (fun p => ENNReal.ofReal (l.kernel w p)) =ᵐ[μ.prod μ]
      fun p => ENNReal.ofReal (l.free p) * l.charged w p := by
  apply (withDensity_eq_iff_of_sigmaFinite (l.kernel_meas w).ennreal_ofReal.aemeasurable
    (l.free_meas.ennreal_ofReal.mul (l.charged_meas w)).aemeasurable).mp
  change density (μ.prod μ) (l.kernel w) =
    (μ.prod μ).withDensity ((fun p => ENNReal.ofReal (l.free p)) * l.charged w)
  rw [withDensity_mul _ l.free_meas.ennreal_ofReal (l.charged_meas w),
    ← l.law w, ← l.bridge_law w, l.free_law]
  rfl

/-- The two free intervals are traversed in opposite directions between
their common endpoints. No reversal symmetry of their weights is needed. -/
def bridges := (l.bridge.comap Prod.swap measurable_swap) ×ₖ r.bridge

def loop : Measure (Ω × Ψ) :=
  ((μ.prod μ).withDensity (fun p =>
    ENNReal.ofReal (l.free p.swap) * ENNReal.ofReal (r.free p))).bind (l.bridges r)

theorem sewn_lintegral :
    (∫⁻ z, ENNReal.ofReal (w.W z.1) * ENNReal.ofReal (v.W z.2) ∂l.loop r) =
      ∫⁻ p, ENNReal.ofReal (l.kernel w p.swap * r.kernel v p) ∂μ.prod μ := by
  have hm : Measurable (fun z : Ω × Ψ => ENNReal.ofReal (w.W z.1) * ENNReal.ofReal (v.W z.2)) :=
    (w.meas.ennreal_ofReal.comp measurable_fst).mul (v.meas.ennreal_ofReal.comp measurable_snd)
  have hf : Measurable (fun p => ENNReal.ofReal (l.free p.swap) * ENNReal.ofReal (r.free p)) :=
    (l.free_meas.ennreal_ofReal.comp measurable_swap).mul r.free_meas.ennreal_ofReal
  rw [loop, Measure.lintegral_bind (l.bridges r).aemeasurable hm.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hf
      (hm.lintegral_kernel (κ := l.bridges r))]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
    (l.charged_eq w),r.charged_eq v] with p hp hq
  simp only [Function.comp_apply] at hp
  rw [Pi.mul_apply, bridges, Kernel.prod_apply, Kernel.comap_apply,
    lintegral_prod_mul w.meas.ennreal_ofReal.aemeasurable v.meas.ennreal_ofReal.aemeasurable,
    ENNReal.ofReal_mul (l.kernel_nn _ _),hp,hq]
  unfold charged
  ac_rfl

theorem sewn_trace {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ (H μ))
    (hw : MemLp (l.kernel w) 2 (μ.prod μ)) (hv : MemLp (r.kernel v) 2 (μ.prod μ))
    {U V : H μ →L[ℂ] H μ}
    (hu : Represents (l.kernel w) U) (ht : Represents (r.kernel v) V) :
    HasSum (fun i => ⟪b i,(U*V) (b i)⟫_ℂ)
      (Complex.ofReal (∫⁻ z, ENNReal.ofReal (w.W z.1) * ENNReal.ofReal (v.W z.2)
        ∂l.loop r).toReal) := by
  have hi : Integrable (fun p => l.kernel w p.swap * r.kernel v p) (μ.prod μ) :=
    (HS.swap_mem hw).integrable_mul hv
  have hn : ∀ p, 0 ≤ l.kernel w p.swap * r.kernel v p :=
    fun p => mul_nonneg (l.kernel_nn _ _) (r.kernel_nn _ _)
  rw [sewn_lintegral, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]
  exact HS.trace_product hu ht hw hv b

omit [IsProbabilityMeasure μ] in
/-- Before normalization the two free bridges carry one copy of the
free density for each traversal. -/
theorem loop_mass :
    (l.loop r) univ = ∫⁻ p, ENNReal.ofReal (l.free p.swap * r.free p) ∂μ.prod μ := by
  rw [loop,Measure.bind_apply MeasurableSet.univ (l.bridges r).aemeasurable]
  have hm (p) : l.bridges r p univ = 1 := by
    rw [bridges,Kernel.prod_apply,Kernel.comap_apply,measure_univ]
  simp_rw [hm]
  rw [lintegral_one,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lintegral_congr fun p => (ENNReal.ofReal_mul (l.free_nn _)).symm

omit [IsProbabilityMeasure μ] in
theorem loop_symmetric (hs : ∀ᵐ p ∂μ.prod μ, l.free p.swap = l.free p) :
    (l.loop l) univ = ∫⁻ p, ENNReal.ofReal (l.free p ^ 2) ∂μ.prod μ := by
  rw [l.loop_mass l]
  refine lintegral_congr_ae ?_
  filter_upwards [hs] with p hp
  rw [hp,pow_two]

theorem normalizer (hs : ∀ᵐ p ∂μ.prod μ, l.free p.swap = l.free p)
    (hi : MemLp l.free 2 (μ.prod μ)) :
    (l.loop l) univ ≠ 0 ∧ (l.loop l) univ ≠ ∞ := by
  rw [l.loop_symmetric hs,← ofReal_integral_eq_lintegral_ofReal hi.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)]
  refine ⟨(ENNReal.ofReal_pos.mpr ?_).ne', ENNReal.ofReal_ne_top⟩
  by_contra! h
  have hn : l.free =ᵐ[μ.prod μ] 0 := by
    have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      hi.integrable_sq).mp (le_antisymm h (integral_nonneg fun _ => sq_nonneg _))
    filter_upwards [he] with p hp
    simpa using hp
  have he : (P.map l.x) univ = 0 := by
    have hf : (fun p => ENNReal.ofReal (l.free p)) =ᵐ[μ.prod μ] 0 := by
      filter_upwards [hn] with p hp
      simp [hp]
    rw [l.free_law,density,withDensity_congr_ae hf]
    simp
  rw [Measure.map_apply l.meas MeasurableSet.univ,preimage_univ,measure_univ] at he
  exact one_ne_zero he

def periodic (hs : ∀ᵐ p ∂μ.prod μ, l.free p.swap = l.free p)
    (hi : MemLp l.free 2 (μ.prod μ)) : ProbabilityMeasure (Ω × Ω) :=
  ⟨((l.loop l) univ)⁻¹ • l.loop l,by
    constructor
    rw [smul_apply,smul_eq_mul,mul_comm,
      ENNReal.mul_inv_cancel (l.normalizer hs hi).1 (l.normalizer hs hi).2]⟩

/-- Normalized free loop expectation multiplied by the free loop mass. -/
theorem periodic_trace {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ (H μ))
    (hs : ∀ᵐ p ∂μ.prod μ, l.free p.swap = l.free p)
    (hi : MemLp l.free 2 (μ.prod μ)) (w v : Weight P)
    (hw : MemLp (l.kernel w) 2 (μ.prod μ)) (hv : MemLp (l.kernel v) 2 (μ.prod μ))
    {U V : H μ →L[ℂ] H μ}
    (hu : Represents (l.kernel w) U) (ht : Represents (l.kernel v) V) :
    HasSum (fun i => ⟪b i,(U*V) (b i)⟫_ℂ)
      (Complex.ofReal ((l.loop l).real univ *
        (∫⁻ z, ENNReal.ofReal (w.W z.1) * ENNReal.ofReal (v.W z.2)
          ∂(l.periodic hs hi).toMeasure).toReal)) := by
  have he : (l.loop l) univ • (l.periodic hs hi).toMeasure = l.loop l := by
    change (l.loop l) univ • (((l.loop l) univ)⁻¹ • l.loop l) = _
    rw [smul_smul, ENNReal.mul_inv_cancel (l.normalizer hs hi).1 (l.normalizer hs hi).2,
      one_smul]
  rw [Measure.real,← ENNReal.toReal_mul,← smul_eq_mul ((l.loop l) univ),
    ← lintegral_smul_measure, he]
  exact l.sewn_trace l w v b hw hv hu ht

end Law
end Ordered.LineOperator
end
