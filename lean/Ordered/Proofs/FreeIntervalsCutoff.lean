-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsEnergy

/-! §22. Construct a measurable half interaction from three compatible
cutoffs. Smooth interior polynomials give the half sigma field. Estimates
of the negative tail may use a different cutoff, and rotational invariance
is tested only for the full interaction. -/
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

def halfLp (f : S.Half) : Lp ℝ 2 μ :=
  ((f.property.good S.gaussian).mem 2 (by norm_num)).toLp _

theorem halfLp_ae (f : S.Half) : ⇑(halfLp f) =ᵐ[μ] f.val := MemLp.coeFn_toLp _

/-- These inputs concern only finite cutoffs. In particular no version
of the limiting interaction or integrability of its exponential is assumed. -/
structure Cutoff (S : Slice P μ ι) where
  half : ℕ → S.Half
  cauchy : CauchySeq (fun n => halfLp (half n))
  negative : ℕ → Ω → ℝ
  measurable : ∀ n, Measurable (negative n)
  close_negative : TendstoInMeasure μ
    (fun n x => negative n x - (half n).val x) atTop (fun _ => 0)
  uniform : ∀ t : ℝ, 0 < t → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
    eLpNorm (fun x => Real.exp (-t * negative n x)) 1 μ ≤ C
  full : ℕ → Ω → ℝ
  invariant : ∀ n r, full n ∘ S.α r =ᵐ[μ] full n
  close_full : TendstoInMeasure μ
    (fun n x => full n x - ((half n).val x + (half n).val (S.θ x))) atTop (fun _ => 0)

namespace Cutoff
variable (D : Cutoff S)

theorem measurable_lim {Y : Type} [m : MeasurableSpace Y] (f : ℕ → Y → ℝ)
    (hm : ∀ i, Measurable (f i)) :
    Measurable (fun x => limUnder atTop (fun i => f i x)) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := f) fun i =>
    (hm i).stronglyMeasurable).measurable

theorem limit :
    ∃ V : Ω → ℝ, Measurable[generated S.X] V ∧ MemLp V 2 μ ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ x ∂μ,
        Tendsto (fun i => (D.half (n i)).val x) atTop (𝓝 (V x)) := by
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete D.cauchy
  have h := (tendstoInMeasure_of_tendsto_Lp hu).congr_left (fun i => halfLp_ae (D.half i))
  obtain ⟨n,hn,ha⟩ := h.exists_seq_tendsto_ae
  let V (x : Ω) := limUnder atTop (fun i => (D.half (n i)).val x)
  have hm : Measurable[generated S.X] V :=
    measurable_lim (m := generated S.X) (fun i => (D.half (n i)).val)
      (fun i => @Poly.measurable ι Ω (generated S.X) S.X _
        (measurable_generated S.X) (D.half (n i)).property)
  have he : V =ᵐ[μ] u := ha.mono fun _ hx => hx.limUnder_eq
  refine ⟨V,hm,(Lp.memLp u).ae_eq he.symm,n,hn,?_⟩
  filter_upwards [he,ha] with x hx ht
  rw [hx]
  exact ht

theorem tail {V : Ω → ℝ} (hm : Measurable V)
    {n : ℕ → ℕ} (hn : StrictMono n)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun i => (D.half (n i)).val x) atTop (𝓝 (V x)))
    (t : ℝ) (ht : 0 < t) : Integrable (fun x => Real.exp (-t * V x)) μ := by
  obtain ⟨C,hC,hb⟩ := D.uniform t ht
  obtain ⟨m,hm',hc⟩ := (D.close_negative.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  have hmeas : Measurable (fun x => Real.exp (-t * V x)) :=
    (measurable_const.mul hm).exp
  rw [← memLp_one_iff_integrable,memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hC)
  refine Lp.eLpNorm_le_of_ae_tendsto
    (u := (atTop : Filter ℕ)) (Eventually.of_forall fun i => hb (n (m i)))
    (fun i => (measurable_const.mul (D.measurable _)).exp.aestronglyMeasurable)
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ha,hc] with x hx hc'
  have he : Tendsto (fun i => D.negative (n (m i)) x) atTop (𝓝 (V x)) := by
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using hc'.add (hx.comp hm'.tendsto_atTop)
  exact (he.const_mul (-t)).rexp

theorem invariant_limit {V : Ω → ℝ} {n : ℕ → ℕ} (hn : StrictMono n)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun i => (D.half (n i)).val x) atTop (𝓝 (V x)))
    (r : ℝ) : (fun x => V (S.α r x) + V (S.θ (S.α r x))) =ᵐ[μ]
      fun x => V x + V (S.θ x) := by
  obtain ⟨m,hm,hc⟩ := (D.close_full.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  have hi : ∀ᵐ x ∂μ, Tendsto (fun i => D.full (n (m i)) x) atTop (𝓝 (V x + V (S.θ x))) := by
    filter_upwards [ha,S.reflect.quasiMeasurePreserving.ae ha,hc] with x hx hy hz
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using
      hz.add ((hx.add hy).comp hm.tendsto_atTop)
  filter_upwards [hi,(S.preserves r).quasiMeasurePreserving.ae hi,
    ae_all_iff.mpr (fun i => D.invariant i r)] with x hx hy hz
  exact tendsto_nhds_unique (hy.congr fun i => hz (n (m i))) hx

def energy : Energy S := by
  let V := D.limit.choose
  have hm := D.limit.choose_spec.1
  have h := D.limit.choose_spec.2.2.choose_spec
  exact ⟨V,hm,D.tail (hm.mono (generated_le S.gaussian) le_rfl) h.1 h.2,
    D.invariant_limit h.1 h.2⟩

theorem square : MemLp (potential D.energy) 2 μ := by
  have hm : MemLp D.energy.V 2 μ := D.limit.choose_spec.2.1
  exact hm.add (hm.comp_measurePreserving S.reflect)

def mixture {I : Type} [Fintype I] (B : I → Cutoff S) (c : ℝ → I → ℝ)
    (hc : ∀ i, Continuous (fun t => c t i)) (hn : ∀ t i, 0 ≤ c t i)
    (hs : ∀ t, ∑ i, c t i = 1) : Mixture S I :=
  ⟨fun i => (B i).energy,fun i => (B i).square,c,hc,hn,hs⟩

end Cutoff

end Ordered.MeridianApprox.FreeIntervals
end
