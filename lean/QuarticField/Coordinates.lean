-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import QuarticField.Fields
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.RingTheory.TotallySplit

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Coordinates
open TopologicalSpace
open scoped ENNReal
set_option synthInstance.maxHeartbeats 100000

local instance (j : ℕ) : FiniteDimensional ℝ (Space [×j]→L[ℝ] ℝ) :=
  FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
    ContinuousMultilinearMap.toMultilinearMap_injective

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

theorem secondCountable_jet : SecondCountableTopology Jet := by
  unfold Jet
  infer_instance

abbrev Code := ℕ → ℕ → ℝ

variable {J : Type} (t : J → Test)

def supported (n : ℕ) (i : J) := t i ∈ regionTests (Metric.closedBall 0 (n : ℝ))

theorem eventually_supported (i : J) : ∃ n, supported t n i := by
  obtain ⟨r, hr⟩ := (show IsCompact (tsupport (t i)) from (t i).hasCompactSupport).isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact ⟨n, hr.trans (Metric.closedBall_subset_closedBall hn.le)⟩

/-- A countable dense family on each fixed support ball, picked inside the
given test class. In particular the construction works for tests inside an open set. -/
theorem family (ht : ∃ i, t i = 0) (n : ℕ) :
    ∃ a : ℕ → J, (∀ k, supported t n (a k)) ∧
    ∀ i, supported t n i → ∃ b : ℕ → ℕ,
      Tendsto (fun k => jet (t (a (b k)))) atTop (𝓝 (jet (t i))) := by
  let S : Set Jet := (jet ∘ t) '' {i | supported t n i}
  have := secondCountable_jet
  obtain ⟨i₀, hi₀⟩ := ht
  have h₀ : supported t n i₀ := by
    unfold supported regionTests
    simp [hi₀]
  have : Nonempty S := ⟨⟨jet (t i₀), i₀, h₀, rfl⟩⟩
  obtain ⟨d, hd⟩ := exists_dense_seq S
  have sel (k : ℕ) : ∃ i, supported t n i ∧ jet (t i) = (d k).val := (d k).property
  choose a ha eq using sel
  refine ⟨a, ha, ?_⟩
  intro i hi
  let u : S := ⟨jet (t i), i, hi, rfl⟩
  obtain ⟨x, hx, hu⟩ := mem_closure_iff_seq_limit.mp (hd u)
  choose b hb using hx
  refine ⟨b, ?_⟩
  simp_rw [eq, hb]
  exact (continuous_subtypeVal.tendsto u).comp hu

/-- Measurable encoding and decoding for values on any family of test
functions containing zero. Recovery is pointwise on the Sobolev subspace. -/
theorem recover (ht : ∃ i, t i = 0) :
    ∃ (encode : (J → ℝ) → Code) (decode : Code → J → ℝ),
      Measurable encode ∧ Measurable decode ∧ ∀ X : SobolevField,
        decode (encode (fun i => X.val (t i))) = fun i => X.val (t i) := by
  choose a ha hd using family t ht
  choose N hN using eventually_supported t
  choose b hb using fun i => hd (N i) i (hN i)
  refine ⟨fun x n k => x (a n k),
    fun y i => limsup (fun k => y (N i) (b i k)) atTop, ?_, ?_, ?_⟩
  · exact Measurable.of_eval fun n => Measurable.of_eval fun k => measurable_pi_apply _
  · exact Measurable.of_eval fun i =>
      Measurable.limsup fun k => (measurable_pi_apply (b i k)).comp (measurable_pi_apply (N i))
  · intro X
    funext i
    apply Tendsto.limsup_eq
    rw [tendsto_iff_dist_tendsto_zero]
    obtain ⟨C, _, hC⟩ := X.property.2.2 _ (isCompact_closedBall (0 : Space) (N i : ℝ))
    have h := (tendsto_iff_dist_tendsto_zero.mp (hb i)).const_mul C
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun k => dist_nonneg) fun k => ?_
    rw [Real.dist_eq]
    exact hC _ (ha _ _) _ (hN i)


open ProbabilityTheory
variable {A : Type} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
variable {Y : Type} [MeasurableSpace Y]

/-- Measure identity on each measurable test upgrades to a common null set
when the outcomes can be recovered through a countably generated code. -/
theorem ae_kernel_eq {K L : Kernel A Y} [IsMarkovKernel K] [IsMarkovKernel L]
    (enc : Y → Code) (dec : Code → Y) (he : Measurable enc) (hd : Measurable dec)
    (hK : K.map (dec ∘ enc) = K) (hL : L.map (dec ∘ enc) = L)
    (h : ∀ s : Set Y, MeasurableSet s → ∀ᵐ x ∂μ, K x s = L x s) :
    K =ᵐ[μ] L := by
  have e : K.map enc =ᵐ[μ] L.map enc := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro s u hs hu
    rw [Measure.compProd_apply_prod hs hu, Measure.compProd_apply_prod hs hu]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (h _ (he hu))] with x hx
    rw [Kernel.map_apply' _ he _ hu, Kernel.map_apply' _ he _ hu]
    exact hx
  have e' : (K.map enc).map dec =ᵐ[μ] (L.map enc).map dec := by
    filter_upwards [e] with x hx
    rw [Kernel.map_apply _ hd, Kernel.map_apply _ hd, hx]
  rwa [← Kernel.map_comp_right K he hd, ← Kernel.map_comp_right L he hd, hK, hL] at e'

/-- A kernel whose outputs are induced by distributions is unchanged by
decoding the evaluations on the countable family. -/
theorem map_recover {K : Kernel A (J → ℝ)}
    {encode : (J → ℝ) → Code} {decode : Code → J → ℝ}
    (he : Measurable encode) (hd : Measurable decode)
    (h : ∀ X : SobolevField, decode (encode (fun i => X.val (t i))) = fun i => X.val (t i))
    (hK : ∀ x, ∃ ν : ProbabilityMeasure SobolevField,
      (ν : Measure SobolevField).map (fun X i => X.val (t i)) = K x) :
    K.map (decode ∘ encode) = K := by
  have hm : Measurable (fun (X : SobolevField) i => X.val (t i)) :=
    Measurable.of_eval fun i => (measurable_pi_apply (t i)).comp measurable_subtypeVal
  ext x s hs
  obtain ⟨ν, hx⟩ := hK x
  rw [Kernel.map_apply _ (hd.comp he), ← hx, Measure.map_map (hd.comp he) hm]
  have eq : (decode ∘ encode) ∘ (fun (X : SobolevField) i => X.val (t i)) =
      (fun (X : SobolevField) i => X.val (t i)) := funext h
  rw [eq]

end Coordinates

end QuarticField
end
