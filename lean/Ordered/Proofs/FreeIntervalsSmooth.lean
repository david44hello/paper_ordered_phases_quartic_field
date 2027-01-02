-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsModel

/-! §22. Use the actual smooth test functions from meridional density.
The common compact set for an arbitrary finite family of tests is constructed here. -/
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

open scoped Real

def coeffSide (s : Smear) (b : Bool) (k : ℤ) :=
  if b then conj (s.coeff k) else s.coeff k

theorem coeff_integral (s : Smear) {K : Set ℝ} (hK : MeasurableSet K)
    (hs : tsupport s.f ⊆ K) (b : Bool) (k : ℤ) :
    (∫ x : K, (s.f x : ℂ) * wave k (-(if b then -(x:ℝ) else (x:ℝ)) : ℝ) ∂volume.comap ((↑) : K → ℝ)) =
      coeffSide s b k := by
  let f := fun x : ℝ => (s.f x : ℂ) * wave k (-(if b then -x else x) : ℝ)
  have he (x : ℝ) (hx : x ∉ K) : f x = 0 := by
    have h : s.f x = 0 := by
      by_contra hn
      exact hx (hs (subset_tsupport _ hn))
    simp [f,h]
  rw [integral_subtype_comap hK f,setIntegral_eq_integral_of_forall_compl_eq_zero he]
  cases b
  · change _ = conj (∫ x : ℝ, s.f x • wave k x)
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [f,wave,Complex.real_smul,← Complex.exp_conj]
  · simp [f,coeffSide,Smear.coeff,Complex.real_smul]

/-- Single harmonic formula for each generator and its reflection. -/
structure Smooth (S : Slice P μ ι) where
  smear : ι → Smear
  ring : ι → E
  coordinates : ∀ b i, Packet S (vector S b i) (ring i) (coeffSide (smear i) b)

namespace Smooth

omit [IsProbabilityMeasure μ] in
theorem localized (A : Smooth S) : Localized S := by
  intro n l
  let K : Set ℝ := {π/2} ∪ ⋃ i, tsupport (A.smear (l i)).f
  have hK : IsCompact K :=
    isCompact_singleton.union (isCompact_iUnion fun i => (A.smear (l i)).compact)
  have hsub : K ⊆ Ioo 0 π := by
    intro x hx
    rcases hx with rfl|h
    · exact ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (A.smear (l i)).half hi
  have hmem (i : Fin n) : tsupport (A.smear (l i)).f ⊆ K :=
    (subset_iUnion (fun j => tsupport (A.smear (l j)).f) i).trans subset_union_right
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := ⟨⟨π/2,Or.inl rfl⟩⟩
  have : IsFiniteMeasure (volume.comap ((↑) : K → ℝ)) := by
    constructor
    rw [Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtypeVal hK.measurableSet).measurableSet_image' _ .univ,
      image_univ,Subtype.range_coe]
    exact hK.measure_lt_top
  let C : Chart E (Fin n) K := {
    θ := ⟨Subtype.val,continuous_subtypeVal⟩
    inside := fun x => hsub x.property
    ring := A.ring ∘ l
    f := fun i => ⟨fun x => ((A.smear (l i)).f x : ℂ),
      Complex.continuous_ofReal.comp
        ((A.smear (l i)).smooth.continuous.comp continuous_subtypeVal)⟩ }
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    volume.comap ((↑) : K → ℝ),inferInstance,C,fun b i => ?_⟩
  have he : C.mode (volume.comap ((↑) : K → ℝ)) b i = coeffSide (A.smear (l i)) b :=
    funext fun k => coeff_integral _ hK.measurableSet (hmem i) b k
  rw [he]
  exact A.coordinates b _

end Smooth

end Ordered.MeridianApprox.FreeIntervals
end
