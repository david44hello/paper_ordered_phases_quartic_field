-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

@[expose] public section
noncomputable section

namespace Ordered.Tilt

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Classical

/-!
# Conditional Mass Continuation and Kernel Equivariance

This module proves the measure-theoretic and complex-analytic results of Section 2
(conditional mass continuation and Euclidean covariance of the conditional laws),
working independently of the model (`QuarticField`) hypotheses and using general
`MeasureTheory.Measure` and `ProbabilityTheory.Kernel` formulations:

1. **Pullback of almost-everywhere properties and countable determining classes**:
   - `ae_comp_of_map_absolutelyContinuous`: pulls back `ν`-a.e. statements along a measurable
     map `τ` whenever `μ.map τ ≪ ν`, without requiring measurability of the predicate set.
   - `finInterEvents` and `piGeneratingEvents`: turn any countable generating event family
     (or `[MeasurableSpace.CountablyGenerated E]`) into a countable generating π-system.
   - `KernelMeasuresDeterminedBy`: general interface upgrading simultaneous countable-event
     identities to `ρ`-a.e. kernel equality, instantiated for generating π-systems,
     countably generated spaces, and measurable countable-code recovery.

2. **Exponential moment bounds and analyticity of conditional mass-tilt ratios**:
   - `HasAllExpMoments`: integrability of `exp (n * |Q|)` for all positive integers `n`,
     with `ae_hasAllExpMoments_of_compProd` deducing conditional a.e. bounds from the
     joint law `ρ ⊗ₘ J`.
   - `differentiable_complexTiltIntegral`, `analyticOnNhd_complexTiltIntegral`,
     `analyticOnNhd_complexEventNum`, `analyticOnNhd_complexTiltDenom`: entireness on `ℂ`
     of mass-tilted conditional numerators and denominators for bounded tests and interior events.
   - `realTiltDenom_pos`, `analyticAt_complexCondRatio_ofReal`,
     `isOpen_and_analyticOnNhd_complexCondRatio`: strict positivity of the real-axis denominator
     and analyticity of the complex conditional ratio on an open neighborhood of `ℝ` in `ℂ`.

3. **Mass-tilted equivalence, disintegration representation, and explicit tilted kernels**:
   - `tiltedMeasure` and `normalizedTiltedMeasure`: mutual absolute continuity across all real
     masses, expectation ratio formula `integral_normalizedTiltedMeasure`, and persistence of
     transport absolute continuity across masses `transport_normalizedTiltedMeasure_absolutelyContinuous`.
   - `ae_realCondRatio_of_compProd_tilted`: any Markov kernel disintegrating the `(S, E)`-marginal
     of the mass-tilted joint law is represented `ρ`-a.e. by `realCondRatio`.
   - `tiltedKernel`: explicit Markov kernel realizing the tilted conditional distribution at every
     real mass.

4. **Simultaneous real-axis continuation, kernel equivariance, and conditional law transport**:
   - `eq_complexTilt_and_realCondRatio_of_seq`: single-trace cross-multiplied entire continuation
     and real-axis ratio equality from agreement along an accumulating sequence of real masses.
   - `ae_all_realCondRatio_eq_of_seq` and `ae_transported_realCondRatio_eq_of_seq`: simultaneous
     real-axis conditional ratio identity outside a single `ρ`-null set across all `μ : ℝ` and
     countably many interior event tests `i : ι`.
   - `kernel_equivariance_of_ratio_seq`, `kernel_equivariance_of_kernel_seq`,
     `kernel_equivariance_of_piSystem`, `kernel_equivariance_of_countablyGenerated`,
     `kernel_equivariance_of_code`, and `ae_all_mass_tiltedKernel_equivariance`:
     recover `(K' μ).comap τ_S hτ_S =ᵐ[ρ] (K μ).map τ_E` at every real mass `μ`.
   - `transport_conditionalLaw`: transports the exterior-conditioned interior kernel equation
     under a measurable field transformation using trace absolute continuity and kernel equivariance.
-/

section MeasureHelpers

/-- Pull back an arbitrary `ν`-almost-everywhere property along a measurable map `f : α → β`
satisfying `μ.map f ≪ ν`, without requiring `{y | p y}` to be measurable. -/
theorem ae_comp_of_map_absolutelyContinuous {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f)
    (hac : μ.map f ≪ ν) {p : β → Prop} (hp : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ x ∂μ, p (f x) := by
  rw [ae_iff] at hp ⊢
  let M : Set β := toMeasurable ν {y | ¬ p y}
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable ν _
  have hM_null : ν M = 0 := by
    rw [measure_toMeasurable]
    exact hp
  have hmap_null : (μ.map f) M = 0 := hac hM_null
  rw [Measure.map_apply hf hM_meas] at hmap_null
  have hsub : {x | ¬ p (f x)} ⊆ f ⁻¹' M := fun x hx =>
    subset_toMeasurable ν {y | ¬ p y} hx
  exact measure_mono_null hsub hmap_null

/-- Finite intersections of an indexed family of events, turning any countable generating
collection into a countable π-system generating the same σ-algebra. -/
def finInterEvents {ι E : Type*} (A : ι → Set E) (F : Finset ι) : Set E :=
  ⋂ i ∈ F, A i

@[simp]
theorem finInterEvents_empty {ι E : Type*} (A : ι → Set E) :
    finInterEvents A ∅ = Set.univ := by
  simp [finInterEvents]

@[simp]
theorem finInterEvents_singleton {ι E : Type*} (A : ι → Set E) (i : ι) :
    finInterEvents A {i} = A i := by
  ext x
  simp [finInterEvents]

theorem finInterEvents_union {ι E : Type*} (A : ι → Set E) (F₁ F₂ : Finset ι) :
    finInterEvents A (F₁ ∪ F₂) = finInterEvents A F₁ ∩ finInterEvents A F₂ := by
  ext x
  simp only [finInterEvents, Finset.mem_union, Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
    fun ⟨h₁, h₂⟩ i hi => hi.elim (h₁ i) (h₂ i)⟩

theorem measurableSet_finInterEvents {ι E : Type*} [MeasurableSpace E]
    {A : ι → Set E} (hA : ∀ i, MeasurableSet (A i)) (F : Finset ι) :
    MeasurableSet (finInterEvents A F) :=
  Finset.measurableSet_biInter F fun i _ => hA i

theorem isPiSystem_range_finInterEvents {ι E : Type*} (A : ι → Set E) :
    IsPiSystem (Set.range (finInterEvents A)) := by
  rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
  exact ⟨F₁ ∪ F₂, finInterEvents_union A F₁ F₂⟩

theorem generateFrom_range_finInterEvents {ι E : Type*} (A : ι → Set E) :
    MeasurableSpace.generateFrom (Set.range (finInterEvents A)) =
      MeasurableSpace.generateFrom (Set.range A) := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨F, rfl⟩
    let : MeasurableSpace E := MeasurableSpace.generateFrom (Set.range A)
    exact Finset.measurableSet_biInter F fun i _ =>
      MeasurableSpace.measurableSet_generateFrom (Set.mem_range_self i)
  · refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨{i}, finInterEvents_singleton A i⟩

/-- Canonical countable generating π-system of events on any countably generated measurable space,
indexed by `Finset ℕ`. -/
def piGeneratingEvents (E : Type*) [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] : Finset ℕ → Set E :=
  finInterEvents (MeasurableSpace.natGeneratingSequence E)

theorem measurableSet_piGeneratingEvents (E : Type*) [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] (F : Finset ℕ) :
    MeasurableSet (piGeneratingEvents E F) :=
  measurableSet_finInterEvents
    (fun n => MeasurableSpace.measurableSet_natGeneratingSequence n) F

theorem isPiSystem_range_piGeneratingEvents (E : Type*) [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] :
    IsPiSystem (Set.range (piGeneratingEvents E)) :=
  isPiSystem_range_finInterEvents (MeasurableSpace.natGeneratingSequence E)

theorem generateFrom_range_piGeneratingEvents (E : Type*) [mE : MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] :
    MeasurableSpace.generateFrom (Set.range (piGeneratingEvents E)) = mE := by
  rw [piGeneratingEvents, generateFrom_range_finInterEvents,
    MeasurableSpace.generateFrom_natGeneratingSequence E]

/-- A family of events `U : ι → Set E` determines equality between two kernels `κ₁, κ₂`
`ρ`-almost everywhere if agreement on all `U i` implies equality of the fiber measures. -/
def KernelMeasuresDeterminedBy {S E ι : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ρ : Measure S) (U : ι → Set E) (κ₁ κ₂ : Kernel S E) : Prop :=
  ∀ᵐ s ∂ρ, (∀ i : ι, κ₁ s (U i) = κ₂ s (U i)) → κ₁ s = κ₂ s

theorem kernel_ae_eq_of_determined {S E ι : Type*} [MeasurableSpace S] [MeasurableSpace E]
    {ρ : Measure S} {U : ι → Set E} {κ₁ κ₂ : Kernel S E}
    (hdet : KernelMeasuresDeterminedBy ρ U κ₁ κ₂)
    (heq : ∀ᵐ s ∂ρ, ∀ i : ι, κ₁ s (U i) = κ₂ s (U i)) :
    κ₁ =ᵐ[ρ] κ₂ := by
  filter_upwards [hdet, heq] with s hs h
  exact hs h

theorem kernel_ae_eq_of_measureReal_determined {S E ι : Type*}
    [MeasurableSpace S] [MeasurableSpace E]
    {ρ : Measure S} {U : ι → Set E} {κ₁ κ₂ : Kernel S E}
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂]
    (hdet : KernelMeasuresDeterminedBy ρ U κ₁ κ₂)
    (heq : ∀ᵐ s ∂ρ, ∀ i : ι, (κ₁ s).real (U i) = (κ₂ s).real (U i)) :
    κ₁ =ᵐ[ρ] κ₂ := by
  refine kernel_ae_eq_of_determined hdet ?_
  filter_upwards [heq] with s hs i
  exact (measureReal_eq_measureReal_iff (measure_ne_top (κ₁ s) (U i))
    (measure_ne_top (κ₂ s) (U i))).mp (hs i)

/-- Any generating π-system `U : ι → Set E` determines equality of Markov kernels. -/
theorem kernelMeasuresDeterminedBy_of_piSystem {S E ι : Type*}
    [MeasurableSpace S] [mE : MeasurableSpace E]
    (ρ : Measure S) {U : ι → Set E}
    (hpi : IsPiSystem (Set.range U))
    (hgen : mE = MeasurableSpace.generateFrom (Set.range U))
    (κ₁ κ₂ : Kernel S E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    KernelMeasuresDeterminedBy ρ U κ₁ κ₂ := by
  refine Eventually.of_forall fun s hs => ?_
  refine ext_of_generate_finite (Set.range U) hgen hpi ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact hs i
  · rw [measure_univ, measure_univ]

/-- On any countably generated measurable space `E`, `piGeneratingEvents E` determines
equality of Markov kernels unconditionally. -/
theorem kernelMeasuresDeterminedBy_piGeneratingEvents {S E : Type*}
    [MeasurableSpace S] [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    (ρ : Measure S) (κ₁ κ₂ : Kernel S E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    KernelMeasuresDeterminedBy ρ (piGeneratingEvents E) κ₁ κ₂ :=
  kernelMeasuresDeterminedBy_of_piSystem ρ
    (isPiSystem_range_piGeneratingEvents E)
    (generateFrom_range_piGeneratingEvents E).symm κ₁ κ₂

/-- If fiber measures of `κ₁, κ₂` are `ρ`-a.e. recovered through measurable encoding and decoding
maps into a countably generated measurable space `C` (generalizing countable test-evaluation codes
on non-countably-generated spaces), the pulled-back generating π-system determines `κ₁` and `κ₂`. -/
theorem kernelMeasuresDeterminedBy_of_code {S E C : Type*}
    [MeasurableSpace S] [MeasurableSpace E] [MeasurableSpace C]
    [MeasurableSpace.CountablyGenerated C]
    (ρ : Measure S) {enc : E → C} {dec : C → E}
    (henc : Measurable enc) (hdec : Measurable dec)
    (κ₁ κ₂ : Kernel S E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hrec₁ : ∀ᵐ s ∂ρ, (κ₁ s).map (dec ∘ enc) = κ₁ s)
    (hrec₂ : ∀ᵐ s ∂ρ, (κ₂ s).map (dec ∘ enc) = κ₂ s) :
    KernelMeasuresDeterminedBy ρ (fun F : Finset ℕ => enc ⁻¹' piGeneratingEvents C F) κ₁ κ₂ := by
  filter_upwards [hrec₁, hrec₂] with s hs₁ hs₂ h_agree
  have h_enc_eq : (κ₁ s).map enc = (κ₂ s).map enc := by
    have : IsProbabilityMeasure ((κ₁ s).map enc) :=
      ⟨by rw [Measure.map_apply henc MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure ((κ₂ s).map enc) :=
      ⟨by rw [Measure.map_apply henc MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ext_of_generate_finite (Set.range (piGeneratingEvents C))
      (generateFrom_range_piGeneratingEvents C).symm
      (isPiSystem_range_piGeneratingEvents C) ?_ ?_
    · rintro _ ⟨F, rfl⟩
      rw [Measure.map_apply henc (measurableSet_piGeneratingEvents C F),
        Measure.map_apply henc (measurableSet_piGeneratingEvents C F)]
      exact h_agree F
    · rw [measure_univ, measure_univ]
  calc
    κ₁ s = (κ₁ s).map (dec ∘ enc) := hs₁.symm
    _ = ((κ₁ s).map enc).map dec := (Measure.map_map hdec henc).symm
    _ = ((κ₂ s).map enc).map dec := by rw [h_enc_eq]
    _ = (κ₂ s).map (dec ∘ enc) := Measure.map_map hdec henc
    _ = κ₂ s := hs₂

end MeasureHelpers

section ExpMomentsAndAnalyticity

/-- Exponential moment condition on a measure `ν` for an observable `Q : Ω → ℝ`:
`exp (n * |Q|)` is `ν`-integrable for every positive natural number `n`. -/
def HasAllExpMoments {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (Q : Ω → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → Integrable (fun ω => Real.exp ((n : ℝ) * |Q ω|)) ν

/-- `HasAllExpMoments ν Q` implies integrability of `exp (A * |Q|)` for every real `A`. -/
theorem HasAllExpMoments.integrable_exp_abs_mul {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (A : ℝ) :
    Integrable (fun ω => Real.exp (A * |Q ω|)) ν := by
  let n : ℕ := Nat.floor |A| + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hAn : A ≤ (n : ℝ) := by
    refine (le_abs_self A).trans ?_
    exact (Nat.lt_floor_add_one |A|).le.trans (by simp [n])
  refine (hexp n hn_pos).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (hQ.norm.const_mul A)) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAn (abs_nonneg (Q ω)))

/-- `HasAllExpMoments ν Q` implies integrability of `exp (c * Q)` for every real `c`. -/
theorem HasAllExpMoments.integrable_exp_mul {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * Q ω)) ν := by
  refine (hexp.integrable_exp_abs_mul hQ |c|).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (hQ.const_mul c)) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  calc
    c * Q ω ≤ |c * Q ω| := le_abs_self _
    _ = |c| * |Q ω| := abs_mul c (Q ω)

/-- `HasAllExpMoments ν Q` implies integrability of `|Q| * exp (A * |Q|)` for every real `A`. -/
theorem HasAllExpMoments.integrable_abs_mul_exp_abs_mul {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (A : ℝ) :
    Integrable (fun ω => |Q ω| * Real.exp (A * |Q ω|)) ν := by
  refine (hexp.integrable_exp_abs_mul hQ (A + 1)).mono'
    (hQ.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hQ.norm.const_mul A))) ?_
  refine Eventually.of_forall fun ω => ?_
  have hnonneg : 0 ≤ |Q ω| * Real.exp (A * |Q ω|) :=
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnonneg]
  have hq : |Q ω| ≤ Real.exp |Q ω| := by
    linarith [Real.add_one_le_exp |Q ω|]
  calc
    |Q ω| * Real.exp (A * |Q ω|)
        ≤ Real.exp |Q ω| * Real.exp (A * |Q ω|) :=
          mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
    _ = Real.exp (|Q ω| + A * |Q ω|) := (Real.exp_add _ _).symm
    _ = Real.exp ((A + 1) * |Q ω|) := by ring_nf

/-- Global exponential moments on the composition-product `ρ ⊗ₘ J` imply conditional
exponential moments `HasAllExpMoments (J s) Q` for `ρ`-almost every trace `s`. -/
theorem ae_hasAllExpMoments_of_compProd {S Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω]
    {ρ : Measure S} [SFinite ρ] {J : Kernel S Ω} [IsSFiniteKernel J]
    {Q : Ω → ℝ} (hQ : Measurable Q)
    (hexp : HasAllExpMoments (ρ ⊗ₘ J) (fun p => Q p.2)) :
    ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Q := by
  have hall : ∀ n : ℕ, ∀ᵐ s ∂ρ, 0 < n →
      Integrable (fun ω => Real.exp ((n : ℝ) * |Q ω|)) (J s) := by
    intro n
    by_cases hn : 0 < n
    · have hm : Measurable (fun p : S × Ω => Real.exp ((n : ℝ) * |Q p.2|)) :=
        Real.measurable_exp.comp (((hQ.comp measurable_snd).abs).const_mul (n : ℝ))
      have hint := ((Measure.integrable_compProd_iff hm.aestronglyMeasurable).mp
        (hexp n hn)).1
      filter_upwards [hint] with s hs _
      exact hs
    · exact Eventually.of_forall fun _ h => (hn h).elim
  exact ae_all_iff.mpr hall

/-- Complex mass-tilt factor `exp (((b : ℂ) - z) * q / 2)` relative to base mass `b`. -/
def complexTiltWeight (b : ℝ) (z : ℂ) (q : ℝ) : ℂ :=
  Complex.exp (((b : ℂ) - z) * (q : ℂ) / 2)

/-- Real mass-tilt factor `exp ((b - μ) * q / 2)` relative to base mass `b`. -/
def realTiltWeight (b : ℝ) (μ : ℝ) (q : ℝ) : ℝ :=
  Real.exp ((b - μ) * q / 2)

@[simp]
theorem complexTiltWeight_ofReal (b μ q : ℝ) :
    complexTiltWeight b (μ : ℂ) q = (realTiltWeight b μ q : ℂ) := by
  unfold complexTiltWeight realTiltWeight
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem realTiltWeight_pos (b μ q : ℝ) : 0 < realTiltWeight b μ q :=
  Real.exp_pos _

theorem HasAllExpMoments.integrable_realTiltWeight {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (b μ : ℝ) :
    Integrable (fun ω => realTiltWeight b μ (Q ω)) ν := by
  have hrew : (fun ω => realTiltWeight b μ (Q ω)) =
      fun ω => Real.exp (((b - μ) / 2) * Q ω) := by
    ext ω
    unfold realTiltWeight
    ring_nf
  rw [hrew]
  exact hexp.integrable_exp_mul hQ ((b - μ) / 2)

theorem aestronglyMeasurable_complexTiltWeight {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hQ : AEStronglyMeasurable Q ν) (b : ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun ω => complexTiltWeight b z (Q ω)) ν := by
  have hQ_c : AEStronglyMeasurable (fun ω => (Q ω : ℂ)) ν :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hQ
  have hrew : (fun ω => complexTiltWeight b z (Q ω)) =
      fun ω => Complex.exp ((((b : ℂ) - z) / 2) * (Q ω : ℂ)) := by
    ext ω
    unfold complexTiltWeight
    ring_nf
  rw [hrew]
  exact Complex.continuous_exp.comp_aestronglyMeasurable
    (hQ_c.const_mul (((b : ℂ) - z) / 2))

theorem norm_complexTiltWeight (b : ℝ) (z : ℂ) (q : ℝ) :
    ‖complexTiltWeight b z q‖ = Real.exp ((b - z.re) * q / 2) := by
  unfold complexTiltWeight
  rw [Complex.norm_exp]
  congr 1
  have heq : ((b : ℂ) - z) * (q : ℂ) / 2 = ((b : ℂ) - z) * (((q / 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [heq]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  ring

theorem norm_complexTiltWeight_le_of_mem_ball (b : ℝ) (z₀ z : ℂ) (q : ℝ)
    (hz : z ∈ Metric.ball z₀ 1) :
    ‖complexTiltWeight b z q‖ ≤ Real.exp (((|b| + ‖z₀‖ + 1) / 2) * |q|) := by
  rw [norm_complexTiltWeight]
  apply Real.exp_le_exp.mpr
  have hdist : ‖z - z₀‖ < 1 := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hz
  have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
    calc
      ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖z₀‖ := by linarith
      _ = ‖z₀‖ + 1 := by ring
  have hre : |b - z.re| ≤ |b| + ‖z₀‖ + 1 := by
    linarith [abs_sub b z.re, Complex.abs_re_le_norm z, hz_norm]
  have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  calc
    (b - z.re) * q / 2 ≤ |(b - z.re) * q / 2| := le_abs_self _
    _ = (|b - z.re| / 2) * |q| := by
      rw [abs_div, abs_mul, h2, mul_div_right_comm]
    _ ≤ ((|b| + ‖z₀‖ + 1) / 2) * |q| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg q)
      linarith

theorem hasDerivAt_complexTiltWeight (b : ℝ) (q : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => complexTiltWeight b w q)
      (complexTiltWeight b z q * (-((q : ℂ) / 2))) z := by
  have hsub : HasDerivAt (fun w : ℂ => (b : ℂ) - w) (0 - 1 : ℂ) z :=
    (hasDerivAt_const z (b : ℂ)).sub (hasDerivAt_id z)
  have hlin : HasDerivAt (fun w : ℂ => ((b : ℂ) - w) * ((q : ℂ) / 2))
      ((0 - 1 : ℂ) * ((q : ℂ) / 2)) z :=
    hsub.mul_const ((q : ℂ) / 2)
  have hexp : HasDerivAt
      (Complex.exp ∘ fun w : ℂ => ((b : ℂ) - w) * ((q : ℂ) / 2))
      (Complex.exp (((b : ℂ) - z) * ((q : ℂ) / 2)) * ((0 - 1 : ℂ) * ((q : ℂ) / 2))) z :=
    (Complex.hasDerivAt_exp (((b : ℂ) - z) * ((q : ℂ) / 2))).comp z hlin
  have hfun : (Complex.exp ∘ fun w : ℂ => ((b : ℂ) - w) * ((q : ℂ) / 2)) =
      (fun w : ℂ => complexTiltWeight b w q) := by
    ext w
    simp [Function.comp, complexTiltWeight, mul_div_assoc]
  have hder :
      Complex.exp (((b : ℂ) - z) * ((q : ℂ) / 2)) * ((0 - 1 : ℂ) * ((q : ℂ) / 2)) =
        complexTiltWeight b z q * (-((q : ℂ) / 2)) := by
    simp [complexTiltWeight, mul_div_assoc]
  rwa [hfun, hder] at hexp

/-- Complex mass-tilted integral `∫ F(ω) * exp (((b : ℂ) - z) * Q(ω) / 2) ∂ν`. -/
def complexTiltIntegral {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Q : Ω → ℝ) (b : ℝ) (F : Ω → ℂ) (z : ℂ) : ℂ :=
  ∫ ω, F ω * complexTiltWeight b z (Q ω) ∂ν

/-- Real mass-tilted integral `∫ f(ω) * exp ((b - μ) * Q(ω) / 2) ∂ν`. -/
def realTiltIntegral {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Q : Ω → ℝ) (b : ℝ) (f : Ω → ℝ) (μ : ℝ) : ℝ :=
  ∫ ω, f ω * realTiltWeight b μ (Q ω) ∂ν

theorem complexTiltIntegral_ofReal {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Q : Ω → ℝ) (b : ℝ) (f : Ω → ℝ) (μ : ℝ) :
    complexTiltIntegral ν Q b (fun ω => (f ω : ℂ)) (μ : ℂ) =
      (realTiltIntegral ν Q b f μ : ℂ) := by
  unfold complexTiltIntegral realTiltIntegral
  simp_rw [complexTiltWeight_ofReal, ← Complex.ofReal_mul]
  exact integral_ofReal

theorem integrable_mul_complexTiltWeight {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (b : ℝ) {F : Ω → ℂ}
    (hF : AEStronglyMeasurable F ν) (hbound : ∃ M : ℝ, ∀ᵐ ω ∂ν, ‖F ω‖ ≤ M) (z : ℂ) :
    Integrable (fun ω => F ω * complexTiltWeight b z (Q ω)) ν := by
  rcases hbound with ⟨M, hM⟩
  let M' : ℝ := max M 0
  let R : ℝ := (|b| + ‖z‖ + 1) / 2
  have hw_meas := aestronglyMeasurable_complexTiltWeight hQ b z
  refine ((hexp.integrable_exp_abs_mul hQ R).const_mul M').mono' (hF.mul hw_meas) ?_
  filter_upwards [hM] with ω hω
  rw [norm_mul]
  exact mul_le_mul (hω.trans (le_max_left M 0))
    (norm_complexTiltWeight_le_of_mem_ball b z z (Q ω) (Metric.mem_ball_self zero_lt_one))
    (norm_nonneg _) (le_max_right M 0)

theorem integrable_mul_realTiltWeight {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (b : ℝ) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f ν) (hbound : ∃ M : ℝ, ∀ᵐ ω ∂ν, ‖f ω‖ ≤ M) (μ : ℝ) :
    Integrable (fun ω => f ω * realTiltWeight b μ (Q ω)) ν := by
  rcases hbound with ⟨M, hM⟩
  let M' : ℝ := max M 0
  have hw_int := hexp.integrable_realTiltWeight hQ b μ
  refine (hw_int.const_mul M').mono' (hf.mul hw_int.aestronglyMeasurable) ?_
  filter_upwards [hM] with ω hω
  rw [norm_mul, Real.norm_of_nonneg (realTiltWeight_pos b μ (Q ω)).le]
  exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left M 0)) (realTiltWeight_pos b μ (Q ω)).le

/-- Under exponential moment bounds `HasAllExpMoments ν Q`, the complex mass-tilted integral
`z ↦ ∫ F(ω) exp(((b - z) Q(ω)) / 2) ∂ν` is complex-differentiable everywhere on `ℂ`. -/
theorem differentiable_complexTiltIntegral {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (b : ℝ) {F : Ω → ℂ}
    (hF : AEStronglyMeasurable F ν) (hbound : ∃ M : ℝ, ∀ᵐ ω ∂ν, ‖F ω‖ ≤ M) :
    Differentiable ℂ (complexTiltIntegral ν Q b F) := by
  intro z₀
  rcases hbound with ⟨M, hM⟩
  let M' : ℝ := max M 0
  let R : ℝ := (|b| + ‖z₀‖ + 1) / 2
  let Φ : ℂ → Ω → ℂ := fun z ω => F ω * complexTiltWeight b z (Q ω)
  let Φ' : ℂ → Ω → ℂ := fun z ω =>
    F ω * (complexTiltWeight b z (Q ω) * (-((Q ω : ℂ) / 2)))
  let bound : Ω → ℝ := fun ω => M' * (|Q ω| * Real.exp (R * |Q ω|))
  have hQ_c : AEStronglyMeasurable (fun ω => (Q ω : ℂ)) ν :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hQ
  have hneg_half_Q : AEStronglyMeasurable (fun ω => -((Q ω : ℂ) / 2)) ν := by
    have hrew : (fun ω => -((Q ω : ℂ) / 2)) = fun ω => (-(1 / 2 : ℂ)) * (Q ω : ℂ) := by
      ext ω
      ring
    rw [hrew]
    exact hQ_c.const_mul (-(1 / 2 : ℂ))
  have hΦ_meas : ∀ z : ℂ, AEStronglyMeasurable (Φ z) ν := fun z =>
    hF.mul (aestronglyMeasurable_complexTiltWeight hQ b z)
  have hΦ'_meas : AEStronglyMeasurable (Φ' z₀) ν :=
    hF.mul ((aestronglyMeasurable_complexTiltWeight hQ b z₀).mul hneg_half_Q)
  have hΦ_int : Integrable (Φ z₀) ν :=
    integrable_mul_complexTiltWeight hexp hQ b hF ⟨M, hM⟩ z₀
  have hbound_int : Integrable bound ν :=
    (hexp.integrable_abs_mul_exp_abs_mul hQ R).const_mul M'
  have h_deriv_bound : ∀ᵐ ω ∂ν, ∀ z ∈ Metric.ball z₀ 1, ‖Φ' z ω‖ ≤ bound ω := by
    filter_upwards [hM] with ω hω z hz
    dsimp only [Φ', bound]
    rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real, RCLike.norm_ofNat,
      Real.norm_eq_abs]
    have hhalf : |Q ω| / 2 ≤ |Q ω| := half_le_self (abs_nonneg (Q ω))
    have hexp_le := norm_complexTiltWeight_le_of_mem_ball b z₀ z (Q ω) hz
    have h1 : ‖complexTiltWeight b z (Q ω)‖ * (|Q ω| / 2) ≤
        |Q ω| * Real.exp (R * |Q ω|) := by
      calc
        ‖complexTiltWeight b z (Q ω)‖ * (|Q ω| / 2)
            ≤ Real.exp (R * |Q ω|) * |Q ω| :=
              mul_le_mul hexp_le hhalf (div_nonneg (abs_nonneg _) two_pos.le) (Real.exp_pos _).le
        _ = |Q ω| * Real.exp (R * |Q ω|) := mul_comm _ _
    exact mul_le_mul (hω.trans (le_max_left M 0)) h1
      (mul_nonneg (norm_nonneg _) (div_nonneg (abs_nonneg _) two_pos.le))
      (le_max_right M 0)
  have h_diff : ∀ᵐ ω ∂ν, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (Φ · ω) (Φ' z ω) z :=
    Eventually.of_forall fun ω z _ =>
      (hasDerivAt_complexTiltWeight b (Q ω) z).const_mul (F ω)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall hΦ_meas) hΦ_int hΦ'_meas h_deriv_bound hbound_int h_diff
  exact hres.2.differentiableAt

/-- Under `HasAllExpMoments ν Q`, `complexTiltIntegral ν Q b F` is analytic on all of `ℂ`
(entire). -/
theorem analyticOnNhd_complexTiltIntegral {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (b : ℝ) {F : Ω → ℂ}
    (hF : AEStronglyMeasurable F ν) (hbound : ∃ M : ℝ, ∀ᵐ ω ∂ν, ‖F ω‖ ≤ M) :
    AnalyticOnNhd ℂ (complexTiltIntegral ν Q b F) Set.univ :=
  (differentiable_complexTiltIntegral hexp hQ b hF hbound).differentiableOn.analyticOnNhd
    isOpen_univ

theorem analyticAt_complexTiltIntegral {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (b : ℝ) {F : Ω → ℂ}
    (hF : AEStronglyMeasurable F ν) (hbound : ∃ M : ℝ, ∀ᵐ ω ∂ν, ‖F ω‖ ≤ M) (z : ℂ) :
    AnalyticAt ℂ (complexTiltIntegral ν Q b F) z :=
  (differentiable_complexTiltIntegral hexp hQ b hF hbound).analyticAt z

/-- Complex mass-tilted conditional numerator for an interior event `U : Set E`. -/
def complexEventNum {Ω E : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (X : Ω → E) (Q : Ω → ℝ) (b : ℝ) (U : Set E) (z : ℂ) : ℂ :=
  complexTiltIntegral ν Q b ((X ⁻¹' U).indicator (fun _ => (1 : ℂ))) z

/-- Complex mass-tilted conditional denominator (partition integral). -/
def complexTiltDenom {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Q : Ω → ℝ) (b : ℝ) (z : ℂ) : ℂ :=
  complexTiltIntegral ν Q b (fun _ => (1 : ℂ)) z

/-- Complex mass-tilted conditional ratio for an interior event `U : Set E`. -/
def complexCondRatio {Ω E : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (X : Ω → E) (Q : Ω → ℝ) (b : ℝ) (U : Set E) (z : ℂ) : ℂ :=
  complexEventNum ν X Q b U z / complexTiltDenom ν Q b z

/-- Real mass-tilted conditional numerator for an interior event `U : Set E`. -/
def realEventNum {Ω E : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (X : Ω → E) (Q : Ω → ℝ) (b : ℝ) (U : Set E) (μ : ℝ) : ℝ :=
  realTiltIntegral ν Q b ((X ⁻¹' U).indicator (fun _ => (1 : ℝ))) μ

/-- Real mass-tilted conditional denominator (partition integral). -/
def realTiltDenom {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Q : Ω → ℝ) (b : ℝ) (μ : ℝ) : ℝ :=
  realTiltIntegral ν Q b (fun _ => (1 : ℝ)) μ

/-- Real mass-tilted conditional ratio for an interior event `U : Set E`. -/
def realCondRatio {Ω E : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (X : Ω → E) (Q : Ω → ℝ) (b : ℝ) (U : Set E) (μ : ℝ) : ℝ :=
  realEventNum ν X Q b U μ / realTiltDenom ν Q b μ

theorem realEventNum_eq_setIntegral {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : Measure Ω) {X : Ω → E} (hX : Measurable X) (Q : Ω → ℝ) (b : ℝ)
    {U : Set E} (hU : MeasurableSet U) (μ : ℝ) :
    realEventNum ν X Q b U μ = ∫ ω in X ⁻¹' U, realTiltWeight b μ (Q ω) ∂ν := by
  unfold realEventNum realTiltIntegral
  have hrew : (fun ω => (X ⁻¹' U).indicator (fun _ => (1 : ℝ)) ω * realTiltWeight b μ (Q ω)) =
      (X ⁻¹' U).indicator (fun ω => realTiltWeight b μ (Q ω)) := by
    ext ω
    by_cases h : ω ∈ X ⁻¹' U <;> simp [h]
  rw [hrew, integral_indicator (hX hU)]

theorem realTiltDenom_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Q : Ω → ℝ) (b : ℝ) (μ : ℝ) :
    realTiltDenom ν Q b μ = ∫ ω, realTiltWeight b μ (Q ω) ∂ν := by
  unfold realTiltDenom realTiltIntegral
  simp

theorem complexEventNum_ofReal {Ω E : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (X : Ω → E) (Q : Ω → ℝ) (b : ℝ) (U : Set E) (μ : ℝ) :
    complexEventNum ν X Q b U (μ : ℂ) = (realEventNum ν X Q b U μ : ℂ) := by
  unfold complexEventNum realEventNum
  have hind : ((X ⁻¹' U).indicator (fun _ => (1 : ℂ))) =
      fun ω => (((X ⁻¹' U).indicator (fun _ => (1 : ℝ)) ω : ℝ) : ℂ) := by
    ext ω
    by_cases h : ω ∈ X ⁻¹' U <;> simp [h]
  rw [hind, complexTiltIntegral_ofReal]

theorem complexTiltDenom_ofReal {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Q : Ω → ℝ) (b : ℝ) (μ : ℝ) :
    complexTiltDenom ν Q b (μ : ℂ) = (realTiltDenom ν Q b μ : ℂ) := by
  unfold complexTiltDenom realTiltDenom
  simpa using complexTiltIntegral_ofReal ν Q b (fun _ => (1 : ℝ)) μ

theorem complexCondRatio_ofReal {Ω E : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (X : Ω → E) (Q : Ω → ℝ) (b : ℝ) (U : Set E) (μ : ℝ) :
    complexCondRatio ν X Q b U (μ : ℂ) = (realCondRatio ν X Q b U μ : ℂ) := by
  unfold complexCondRatio realCondRatio
  rw [complexEventNum_ofReal, complexTiltDenom_ofReal, Complex.ofReal_div]

theorem analyticOnNhd_complexEventNum {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {ν : Measure Ω} {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ}
    (hexp : HasAllExpMoments ν Q) (hQ : AEStronglyMeasurable Q ν) (b : ℝ)
    {U : Set E} (hU : MeasurableSet U) :
    AnalyticOnNhd ℂ (complexEventNum ν X Q b U) Set.univ := by
  apply analyticOnNhd_complexTiltIntegral hexp hQ b
  · exact (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (1 : ℂ)) ν).indicator
      (hX hU)
  · refine ⟨1, Eventually.of_forall fun ω => ?_⟩
    by_cases h : ω ∈ X ⁻¹' U <;> simp [h]

theorem analyticOnNhd_complexTiltDenom {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (b : ℝ) :
    AnalyticOnNhd ℂ (complexTiltDenom ν Q b) Set.univ :=
  analyticOnNhd_complexTiltIntegral hexp hQ b
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (1 : ℂ)) ν)
    ⟨1, Eventually.of_forall fun _ => by simp⟩

/-- For any nonzero measure `ν` (in particular any probability measure) with exponential
moments of `Q`, the real mass-tilted denominator is strictly positive at every real mass `μ`. -/
theorem realTiltDenom_pos {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [NeZero ν] {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (b : ℝ) (μ : ℝ) :
    0 < realTiltDenom ν Q b μ := by
  rw [realTiltDenom_eq_integral]
  exact integral_exp_pos (hexp.integrable_realTiltWeight hQ b μ)

theorem complexTiltDenom_ofReal_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [NeZero ν] {Q : Ω → ℝ} (hexp : HasAllExpMoments ν Q)
    (hQ : AEStronglyMeasurable Q ν) (b : ℝ) (μ : ℝ) :
    complexTiltDenom ν Q b (μ : ℂ) ≠ 0 := by
  rw [complexTiltDenom_ofReal]
  exact Complex.ofReal_ne_zero.mpr (realTiltDenom_pos hexp hQ b μ).ne'

/-- Analyticity of the complex conditional ratio at any complex point `z` where the
entire partition denominator is nonzero. -/
theorem analyticAt_complexCondRatio_of_ne_zero {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {ν : Measure Ω} {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ}
    (hexp : HasAllExpMoments ν Q) (hQ : AEStronglyMeasurable Q ν) (b : ℝ)
    {U : Set E} (hU : MeasurableSet U) {z : ℂ} (hz : complexTiltDenom ν Q b z ≠ 0) :
    AnalyticAt ℂ (complexCondRatio ν X Q b U) z :=
  ((analyticOnNhd_complexEventNum hX hexp hQ b hU) z (mem_univ z)).div
    ((analyticOnNhd_complexTiltDenom hexp hQ b) z (mem_univ z)) hz

/-- Analyticity of the complex conditional ratio at every point `(μ : ℂ)` of the real axis. -/
theorem analyticAt_complexCondRatio_ofReal {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {ν : Measure Ω} [NeZero ν] {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ}
    (hexp : HasAllExpMoments ν Q) (hQ : AEStronglyMeasurable Q ν) (b : ℝ)
    {U : Set E} (hU : MeasurableSet U) (μ : ℝ) :
    AnalyticAt ℂ (complexCondRatio ν X Q b U) (μ : ℂ) :=
  analyticAt_complexCondRatio_of_ne_zero hX hexp hQ b hU
    (complexTiltDenom_ofReal_ne_zero hexp hQ b μ)

/-- The nonvanishing set of `complexTiltDenom` is an open neighborhood of the real axis `ℝ ⊂ ℂ`
on which `complexCondRatio` is analytic. -/
theorem isOpen_and_analyticOnNhd_complexCondRatio {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {ν : Measure Ω} [NeZero ν] {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ}
    (hexp : HasAllExpMoments ν Q) (hQ : AEStronglyMeasurable Q ν) (b : ℝ)
    {U : Set E} (hU : MeasurableSet U) :
    let W := {z : ℂ | complexTiltDenom ν Q b z ≠ 0}
    IsOpen W ∧ Set.range Complex.ofReal ⊆ W ∧
      AnalyticOnNhd ℂ (complexCondRatio ν X Q b U) W := by
  intro W
  have hcont : Continuous (complexTiltDenom ν Q b) :=
    (differentiable_complexTiltIntegral hexp hQ b
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (1 : ℂ)) ν)
      ⟨1, Eventually.of_forall fun _ => by simp⟩).continuous
  refine ⟨isOpen_compl_singleton.preimage hcont, ?_, ?_⟩
  · rintro _ ⟨μ, rfl⟩
    exact complexTiltDenom_ofReal_ne_zero hexp hQ b μ
  · intro z hz
    exact analyticAt_complexCondRatio_of_ne_zero hX hexp hQ b hU hz

/-- Common-trace-space analyticity of conditional mass-tilt numerators, denominators, and ratios,
indexed by any family of measurable interior events `U : ι → Set E`:
for `ρ`-almost every trace `s`, `complexTiltDenom (J s) Q b` is entire and strictly positive on `ℝ`,
and for every `i : ι`, `complexEventNum (J s) X Q b (U i)` is entire while
`complexCondRatio (J s) X Q b (U i)` is analytic on a common open neighborhood of `ℝ ⊂ ℂ`
and restricts on `ℝ` to `realCondRatio (J s) X Q b (U i)`. -/
theorem ae_analytic_complexCondRatio
    {S Ω E ι : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace E]
    (ρ : Measure S) (J : Kernel S Ω) [IsMarkovKernel J]
    {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ} (hQ : Measurable Q)
    (b : ℝ) {U : ι → Set E} (hU : ∀ i, MeasurableSet (U i))
    (hexp : ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Q) :
    ∀ᵐ s ∂ρ,
      AnalyticOnNhd ℂ (complexTiltDenom (J s) Q b) Set.univ ∧
      (∀ μ : ℝ, 0 < realTiltDenom (J s) Q b μ) ∧
      IsOpen {z : ℂ | complexTiltDenom (J s) Q b z ≠ 0} ∧
      Set.range Complex.ofReal ⊆ {z : ℂ | complexTiltDenom (J s) Q b z ≠ 0} ∧
      ∀ i : ι,
        AnalyticOnNhd ℂ (complexEventNum (J s) X Q b (U i)) Set.univ ∧
        AnalyticOnNhd ℂ (complexCondRatio (J s) X Q b (U i))
          {z : ℂ | complexTiltDenom (J s) Q b z ≠ 0} ∧
        (∀ μ : ℝ, AnalyticAt ℂ (complexCondRatio (J s) X Q b (U i)) (μ : ℂ) ∧
          complexCondRatio (J s) X Q b (U i) (μ : ℂ) =
            (realCondRatio (J s) X Q b (U i) μ : ℂ)) := by
  filter_upwards [hexp] with s hs
  have hcont : Continuous (complexTiltDenom (J s) Q b) :=
    (differentiable_complexTiltIntegral hs hQ.aestronglyMeasurable b
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (1 : ℂ)) (J s))
      ⟨1, Eventually.of_forall fun _ => by simp⟩).continuous
  refine ⟨analyticOnNhd_complexTiltDenom hs hQ.aestronglyMeasurable b,
    fun μ => realTiltDenom_pos hs hQ.aestronglyMeasurable b μ,
    isOpen_compl_singleton.preimage hcont, ?_, ?_⟩
  · rintro _ ⟨μ, rfl⟩
    exact complexTiltDenom_ofReal_ne_zero hs hQ.aestronglyMeasurable b μ
  · intro i
    refine ⟨analyticOnNhd_complexEventNum hX hs hQ.aestronglyMeasurable b (hU i),
      fun z hz => analyticAt_complexCondRatio_of_ne_zero hX hs hQ.aestronglyMeasurable b (hU i) hz,
      fun μ => ⟨analyticAt_complexCondRatio_ofReal hX hs hQ.aestronglyMeasurable b (hU i) μ,
        complexCondRatio_ofReal (J s) X Q b (U i) μ⟩⟩

end ExpMomentsAndAnalyticity

section TiltedMeasuresAndDisintegration

/-- Unnormalized mass-tilted measure `dM_μ = exp ((b - μ) Q / 2) dM`. -/
def tiltedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) (Q : Ω → ℝ) (b μ : ℝ) : Measure Ω :=
  M.withDensity (fun ω => ENNReal.ofReal (realTiltWeight b μ (Q ω)))

/-- Normalized mass-tilted probability measure `(∫ exp ((b - μ) Q / 2) dM)⁻¹ • tiltedMeasure`. -/
def normalizedTiltedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) (Q : Ω → ℝ) (b μ : ℝ) : Measure Ω :=
  (ENNReal.ofReal (realTiltDenom M Q b μ))⁻¹ • tiltedMeasure M Q b μ

theorem tiltedMeasure_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) (Q : Ω → ℝ) (b μ : ℝ) :
    tiltedMeasure M Q b μ ≪ M :=
  withDensity_absolutelyContinuous M _

theorem absolutelyContinuous_tiltedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) {Q : Ω → ℝ} (hQ : Measurable Q) (b μ : ℝ) :
    M ≪ tiltedMeasure M Q b μ := by
  have hw : Measurable (fun ω => ENNReal.ofReal (realTiltWeight b μ (Q ω))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (((hQ.const_mul (b - μ)).div_const (2 : ℝ))))
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_
  rw [tiltedMeasure, withDensity_apply _ hs, lintegral_eq_zero_iff hw] at hzero
  have hsupp : ∀ ω, ENNReal.ofReal (realTiltWeight b μ (Q ω)) ≠ 0 := fun ω =>
    (ENNReal.ofReal_pos.mpr (realTiltWeight_pos b μ (Q ω))).ne'
  rw [Filter.EventuallyEq, ae_restrict_iff' hs] at hzero
  have hempty : ∀ᵐ ω ∂M, ω ∉ s := by
    filter_upwards [hzero] with ω hω hmem
    exact hsupp ω (hω hmem)
  rw [ae_iff] at hempty
  simpa using hempty

theorem normalizedTiltedMeasure_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) (Q : Ω → ℝ) (b μ : ℝ) :
    normalizedTiltedMeasure M Q b μ ≪ M := by
  refine (Measure.AbsolutelyContinuous.mk fun s _ hs => ?_).trans
    (tiltedMeasure_absolutelyContinuous M Q b μ)
  rw [normalizedTiltedMeasure, smul_apply, hs, smul_zero]

theorem absolutelyContinuous_normalizedTiltedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {M : Measure Ω} [NeZero M] {Q : Ω → ℝ} (_hexp : HasAllExpMoments M Q)
    (hQ : Measurable Q) (b μ : ℝ) :
    M ≪ normalizedTiltedMeasure M Q b μ := by
  have hc_ne_zero : (ENNReal.ofReal (realTiltDenom M Q b μ))⁻¹ ≠ 0 := by
    simp [ENNReal.inv_eq_zero]
  refine (absolutelyContinuous_tiltedMeasure M hQ b μ).trans
    (Measure.AbsolutelyContinuous.mk fun s _ hzero => ?_)
  rw [normalizedTiltedMeasure, smul_apply, smul_eq_mul, mul_eq_zero] at hzero
  exact hzero.resolve_left hc_ne_zero

theorem isProbabilityMeasure_normalizedTiltedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {M : Measure Ω} [NeZero M] {Q : Ω → ℝ} (hexp : HasAllExpMoments M Q)
    (hQ : Measurable Q) (b μ : ℝ) :
    IsProbabilityMeasure (normalizedTiltedMeasure M Q b μ) := by
  refine ⟨?_⟩
  unfold normalizedTiltedMeasure tiltedMeasure
  have hint : Integrable (fun ω => realTiltWeight b μ (Q ω)) M :=
    hexp.integrable_realTiltWeight hQ.aestronglyMeasurable b μ
  have hpos : 0 < realTiltDenom M Q b μ :=
    realTiltDenom_pos hexp hQ.aestronglyMeasurable b μ
  rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω => (realTiltWeight_pos b μ (Q ω)).le),
    ← realTiltDenom_eq_integral]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Expectation ratio formula for `normalizedTiltedMeasure`:
`∫ f ∂M_μ = (∫ f(ω) exp((b - μ) Q(ω) / 2) ∂M) / (∫ exp((b - μ) Q(ω) / 2) ∂M)`. -/
theorem integral_normalizedTiltedMeasure {Ω : Type*} [MeasurableSpace Ω]
    {M : Measure Ω} [NeZero M] {Q : Ω → ℝ} (hexp : HasAllExpMoments M Q)
    (hQ : Measurable Q) (b μ : ℝ) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(normalizedTiltedMeasure M Q b μ) =
      realTiltIntegral M Q b f μ / realTiltDenom M Q b μ := by
  unfold normalizedTiltedMeasure tiltedMeasure realTiltIntegral
  have hw : Measurable (fun ω => ENNReal.ofReal (realTiltWeight b μ (Q ω))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (((hQ.const_mul (b - μ)).div_const (2 : ℝ))))
  have hpos : 0 < realTiltDenom M Q b μ :=
    realTiltDenom_pos hexp hQ.aestronglyMeasurable b μ
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpos.le,
    integral_withDensity_eq_integral_toReal_smul hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (realTiltWeight_pos b μ (Q ω)).le, mul_comm]

/-- Persistence of transport absolute continuity across all real masses:
if `((normalizedTiltedMeasure M Q b μ₀).map X).map g ≪ (normalizedTiltedMeasure M' Q' b μ₀).map X'`
holds at one mass `μ₀`, then it holds at every real mass `μ`. -/
theorem transport_normalizedTiltedMeasure_absolutelyContinuous
    {Ω Ω' E E' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [MeasurableSpace E']
    {M : Measure Ω} [NeZero M] {M' : Measure Ω'} [NeZero M']
    {Q : Ω → ℝ} (hQ : Measurable Q) (hexp : HasAllExpMoments M Q)
    {Q' : Ω' → ℝ} (hQ' : Measurable Q') (hexp' : HasAllExpMoments M' Q')
    {X : Ω → E} (hX : Measurable X) {X' : Ω' → E'} (hX' : Measurable X')
    {g : E → E'} (hg : Measurable g) (b μ₀ μ : ℝ)
    (hbase : ((normalizedTiltedMeasure M Q b μ₀).map X).map g ≪
      (normalizedTiltedMeasure M' Q' b μ₀).map X') :
    ((normalizedTiltedMeasure M Q b μ).map X).map g ≪
      (normalizedTiltedMeasure M' Q' b μ).map X' := by
  have hac₁ : normalizedTiltedMeasure M Q b μ ≪ normalizedTiltedMeasure M Q b μ₀ :=
    (normalizedTiltedMeasure_absolutelyContinuous M Q b μ).trans
      (absolutelyContinuous_normalizedTiltedMeasure hexp hQ b μ₀)
  have hac₂ : normalizedTiltedMeasure M' Q' b μ₀ ≪ normalizedTiltedMeasure M' Q' b μ :=
    (normalizedTiltedMeasure_absolutelyContinuous M' Q' b μ₀).trans
      (absolutelyContinuous_normalizedTiltedMeasure hexp' hQ' b μ)
  exact ((hac₁.map hX).map hg).trans (hbase.trans (hac₂.map hX'))

/-- Disintegration representation: if a Markov kernel `K : Kernel S E` disintegrates the
`(S, E)`-marginal of the mass-tilted joint law `ρ ⊗ₘ J` (up to any nonzero finite normalizing
factor `c`), then the tilted trace marginal `ρ_μ` is mutually absolutely continuous with `ρ`,
and `(K s).real U` is represented `ρ`-almost everywhere by `realCondRatio (J s) X Q b U μ`. -/
theorem ae_realCondRatio_of_compProd_tilted {S Ω E : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace E]
    {ρ ρ_μ : Measure S} [SigmaFinite ρ] [SFinite ρ_μ]
    {J : Kernel S Ω} [IsMarkovKernel J]
    {K : Kernel S E} [IsMarkovKernel K]
    {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ} (hQ : Measurable Q)
    (b μ : ℝ) (hexp : ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Q)
    {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤)
    (hdisint : ρ_μ ⊗ₘ K =
      c • ((tiltedMeasure (ρ ⊗ₘ J) (fun p => Q p.2) b μ).map (Prod.map id X))) :
    (ρ_μ ≪ ρ ∧ ρ ≪ ρ_μ) ∧
      ∀ U : Set E, MeasurableSet U →
        ∀ᵐ s ∂ρ, (K s).real U = realCondRatio (J s) X Q b U μ := by
  let w : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (realTiltWeight b μ (Q ω))
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (((hQ.const_mul (b - μ)).div_const (2 : ℝ))))
  have hwd_meas : Measurable (Function.uncurry fun (_ : S) ω => w ω) :=
    hw_meas.comp measurable_snd
  let Z : S → ℝ≥0∞ := fun s => ∫⁻ ω, w ω ∂(J s)
  have hZ_meas : Measurable Z := by
    have hZ_eq_fun : Z = fun s => Kernel.withDensity J (fun _ ω => w ω) s Set.univ := by
      ext s
      rw [Kernel.withDensity_apply' J hwd_meas s Set.univ, Measure.restrict_univ]
    rw [hZ_eq_fun]
    exact (Kernel.withDensity J (fun _ ω => w ω)).measurable_coe MeasurableSet.univ
  have hmap_meas : Measurable (Prod.map (id : S → S) X) := measurable_id.prodMap hX
  have hrect : ∀ (B : Set S) (U : Set E), MeasurableSet B → MeasurableSet U →
      (ρ_μ ⊗ₘ K) (B ×ˢ U) = c * ∫⁻ s in B, (∫⁻ ω in X ⁻¹' U, w ω ∂(J s)) ∂ρ := by
    intro B U hB hU
    rw [hdisint, smul_apply, smul_eq_mul, Measure.map_apply hmap_meas (hB.prod hU)]
    congr 1
    have hpre : Prod.map (id : S → S) X ⁻¹' (B ×ˢ U) = B ×ˢ (X ⁻¹' U) := by
      ext ⟨s, ω⟩
      simp
    have hcomp_meas :
        Measurable (fun p : S × Ω => ENNReal.ofReal (realTiltWeight b μ (Q p.2))) :=
      hw_meas.comp measurable_snd
    rw [hpre, tiltedMeasure, withDensity_apply _ (hB.prod (hX hU)),
      Measure.setLIntegral_compProd hcomp_meas hB (hX hU)]
  have hρ_μ_eq : ρ_μ = ρ.withDensity (fun s => c * Z s) := by
    ext B hB
    have huniv := hrect B Set.univ hB MeasurableSet.univ
    rw [Measure.compProd_apply_prod hB MeasurableSet.univ] at huniv
    simp only [measure_univ, lintegral_const, Measure.restrict_apply_univ, one_mul,
      Set.preimage_univ, Measure.restrict_univ] at huniv
    rw [withDensity_apply _ hB, lintegral_const_mul c hZ_meas]
    exact huniv
  have hZ_ae : ∀ᵐ s ∂ρ, Z s = ENNReal.ofReal (realTiltDenom (J s) Q b μ) ∧
      0 < realTiltDenom (J s) Q b μ := by
    filter_upwards [hexp] with s hs
    have hint := hs.integrable_realTiltWeight hQ.aestronglyMeasurable b μ
    refine ⟨?_, realTiltDenom_pos hs hQ.aestronglyMeasurable b μ⟩
    dsimp only [Z, w]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω => (realTiltWeight_pos b μ (Q ω)).le),
      ← realTiltDenom_eq_integral]
  constructor
  · constructor
    · rw [hρ_μ_eq]
      exact withDensity_absolutelyContinuous ρ _
    · rw [hρ_μ_eq]
      refine Measure.AbsolutelyContinuous.mk fun B hB hzero => ?_
      rw [withDensity_apply _ hB, lintegral_eq_zero_iff (hZ_meas.const_mul c)] at hzero
      rw [Filter.EventuallyEq, ae_restrict_iff' hB] at hzero
      have hnot : ∀ᵐ s ∂ρ, s ∉ B := by
        filter_upwards [hzero, hZ_ae] with s hs0 ⟨hZ_eq, hZ_pos⟩ hsB
        have hcz : c * Z s = 0 := hs0 hsB
        rcases mul_eq_zero.mp hcz with rfl | hZs
        · exact hc₀ rfl
        · rw [hZ_eq] at hZs
          exact (ENNReal.ofReal_pos.mpr hZ_pos).ne' hZs
      rw [ae_iff] at hnot
      simpa using hnot
  · intro U hU
    let N : S → ℝ≥0∞ := fun s => ∫⁻ ω in X ⁻¹' U, w ω ∂(J s)
    have hN_meas : Measurable N := by
      have hN_eq_fun : N = fun s => Kernel.withDensity J (fun _ ω => w ω) s (X ⁻¹' U) := by
        ext s
        rw [Kernel.withDensity_apply' J hwd_meas s (X ⁻¹' U)]
      rw [hN_eq_fun]
      exact (Kernel.withDensity J (fun _ ω => w ω)).measurable_coe (hX hU)
    have hlhs_eq : ∀ B : Set S, MeasurableSet B → ρ B < ⊤ →
        ∫⁻ s in B, (c * Z s) * K s U ∂ρ = ∫⁻ s in B, c * N s ∂ρ := by
      intro B hB _
      have h1 := hrect B U hB hU
      rw [Measure.compProd_apply_prod hB hU, hρ_μ_eq,
        setLIntegral_withDensity_eq_setLIntegral_mul ρ
          (hZ_meas.const_mul c) (K.measurable_coe hU) hB] at h1
      change ∫⁻ s in B, (c * Z s) * K s U ∂ρ = c * ∫⁻ s in B, N s ∂ρ at h1
      rw [h1, lintegral_const_mul c hN_meas]
    have hae_enn : (fun s => (c * Z s) * K s U) =ᵐ[ρ] (fun s => c * N s) :=
      ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        ((hZ_meas.const_mul c).mul (K.measurable_coe hU))
        (hN_meas.const_mul c) hlhs_eq
    filter_upwards [hae_enn, hexp, hZ_ae] with s hseq hs_exp ⟨hZ_eq, hZ_pos⟩
    have hcancel_c : Z s * K s U = N s := by
      rw [mul_assoc] at hseq
      exact (ENNReal.mul_right_inj hc₀ hc_top).mp hseq
    have hint := hs_exp.integrable_realTiltWeight hQ.aestronglyMeasurable b μ
    have hN_eq : N s = ENNReal.ofReal (realEventNum (J s) X Q b U μ) := by
      dsimp only [N, w]
      rw [realEventNum_eq_setIntegral (J s) hX Q b hU μ,
        ofReal_integral_eq_lintegral_ofReal hint.integrableOn
          (Eventually.of_forall fun ω => (realTiltWeight_pos b μ (Q ω)).le)]
    rw [hZ_eq, hN_eq] at hcancel_c
    have htoReal := congrArg ENNReal.toReal hcancel_c
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hZ_pos.le,
      ENNReal.toReal_ofReal (by
        rw [realEventNum_eq_setIntegral (J s) hX Q b hU μ]
        exact setIntegral_nonneg (hX hU) fun ω _ => (realTiltWeight_pos b μ (Q ω)).le)] at htoReal
    change realTiltDenom (J s) Q b μ * (K s).real U = realEventNum (J s) X Q b U μ at htoReal
    unfold realCondRatio
    exact (eq_div_iff hZ_pos.ne').mpr (by linarith)

/-- Partition function `s ↦ ∫⁻ exp((b - μ) Q / 2) ∂(J s)` in `ℝ≥0∞` for `tiltedJointKernel`. -/
def tiltPartitionLIntegral {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (J : Kernel S Ω) [IsSFiniteKernel J] (Q : Ω → ℝ) (b μ : ℝ) (s : S) : ℝ≥0∞ :=
  Kernel.withDensity J
    (fun _ ω => ENNReal.ofReal (realTiltWeight b μ (Q ω))) s Set.univ

theorem measurable_tiltPartitionLIntegral {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (J : Kernel S Ω) [IsSFiniteKernel J] (Q : Ω → ℝ) (b μ : ℝ) :
    Measurable (tiltPartitionLIntegral J Q b μ) :=
  (Kernel.withDensity J
    (fun _ ω => ENNReal.ofReal (realTiltWeight b μ (Q ω)))).measurable_coe MeasurableSet.univ

/-- Set of traces `s` where `tiltPartitionLIntegral J Q b μ s` is finite and nonzero. -/
def tiltGoodTraces {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (J : Kernel S Ω) [IsSFiniteKernel J] (Q : Ω → ℝ) (b μ : ℝ) : Set S :=
  {s | tiltPartitionLIntegral J Q b μ s ≠ 0 ∧ tiltPartitionLIntegral J Q b μ s ≠ ⊤}

theorem measurableSet_tiltGoodTraces {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (J : Kernel S Ω) [IsSFiniteKernel J] (Q : Ω → ℝ) (b μ : ℝ) :
    MeasurableSet (tiltGoodTraces J Q b μ) := by
  have hZ := measurable_tiltPartitionLIntegral J Q b μ
  exact (hZ (measurableSet_singleton 0).compl).inter (hZ (measurableSet_singleton ⊤).compl)

/-- Explicit mass-tilted joint Markov kernel on `Ω` constructed from `J : Kernel S Ω`.
On traces `s` where `0 < ∫⁻ exp((b - μ) Q / 2) ∂(J s) < ⊤` (which holds whenever
`HasAllExpMoments (J s) Q`), it normalizes the tilted measure; elsewhere it falls back to `J`. -/
def tiltedJointKernel {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (J : Kernel S Ω) [IsMarkovKernel J] {Q : Ω → ℝ} (_hQ : Measurable Q) (b μ : ℝ) :
    Kernel S Ω :=
  Kernel.piecewise (measurableSet_tiltGoodTraces J Q b μ)
    (Kernel.withDensity J (fun s ω =>
      (tiltPartitionLIntegral J Q b μ s)⁻¹ * ENNReal.ofReal (realTiltWeight b μ (Q ω))))
    J

instance isMarkovKernel_tiltedJointKernel {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (J : Kernel S Ω) [IsMarkovKernel J] {Q : Ω → ℝ} (hQ : Measurable Q) (b μ : ℝ) :
    IsMarkovKernel (tiltedJointKernel J hQ b μ) := by
  refine ⟨fun s => ⟨?_⟩⟩
  unfold tiltedJointKernel
  rw [Kernel.piecewise_apply']
  split_ifs with hs
  · have hw : Measurable (fun ω => ENNReal.ofReal (realTiltWeight b μ (Q ω))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (((hQ.const_mul (b - μ)).div_const (2 : ℝ))))
    have hZ := measurable_tiltPartitionLIntegral J Q b μ
    have hf : Measurable (Function.uncurry fun s' ω =>
        (tiltPartitionLIntegral J Q b μ s')⁻¹ * ENNReal.ofReal (realTiltWeight b μ (Q ω))) :=
      ((hZ.comp measurable_fst).inv).mul (hw.comp measurable_snd)
    have hwd : Measurable (Function.uncurry fun (_ : S) ω =>
        ENNReal.ofReal (realTiltWeight b μ (Q ω))) :=
      hw.comp measurable_snd
    rw [Kernel.withDensity_apply' J hf s Set.univ, Measure.restrict_univ,
      lintegral_const_mul _ hw]
    have hZ_eq : (∫⁻ ω, ENNReal.ofReal (realTiltWeight b μ (Q ω)) ∂(J s)) =
        tiltPartitionLIntegral J Q b μ s := by
      unfold tiltPartitionLIntegral
      rw [Kernel.withDensity_apply' J hwd s Set.univ, Measure.restrict_univ]
    rw [hZ_eq]
    exact ENNReal.inv_mul_cancel hs.1 hs.2
  · exact measure_univ

/-- Explicit mass-tilted interior Markov kernel `Kernel S E` obtained by pushing forward
`tiltedJointKernel J hQ b μ` along `X : Ω → E`. -/
def tiltedKernel {S Ω E : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace E]
    (J : Kernel S Ω) [IsMarkovKernel J] {X : Ω → E} (_hX : Measurable X)
    {Q : Ω → ℝ} (hQ : Measurable Q) (b μ : ℝ) : Kernel S E :=
  (tiltedJointKernel J hQ b μ).map X

theorem isMarkovKernel_tiltedKernel {S Ω E : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace E]
    (J : Kernel S Ω) [IsMarkovKernel J] {X : Ω → E} (hX : Measurable X)
    {Q : Ω → ℝ} (hQ : Measurable Q) (b μ : ℝ) :
    IsMarkovKernel (tiltedKernel J hX hQ b μ) :=
  Kernel.IsMarkovKernel.map (tiltedJointKernel J hQ b μ) hX

/-- Pointwise representation: at every trace `s` where `HasAllExpMoments (J s) Q`
holds, `tiltedKernel` evaluates on every measurable interior event `U` to `realCondRatio`,
for all real masses `μ` simultaneously (with no `μ`-dependent null set). -/
theorem tiltedKernel_real_apply {S Ω E : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace E]
    (J : Kernel S Ω) [IsMarkovKernel J] {X : Ω → E} (hX : Measurable X)
    {Q : Ω → ℝ} (hQ : Measurable Q) (b μ : ℝ) {s : S}
    (hexp : HasAllExpMoments (J s) Q) {U : Set E} (hU : MeasurableSet U) :
    (tiltedKernel J hX hQ b μ s).real U = realCondRatio (J s) X Q b U μ := by
  unfold tiltedKernel
  rw [Measure.real, Kernel.map_apply' _ hX s hU]
  unfold tiltedJointKernel
  have hw : Measurable (fun ω => ENNReal.ofReal (realTiltWeight b μ (Q ω))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (((hQ.const_mul (b - μ)).div_const (2 : ℝ))))
  have hZ := measurable_tiltPartitionLIntegral J Q b μ
  have hf : Measurable (Function.uncurry fun s' ω =>
      (tiltPartitionLIntegral J Q b μ s')⁻¹ * ENNReal.ofReal (realTiltWeight b μ (Q ω))) :=
    ((hZ.comp measurable_fst).inv).mul (hw.comp measurable_snd)
  have hwd : Measurable (Function.uncurry fun (_ : S) ω =>
      ENNReal.ofReal (realTiltWeight b μ (Q ω))) :=
    hw.comp measurable_snd
  have hint := hexp.integrable_realTiltWeight hQ.aestronglyMeasurable b μ
  have hpos : 0 < realTiltDenom (J s) Q b μ :=
    realTiltDenom_pos hexp hQ.aestronglyMeasurable b μ
  have hZs : tiltPartitionLIntegral J Q b μ s = ENNReal.ofReal (realTiltDenom (J s) Q b μ) := by
    unfold tiltPartitionLIntegral
    rw [Kernel.withDensity_apply' J hwd s Set.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω => (realTiltWeight_pos b μ (Q ω)).le),
      ← realTiltDenom_eq_integral]
  have hgood : s ∈ tiltGoodTraces J Q b μ := by
    show tiltPartitionLIntegral J Q b μ s ≠ 0 ∧ tiltPartitionLIntegral J Q b μ s ≠ ⊤
    rw [hZs]
    exact ⟨(ENNReal.ofReal_pos.mpr hpos).ne', ENNReal.ofReal_ne_top⟩
  rw [Kernel.piecewise_apply']
  split_ifs with h_if
  · rw [Kernel.withDensity_apply' J hf s (X ⁻¹' U),
      lintegral_const_mul _ hw, hZs,
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (Eventually.of_forall fun ω => (realTiltWeight_pos b μ (Q ω)).le),
      ← realEventNum_eq_setIntegral (J s) hX Q b hU μ,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
      ENNReal.toReal_ofReal (by
        rw [realEventNum_eq_setIntegral (J s) hX Q b hU μ]
        exact setIntegral_nonneg (hX hU) fun ω _ => (realTiltWeight_pos b μ (Q ω)).le)]
    unfold realCondRatio
    ring
  · exact (h_if hgood).elim

end TiltedMeasuresAndDisintegration

section MassContinuationAndEquivariance

theorem frequently_ne_of_forall_ne {α : Type*} {u : ℕ → α} {a : α}
    (h : ∀ k, u k ≠ a) : ∃ᶠ k in atTop, u k ≠ a :=
  (Eventually.of_forall h).frequently

theorem frequently_ne_of_injective {α : Type*} {u : ℕ → α} (hinj : Function.Injective u)
    (a : α) : ∃ᶠ k in atTop, u k ≠ a := by
  suffices ∀ᶠ k in atTop, u k ≠ a from this.frequently
  by_cases hex : ∃ k₀, u k₀ = a
  · rcases hex with ⟨k₀, rfl⟩
    refine eventually_atTop.mpr ⟨k₀ + 1, fun k hk h_eq => ?_⟩
    have := hinj h_eq
    omega
  · exact Eventually.of_forall fun k hk => hex ⟨k, hk⟩

/-- If a real sequence `μ_seq` tends to `μ_lim`, frequently differs from `μ_lim`, and
satisfies `P (μ_seq k : ℂ)` at every index `k`, then `P` holds frequently in the punctured
complex neighborhood filter `𝓝[≠] (μ_lim : ℂ)`. -/
theorem frequently_nhdsNE_ofReal_of_tendsto {μ_seq : ℕ → ℝ} {μ_lim : ℝ}
    (hlim : Tendsto μ_seq atTop (𝓝 μ_lim))
    (hne : ∃ᶠ k in atTop, μ_seq k ≠ μ_lim)
    {P : ℂ → Prop} (hP : ∀ k : ℕ, P (μ_seq k : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (μ_lim : ℂ), P z := by
  rw [Filter.Frequently]
  intro hev
  rw [eventually_nhdsWithin_iff] at hev
  have hu : Tendsto (fun k => (μ_seq k : ℂ)) atTop (𝓝 (μ_lim : ℂ)) :=
    (Complex.continuous_ofReal.tendsto μ_lim).comp hlim
  have h1 := hu.eventually hev
  have h2 : ∃ᶠ k in atTop, (μ_seq k : ℂ) ≠ (μ_lim : ℂ) ∧ P (μ_seq k : ℂ) :=
    hne.mono fun k hk => ⟨fun h => hk (Complex.ofReal_injective h), hP k⟩
  rcases (h2.and_eventually h1).exists with ⟨k, ⟨hk_ne, hkP⟩, hk_not⟩
  exact hk_not hk_ne hkP

/-- Single-trace analytic continuation of conditional ratios:
if two measures `ν₁, ν₂` with exponential moments of `Q₁, Q₂` have equal real conditional
ratios on events `U₁, U₂` along a sequence `μ_seq` accumulating at `μ_lim`, then:
1. the cross-multiplied entire functions agree on all of `ℂ`,
2. the complex conditional ratios agree wherever both denominators are nonzero, and
3. the real conditional ratios agree at every real mass `μ : ℝ`. -/
theorem eq_complexTilt_and_realCondRatio_of_seq
    {Ω₁ Ω₂ E₁ E₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {ν₁ : Measure Ω₁} [NeZero ν₁] {ν₂ : Measure Ω₂} [NeZero ν₂]
    {X₁ : Ω₁ → E₁} (hX₁ : Measurable X₁) {Q₁ : Ω₁ → ℝ} (hQ₁ : Measurable Q₁)
    {X₂ : Ω₂ → E₂} (hX₂ : Measurable X₂) {Q₂ : Ω₂ → ℝ} (hQ₂ : Measurable Q₂)
    (b : ℝ) {U₁ : Set E₁} (hU₁ : MeasurableSet U₁) {U₂ : Set E₂} (hU₂ : MeasurableSet U₂)
    (hexp₁ : HasAllExpMoments ν₁ Q₁) (hexp₂ : HasAllExpMoments ν₂ Q₂)
    {μ_seq : ℕ → ℝ} {μ_lim : ℝ}
    (hlim : Tendsto μ_seq atTop (𝓝 μ_lim)) (hne : ∃ᶠ k in atTop, μ_seq k ≠ μ_lim)
    (hseq : ∀ k : ℕ,
      realCondRatio ν₁ X₁ Q₁ b U₁ (μ_seq k) = realCondRatio ν₂ X₂ Q₂ b U₂ (μ_seq k)) :
    (∀ z : ℂ,
      complexEventNum ν₁ X₁ Q₁ b U₁ z * complexTiltDenom ν₂ Q₂ b z =
        complexEventNum ν₂ X₂ Q₂ b U₂ z * complexTiltDenom ν₁ Q₁ b z) ∧
    (∀ z : ℂ, complexTiltDenom ν₁ Q₁ b z ≠ 0 → complexTiltDenom ν₂ Q₂ b z ≠ 0 →
      complexCondRatio ν₁ X₁ Q₁ b U₁ z = complexCondRatio ν₂ X₂ Q₂ b U₂ z) ∧
    (∀ μ : ℝ,
      realCondRatio ν₁ X₁ Q₁ b U₁ μ = realCondRatio ν₂ X₂ Q₂ b U₂ μ) := by
  have han_lhs : AnalyticOnNhd ℂ
      (fun z => complexEventNum ν₁ X₁ Q₁ b U₁ z * complexTiltDenom ν₂ Q₂ b z) Set.univ :=
    (analyticOnNhd_complexEventNum hX₁ hexp₁ hQ₁.aestronglyMeasurable b hU₁).mul
      (analyticOnNhd_complexTiltDenom hexp₂ hQ₂.aestronglyMeasurable b)
  have han_rhs : AnalyticOnNhd ℂ
      (fun z => complexEventNum ν₂ X₂ Q₂ b U₂ z * complexTiltDenom ν₁ Q₁ b z) Set.univ :=
    (analyticOnNhd_complexEventNum hX₂ hexp₂ hQ₂.aestronglyMeasurable b hU₂).mul
      (analyticOnNhd_complexTiltDenom hexp₁ hQ₁.aestronglyMeasurable b)
  have hcross_seq : ∀ k : ℕ,
      complexEventNum ν₁ X₁ Q₁ b U₁ (μ_seq k : ℂ) * complexTiltDenom ν₂ Q₂ b (μ_seq k : ℂ) =
        complexEventNum ν₂ X₂ Q₂ b U₂ (μ_seq k : ℂ) *
          complexTiltDenom ν₁ Q₁ b (μ_seq k : ℂ) := by
    intro k
    have hd₁ : realTiltDenom ν₁ Q₁ b (μ_seq k) ≠ 0 :=
      (realTiltDenom_pos hexp₁ hQ₁.aestronglyMeasurable b (μ_seq k)).ne'
    have hd₂ : realTiltDenom ν₂ Q₂ b (μ_seq k) ≠ 0 :=
      (realTiltDenom_pos hexp₂ hQ₂.aestronglyMeasurable b (μ_seq k)).ne'
    have hreal_cross :
        realEventNum ν₁ X₁ Q₁ b U₁ (μ_seq k) * realTiltDenom ν₂ Q₂ b (μ_seq k) =
          realEventNum ν₂ X₂ Q₂ b U₂ (μ_seq k) * realTiltDenom ν₁ Q₁ b (μ_seq k) :=
      (div_eq_div_iff hd₁ hd₂).mp (hseq k)
    rw [complexEventNum_ofReal, complexTiltDenom_ofReal,
      complexEventNum_ofReal, complexTiltDenom_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal_cross]
  have hfreq := frequently_nhdsNE_ofReal_of_tendsto hlim hne
    (P := fun z =>
      complexEventNum ν₁ X₁ Q₁ b U₁ z * complexTiltDenom ν₂ Q₂ b z =
        complexEventNum ν₂ X₂ Q₂ b U₂ z * complexTiltDenom ν₁ Q₁ b z)
    hcross_seq
  have hfun_eq := han_lhs.eq_of_frequently_eq han_rhs hfreq
  have hall_z : ∀ z : ℂ,
      complexEventNum ν₁ X₁ Q₁ b U₁ z * complexTiltDenom ν₂ Q₂ b z =
        complexEventNum ν₂ X₂ Q₂ b U₂ z * complexTiltDenom ν₁ Q₁ b z :=
    congrFun hfun_eq
  have hcomplex_ratio : ∀ z : ℂ,
      complexTiltDenom ν₁ Q₁ b z ≠ 0 → complexTiltDenom ν₂ Q₂ b z ≠ 0 →
        complexCondRatio ν₁ X₁ Q₁ b U₁ z = complexCondRatio ν₂ X₂ Q₂ b U₂ z := by
    intro z hz₁ hz₂
    unfold complexCondRatio
    exact (div_eq_div_iff hz₁ hz₂).mpr (hall_z z)
  have hreal_ratio : ∀ μ : ℝ,
      realCondRatio ν₁ X₁ Q₁ b U₁ μ = realCondRatio ν₂ X₂ Q₂ b U₂ μ := by
    intro μ
    have hc := hcomplex_ratio (μ : ℂ)
      (complexTiltDenom_ofReal_ne_zero hexp₁ hQ₁.aestronglyMeasurable b μ)
      (complexTiltDenom_ofReal_ne_zero hexp₂ hQ₂.aestronglyMeasurable b μ)
    rw [complexCondRatio_ofReal, complexCondRatio_ofReal] at hc
    exact Complex.ofReal_injective hc
  exact ⟨hall_z, hcomplex_ratio, hreal_ratio⟩

/-- Simultaneous continuation of conditional ratios on a common trace space `(S, ρ)`,
indexed by countably many interior event tests `i : ι`:
from exponential moment bounds on `J₁ s` and `J₂ s` for `ρ`-a.e. `s` and `ρ`-a.e. equality
of the conditional ratios at each mass `μ_seq k` and test `i : ι`, recovers a single `ρ`-full
set of traces on which both the cross-multiplied entire functions agree for all `z : ℂ` and `i : ι`
and the real conditional ratios agree simultaneously for all `μ : ℝ` and all `i : ι`. -/
theorem ae_all_realCondRatio_eq_of_seq
    {S Ω₁ Ω₂ E₁ E₂ ι : Type*} [Countable ι]
    [MeasurableSpace S] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (ρ : Measure S)
    (J₁ : Kernel S Ω₁) [IsMarkovKernel J₁]
    (J₂ : Kernel S Ω₂) [IsMarkovKernel J₂]
    {X₁ : Ω₁ → E₁} (hX₁ : Measurable X₁) {Q₁ : Ω₁ → ℝ} (hQ₁ : Measurable Q₁)
    {X₂ : Ω₂ → E₂} (hX₂ : Measurable X₂) {Q₂ : Ω₂ → ℝ} (hQ₂ : Measurable Q₂)
    (b : ℝ)
    {U₁ : ι → Set E₁} (hU₁ : ∀ i, MeasurableSet (U₁ i))
    {U₂ : ι → Set E₂} (hU₂ : ∀ i, MeasurableSet (U₂ i))
    (hexp₁ : ∀ᵐ s ∂ρ, HasAllExpMoments (J₁ s) Q₁)
    (hexp₂ : ∀ᵐ s ∂ρ, HasAllExpMoments (J₂ s) Q₂)
    {μ_seq : ℕ → ℝ} {μ_lim : ℝ}
    (hlim : Tendsto μ_seq atTop (𝓝 μ_lim)) (hne : ∃ᶠ k in atTop, μ_seq k ≠ μ_lim)
    (hseq : ∀ (k : ℕ) (i : ι), ∀ᵐ s ∂ρ,
      realCondRatio (J₁ s) X₁ Q₁ b (U₁ i) (μ_seq k) =
        realCondRatio (J₂ s) X₂ Q₂ b (U₂ i) (μ_seq k)) :
    ∀ᵐ s ∂ρ,
      (∀ (i : ι) (z : ℂ),
        complexEventNum (J₁ s) X₁ Q₁ b (U₁ i) z * complexTiltDenom (J₂ s) Q₂ b z =
          complexEventNum (J₂ s) X₂ Q₂ b (U₂ i) z * complexTiltDenom (J₁ s) Q₁ b z) ∧
      (∀ (μ : ℝ) (i : ι),
        realCondRatio (J₁ s) X₁ Q₁ b (U₁ i) μ =
          realCondRatio (J₂ s) X₂ Q₂ b (U₂ i) μ) := by
  have hseq_all : ∀ᵐ s ∂ρ, ∀ (k : ℕ) (i : ι),
      realCondRatio (J₁ s) X₁ Q₁ b (U₁ i) (μ_seq k) =
        realCondRatio (J₂ s) X₂ Q₂ b (U₂ i) (μ_seq k) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => hseq k i
  filter_upwards [hexp₁, hexp₂, hseq_all] with s hs₁ hs₂ hs_seq
  have hcont := fun i : ι =>
    eq_complexTilt_and_realCondRatio_of_seq hX₁ hQ₁ hX₂ hQ₂ b (hU₁ i) (hU₂ i)
      hs₁ hs₂ hlim hne (fun k => hs_seq k i)
  exact ⟨fun i z => (hcont i).1 z, fun μ i => (hcont i).2.2 μ⟩

/-- Transported real-axis covariance identity for conditional ratios on a common base trace
space `(S, ρ)`, with trace transport `τ_S : S → S'` satisfying `ρ.map τ_S ≪ ρ'` and interior
transport `τ_E : E → E'`, indexed by countably many interior events `U : ι → Set E'`. -/
theorem ae_transported_realCondRatio_eq_of_seq
    {S S' Ω Ω' E E' ι : Type*} [Countable ι]
    [MeasurableSpace S] [MeasurableSpace S']
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace E']
    {ρ : Measure S} {ρ' : Measure S'}
    {τ_S : S → S'} (hτ_S : Measurable τ_S) (hac : ρ.map τ_S ≪ ρ')
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    (J : Kernel S Ω) [IsMarkovKernel J]
    (J' : Kernel S' Ω') [IsMarkovKernel J']
    {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ} (hQ : Measurable Q)
    {X' : Ω' → E'} (hX' : Measurable X') {Q' : Ω' → ℝ} (hQ' : Measurable Q')
    (b : ℝ)
    {U : ι → Set E'} (hU : ∀ i, MeasurableSet (U i))
    (hexp : ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Q)
    (hexp' : ∀ᵐ s' ∂ρ', HasAllExpMoments (J' s') Q')
    {μ_seq : ℕ → ℝ} {μ_lim : ℝ}
    (hlim : Tendsto μ_seq atTop (𝓝 μ_lim)) (hne : ∃ᶠ k in atTop, μ_seq k ≠ μ_lim)
    (hseq : ∀ (k : ℕ) (i : ι), ∀ᵐ s ∂ρ,
      realCondRatio (J' (τ_S s)) X' Q' b (U i) (μ_seq k) =
        realCondRatio (J s) X Q b (τ_E ⁻¹' U i) (μ_seq k)) :
    ∀ᵐ s ∂ρ,
      (∀ (i : ι) (z : ℂ),
        complexEventNum (J' (τ_S s)) X' Q' b (U i) z * complexTiltDenom (J s) Q b z =
          complexEventNum (J s) X Q b (τ_E ⁻¹' U i) z *
            complexTiltDenom (J' (τ_S s)) Q' b z) ∧
      (∀ (μ : ℝ) (i : ι),
        realCondRatio (J' (τ_S s)) X' Q' b (U i) μ =
          realCondRatio (J s) X Q b (τ_E ⁻¹' U i) μ) := by
  have hexp'_pull : ∀ᵐ s ∂ρ, HasAllExpMoments ((J'.comap τ_S hτ_S) s) Q' :=
    ae_comp_of_map_absolutelyContinuous hτ_S hac hexp'
  exact ae_all_realCondRatio_eq_of_seq ρ (J'.comap τ_S hτ_S) J
    hX' hQ' hX hQ b hU (fun i => hτ_E (hU i)) hexp'_pull hexp hlim hne hseq

/-- General kernel equivariance at every real mass `μ : ℝ`:
given families of Markov kernels `K : ℝ → Kernel S E` and `K' : ℝ → Kernel S' E'` represented
at each real mass by the mass-tilted conditional ratios of `J` and `J'` on a countable
determining family of interior events `U : ι → Set E'`, transported ratio equality along an
accumulating mass sequence `μ_seq` implies `(K' μ).comap τ_S hτ_S =ᵐ[ρ] (K μ).map τ_E`
for every real mass `μ`. -/
theorem kernel_equivariance_of_ratio_seq
    {S S' Ω Ω' E E' ι : Type*} [Countable ι]
    [MeasurableSpace S] [MeasurableSpace S']
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace E']
    {ρ : Measure S} {ρ' : Measure S'}
    {τ_S : S → S'} (hτ_S : Measurable τ_S) (hac : ρ.map τ_S ≪ ρ')
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    (J : Kernel S Ω) [IsMarkovKernel J]
    (J' : Kernel S' Ω') [IsMarkovKernel J']
    {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ} (hQ : Measurable Q)
    {X' : Ω' → E'} (hX' : Measurable X') {Q' : Ω' → ℝ} (hQ' : Measurable Q')
    (b : ℝ)
    (K : ℝ → Kernel S E) [∀ μ, IsMarkovKernel (K μ)]
    (K' : ℝ → Kernel S' E') [∀ μ, IsMarkovKernel (K' μ)]
    {U : ι → Set E'} (hU : ∀ i, MeasurableSet (U i))
    (hexp : ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Q)
    (hexp' : ∀ᵐ s' ∂ρ', HasAllExpMoments (J' s') Q')
    (hrep : ∀ (μ : ℝ) (i : ι), ∀ᵐ s ∂ρ,
      (K μ s).real (τ_E ⁻¹' U i) = realCondRatio (J s) X Q b (τ_E ⁻¹' U i) μ)
    (hrep' : ∀ (μ : ℝ) (i : ι), ∀ᵐ s' ∂ρ',
      (K' μ s').real (U i) = realCondRatio (J' s') X' Q' b (U i) μ)
    (hdet : ∀ μ : ℝ,
      KernelMeasuresDeterminedBy ρ U ((K' μ).comap τ_S hτ_S) ((K μ).map τ_E))
    {μ_seq : ℕ → ℝ} {μ_lim : ℝ}
    (hlim : Tendsto μ_seq atTop (𝓝 μ_lim)) (hne : ∃ᶠ k in atTop, μ_seq k ≠ μ_lim)
    (hseq : ∀ (k : ℕ) (i : ι), ∀ᵐ s ∂ρ,
      realCondRatio (J' (τ_S s)) X' Q' b (U i) (μ_seq k) =
        realCondRatio (J s) X Q b (τ_E ⁻¹' U i) (μ_seq k)) :
    ∀ μ : ℝ, (K' μ).comap τ_S hτ_S =ᵐ[ρ] (K μ).map τ_E := by
  have hratios := ae_transported_realCondRatio_eq_of_seq hτ_S hac hτ_E J J'
    hX hQ hX' hQ' b hU hexp hexp' hlim hne hseq
  intro μ
  have : IsMarkovKernel ((K μ).map τ_E) := Kernel.IsMarkovKernel.map (K μ) hτ_E
  have hrep_μ : ∀ᵐ s ∂ρ, ∀ i : ι,
      (K μ s).real (τ_E ⁻¹' U i) = realCondRatio (J s) X Q b (τ_E ⁻¹' U i) μ :=
    ae_all_iff.mpr fun i => hrep μ i
  have hrep'_μ : ∀ᵐ s ∂ρ, ∀ i : ι,
      (K' μ (τ_S s)).real (U i) = realCondRatio (J' (τ_S s)) X' Q' b (U i) μ :=
    ae_all_iff.mpr fun i => ae_comp_of_map_absolutelyContinuous hτ_S hac (hrep' μ i)
  refine kernel_ae_eq_of_measureReal_determined (hdet μ) ?_
  filter_upwards [hratios, hrep_μ, hrep'_μ] with s hs_rat hs_rep hs_rep' i
  rw [Kernel.comap_apply, Kernel.map_apply _ hτ_E, hs_rep' i, hs_rat.2 μ i, ← hs_rep i,
    Measure.real, Measure.real, Measure.map_apply hτ_E (hU i)]

/-- General kernel equivariance at every real mass `μ : ℝ`, starting directly from
kernel equivariance `(K' (μ_seq k)).comap τ_S hτ_S =ᵐ[ρ] (K (μ_seq k)).map τ_E`
along an accumulating sequence of masses `μ_seq`. -/
theorem kernel_equivariance_of_kernel_seq
    {S S' Ω Ω' E E' ι : Type*} [Countable ι]
    [MeasurableSpace S] [MeasurableSpace S']
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace E']
    {ρ : Measure S} {ρ' : Measure S'}
    {τ_S : S → S'} (hτ_S : Measurable τ_S) (hac : ρ.map τ_S ≪ ρ')
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    (J : Kernel S Ω) [IsMarkovKernel J]
    (J' : Kernel S' Ω') [IsMarkovKernel J']
    {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ} (hQ : Measurable Q)
    {X' : Ω' → E'} (hX' : Measurable X') {Q' : Ω' → ℝ} (hQ' : Measurable Q')
    (b : ℝ)
    (K : ℝ → Kernel S E) [∀ μ, IsMarkovKernel (K μ)]
    (K' : ℝ → Kernel S' E') [∀ μ, IsMarkovKernel (K' μ)]
    {U : ι → Set E'} (hU : ∀ i, MeasurableSet (U i))
    (hexp : ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Q)
    (hexp' : ∀ᵐ s' ∂ρ', HasAllExpMoments (J' s') Q')
    (hrep : ∀ (μ : ℝ) (i : ι), ∀ᵐ s ∂ρ,
      (K μ s).real (τ_E ⁻¹' U i) = realCondRatio (J s) X Q b (τ_E ⁻¹' U i) μ)
    (hrep' : ∀ (μ : ℝ) (i : ι), ∀ᵐ s' ∂ρ',
      (K' μ s').real (U i) = realCondRatio (J' s') X' Q' b (U i) μ)
    (hdet : ∀ μ : ℝ,
      KernelMeasuresDeterminedBy ρ U ((K' μ).comap τ_S hτ_S) ((K μ).map τ_E))
    {μ_seq : ℕ → ℝ} {μ_lim : ℝ}
    (hlim : Tendsto μ_seq atTop (𝓝 μ_lim)) (hne : ∃ᶠ k in atTop, μ_seq k ≠ μ_lim)
    (hseq_ker : ∀ k : ℕ,
      (K' (μ_seq k)).comap τ_S hτ_S =ᵐ[ρ] (K (μ_seq k)).map τ_E) :
    ∀ μ : ℝ, (K' μ).comap τ_S hτ_S =ᵐ[ρ] (K μ).map τ_E := by
  refine kernel_equivariance_of_ratio_seq hτ_S hac hτ_E J J' hX hQ hX' hQ' b K K'
    hU hexp hexp' hrep hrep' hdet hlim hne ?_
  intro k i
  have hrep'_k : ∀ᵐ s ∂ρ,
      (K' (μ_seq k) (τ_S s)).real (U i) =
        realCondRatio (J' (τ_S s)) X' Q' b (U i) (μ_seq k) :=
    ae_comp_of_map_absolutelyContinuous hτ_S hac (hrep' (μ_seq k) i)
  filter_upwards [hseq_ker k, hrep (μ_seq k) i, hrep'_k] with s hker hs_rep hs_rep'
  rw [Kernel.comap_apply, Kernel.map_apply _ hτ_E] at hker
  rw [← hs_rep', ← hs_rep, hker, Measure.real, Measure.real, Measure.map_apply hτ_E (hU i)]

/-- Specialization of `kernel_equivariance_of_kernel_seq` when `U : ι → Set E'` is a countable
generating π-system of `E'`. -/
theorem kernel_equivariance_of_piSystem
    {S S' Ω Ω' E E' ι : Type*} [Countable ι]
    [MeasurableSpace S] [MeasurableSpace S']
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [mE' : MeasurableSpace E']
    {ρ : Measure S} {ρ' : Measure S'}
    {τ_S : S → S'} (hτ_S : Measurable τ_S) (hac : ρ.map τ_S ≪ ρ')
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    (J : Kernel S Ω) [IsMarkovKernel J]
    (J' : Kernel S' Ω') [IsMarkovKernel J']
    {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ} (hQ : Measurable Q)
    {X' : Ω' → E'} (hX' : Measurable X') {Q' : Ω' → ℝ} (hQ' : Measurable Q')
    (b : ℝ)
    (K : ℝ → Kernel S E) [∀ μ, IsMarkovKernel (K μ)]
    (K' : ℝ → Kernel S' E') [∀ μ, IsMarkovKernel (K' μ)]
    {U : ι → Set E'} (hU : ∀ i, MeasurableSet (U i))
    (hpi : IsPiSystem (Set.range U))
    (hgen : mE' = MeasurableSpace.generateFrom (Set.range U))
    (hexp : ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Q)
    (hexp' : ∀ᵐ s' ∂ρ', HasAllExpMoments (J' s') Q')
    (hrep : ∀ (μ : ℝ) (i : ι), ∀ᵐ s ∂ρ,
      (K μ s).real (τ_E ⁻¹' U i) = realCondRatio (J s) X Q b (τ_E ⁻¹' U i) μ)
    (hrep' : ∀ (μ : ℝ) (i : ι), ∀ᵐ s' ∂ρ',
      (K' μ s').real (U i) = realCondRatio (J' s') X' Q' b (U i) μ)
    {μ_seq : ℕ → ℝ} {μ_lim : ℝ}
    (hlim : Tendsto μ_seq atTop (𝓝 μ_lim)) (hne : ∃ᶠ k in atTop, μ_seq k ≠ μ_lim)
    (hseq_ker : ∀ k : ℕ,
      (K' (μ_seq k)).comap τ_S hτ_S =ᵐ[ρ] (K (μ_seq k)).map τ_E) :
    ∀ μ : ℝ, (K' μ).comap τ_S hτ_S =ᵐ[ρ] (K μ).map τ_E := by
  refine kernel_equivariance_of_kernel_seq hτ_S hac hτ_E J J' hX hQ hX' hQ' b K K'
    hU hexp hexp' hrep hrep' (fun μ => ?_) hlim hne hseq_ker
  have : IsMarkovKernel ((K μ).map τ_E) := Kernel.IsMarkovKernel.map (K μ) hτ_E
  exact kernelMeasuresDeterminedBy_of_piSystem ρ hpi hgen
    ((K' μ).comap τ_S hτ_S) ((K μ).map τ_E)

/-- Specialization of `kernel_equivariance_of_kernel_seq` to any countably generated target
interior space `E'` (including standard Borel spaces such as `H⁻³` or `H⁻³_loc`), automatically
supplying the countable generating π-system `piGeneratingEvents E'`. -/
theorem kernel_equivariance_of_countablyGenerated
    {S S' Ω Ω' E E' : Type*}
    [MeasurableSpace S] [MeasurableSpace S']
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace.CountablyGenerated E']
    {ρ : Measure S} {ρ' : Measure S'}
    {τ_S : S → S'} (hτ_S : Measurable τ_S) (hac : ρ.map τ_S ≪ ρ')
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    (J : Kernel S Ω) [IsMarkovKernel J]
    (J' : Kernel S' Ω') [IsMarkovKernel J']
    {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ} (hQ : Measurable Q)
    {X' : Ω' → E'} (hX' : Measurable X') {Q' : Ω' → ℝ} (hQ' : Measurable Q')
    (b : ℝ)
    (K : ℝ → Kernel S E) [∀ μ, IsMarkovKernel (K μ)]
    (K' : ℝ → Kernel S' E') [∀ μ, IsMarkovKernel (K' μ)]
    (hexp : ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Q)
    (hexp' : ∀ᵐ s' ∂ρ', HasAllExpMoments (J' s') Q')
    (hrep : ∀ (μ : ℝ) (V : Set E), MeasurableSet V → ∀ᵐ s ∂ρ,
      (K μ s).real V = realCondRatio (J s) X Q b V μ)
    (hrep' : ∀ (μ : ℝ) (W : Set E'), MeasurableSet W → ∀ᵐ s' ∂ρ',
      (K' μ s').real W = realCondRatio (J' s') X' Q' b W μ)
    {μ_seq : ℕ → ℝ} {μ_lim : ℝ}
    (hlim : Tendsto μ_seq atTop (𝓝 μ_lim)) (hne : ∃ᶠ k in atTop, μ_seq k ≠ μ_lim)
    (hseq_ker : ∀ k : ℕ,
      (K' (μ_seq k)).comap τ_S hτ_S =ᵐ[ρ] (K (μ_seq k)).map τ_E) :
    ∀ μ : ℝ, (K' μ).comap τ_S hτ_S =ᵐ[ρ] (K μ).map τ_E :=
  kernel_equivariance_of_piSystem hτ_S hac hτ_E J J' hX hQ hX' hQ' b K K'
    (measurableSet_piGeneratingEvents E')
    (isPiSystem_range_piGeneratingEvents E')
    (generateFrom_range_piGeneratingEvents E').symm
    hexp hexp'
    (fun μ F => hrep μ _ (hτ_E (measurableSet_piGeneratingEvents E' F)))
    (fun μ F => hrep' μ _ (measurableSet_piGeneratingEvents E' F))
    hlim hne hseq_ker

/-- Specialization of `kernel_equivariance_of_kernel_seq` to non-countably-generated interior
spaces `E'` recovered through measurable encoding and decoding maps `enc : E' → C`,
`dec : C → E'` into a countably generated code space `C`. -/
theorem kernel_equivariance_of_code
    {S S' Ω Ω' E E' C : Type*}
    [MeasurableSpace S] [MeasurableSpace S']
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace E']
    [MeasurableSpace C] [MeasurableSpace.CountablyGenerated C]
    {ρ : Measure S} {ρ' : Measure S'}
    {τ_S : S → S'} (hτ_S : Measurable τ_S) (hac : ρ.map τ_S ≪ ρ')
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    {enc : E' → C} {dec : C → E'} (henc : Measurable enc) (hdec : Measurable dec)
    (J : Kernel S Ω) [IsMarkovKernel J]
    (J' : Kernel S' Ω') [IsMarkovKernel J']
    {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ} (hQ : Measurable Q)
    {X' : Ω' → E'} (hX' : Measurable X') {Q' : Ω' → ℝ} (hQ' : Measurable Q')
    (b : ℝ)
    (K : ℝ → Kernel S E) [∀ μ, IsMarkovKernel (K μ)]
    (K' : ℝ → Kernel S' E') [∀ μ, IsMarkovKernel (K' μ)]
    (hexp : ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Q)
    (hexp' : ∀ᵐ s' ∂ρ', HasAllExpMoments (J' s') Q')
    (hrec : ∀ μ : ℝ, ∀ᵐ s ∂ρ, (((K μ s).map τ_E).map (dec ∘ enc)) = (K μ s).map τ_E)
    (hrec' : ∀ μ : ℝ, ∀ᵐ s' ∂ρ', ((K' μ s').map (dec ∘ enc)) = K' μ s')
    (hrep : ∀ (μ : ℝ) (V : Set E), MeasurableSet V → ∀ᵐ s ∂ρ,
      (K μ s).real V = realCondRatio (J s) X Q b V μ)
    (hrep' : ∀ (μ : ℝ) (W : Set E'), MeasurableSet W → ∀ᵐ s' ∂ρ',
      (K' μ s').real W = realCondRatio (J' s') X' Q' b W μ)
    {μ_seq : ℕ → ℝ} {μ_lim : ℝ}
    (hlim : Tendsto μ_seq atTop (𝓝 μ_lim)) (hne : ∃ᶠ k in atTop, μ_seq k ≠ μ_lim)
    (hseq_ker : ∀ k : ℕ,
      (K' (μ_seq k)).comap τ_S hτ_S =ᵐ[ρ] (K (μ_seq k)).map τ_E) :
    ∀ μ : ℝ, (K' μ).comap τ_S hτ_S =ᵐ[ρ] (K μ).map τ_E := by
  let U : Finset ℕ → Set E' := fun F => enc ⁻¹' piGeneratingEvents C F
  have hU : ∀ F, MeasurableSet (U F) := fun F => henc (measurableSet_piGeneratingEvents C F)
  refine kernel_equivariance_of_kernel_seq hτ_S hac hτ_E J J' hX hQ hX' hQ' b K K'
    hU hexp hexp'
    (fun μ F => hrep μ _ (hτ_E (hU F)))
    (fun μ F => hrep' μ _ (hU F))
    (fun μ => ?_) hlim hne hseq_ker
  have : IsMarkovKernel ((K μ).map τ_E) := Kernel.IsMarkovKernel.map (K μ) hτ_E
  have hrec'_pull : ∀ᵐ s ∂ρ, (((K' μ).comap τ_S hτ_S) s).map (dec ∘ enc) =
      ((K' μ).comap τ_S hτ_S) s :=
    ae_comp_of_map_absolutelyContinuous hτ_S hac (hrec' μ)
  have hrec_map : ∀ᵐ s ∂ρ, (((K μ).map τ_E) s).map (dec ∘ enc) = ((K μ).map τ_E) s := by
    filter_upwards [hrec μ] with s hs
    simpa [Kernel.map_apply _ hτ_E] using hs
  exact kernelMeasuresDeterminedBy_of_code ρ henc hdec
    ((K' μ).comap τ_S hτ_S) ((K μ).map τ_E) hrec'_pull hrec_map

/-- Simultaneous all-mass equivariance for the explicit tilted Markov kernels `tiltedKernel`:
on a countably generated target space `E'` (or any generating π-system `U`), transported
ratio equality along `μ_seq` implies a single `ρ`-full set of traces `s` on which
`tiltedKernel J' hX' hQ' b μ (τ_S s) = (tiltedKernel J hX hQ b μ s).map τ_E` holds
simultaneously for every real mass `μ : ℝ`. -/
theorem ae_all_mass_tiltedKernel_equivariance
    {S S' Ω Ω' E E' ι : Type*} [Countable ι]
    [MeasurableSpace S] [MeasurableSpace S']
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [mE' : MeasurableSpace E']
    {ρ : Measure S} {ρ' : Measure S'}
    {τ_S : S → S'} (hτ_S : Measurable τ_S) (hac : ρ.map τ_S ≪ ρ')
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    (J : Kernel S Ω) [IsMarkovKernel J]
    (J' : Kernel S' Ω') [IsMarkovKernel J']
    {X : Ω → E} (hX : Measurable X) {Q : Ω → ℝ} (hQ : Measurable Q)
    {X' : Ω' → E'} (hX' : Measurable X') {Q' : Ω' → ℝ} (hQ' : Measurable Q')
    (b : ℝ)
    {U : ι → Set E'} (hU : ∀ i, MeasurableSet (U i))
    (hpi : IsPiSystem (Set.range U))
    (hgen : mE' = MeasurableSpace.generateFrom (Set.range U))
    (hexp : ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Q)
    (hexp' : ∀ᵐ s' ∂ρ', HasAllExpMoments (J' s') Q')
    {μ_seq : ℕ → ℝ} {μ_lim : ℝ}
    (hlim : Tendsto μ_seq atTop (𝓝 μ_lim)) (hne : ∃ᶠ k in atTop, μ_seq k ≠ μ_lim)
    (hseq : ∀ (k : ℕ) (i : ι), ∀ᵐ s ∂ρ,
      realCondRatio (J' (τ_S s)) X' Q' b (U i) (μ_seq k) =
        realCondRatio (J s) X Q b (τ_E ⁻¹' U i) (μ_seq k)) :
    ∀ᵐ s ∂ρ, ∀ μ : ℝ,
      tiltedKernel J' hX' hQ' b μ (τ_S s) =
        (tiltedKernel J hX hQ b μ s).map τ_E := by
  have hexp'_pull : ∀ᵐ s ∂ρ, HasAllExpMoments (J' (τ_S s)) Q' :=
    ae_comp_of_map_absolutelyContinuous hτ_S hac hexp'
  have hratios := ae_transported_realCondRatio_eq_of_seq hτ_S hac hτ_E J J'
    hX hQ hX' hQ' b hU hexp hexp' hlim hne hseq
  filter_upwards [hexp, hexp'_pull, hratios] with s hs_exp hs_exp' hs_rat μ
  have : IsMarkovKernel (tiltedKernel J hX hQ b μ) := isMarkovKernel_tiltedKernel J hX hQ b μ
  have : IsMarkovKernel (tiltedKernel J' hX' hQ' b μ) :=
    isMarkovKernel_tiltedKernel J' hX' hQ' b μ
  have : IsProbabilityMeasure ((tiltedKernel J hX hQ b μ s).map τ_E) :=
    ⟨by rw [Measure.map_apply hτ_E MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (Set.range U) hgen hpi ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    rw [tiltedKernel_real_apply J' hX' hQ' b μ hs_exp' (hU i),
      hs_rat.2 μ i,
      ← tiltedKernel_real_apply J hX hQ b μ hs_exp (hτ_E (hU i)),
      Measure.real, Measure.real, Measure.map_apply hτ_E (hU i)]
  · rw [measure_univ, measure_univ]

/-- Direct specialization to conditional joint laws `J : Kernel S (E × ℝ)` and
`J' : Kernel S' (E' × ℝ)` on `(interior, Q)` product spaces with an injective sequence of
masses `μ_seq` tending to `b`. -/
theorem kernel_equivariance_prod_of_injective_seq
    {S S' E E' : Type*}
    [MeasurableSpace S] [MeasurableSpace S']
    [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace.CountablyGenerated E']
    {ρ : Measure S} {ρ' : Measure S'}
    {τ_S : S → S'} (hτ_S : Measurable τ_S) (hac : ρ.map τ_S ≪ ρ')
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    (J : Kernel S (E × ℝ)) [IsMarkovKernel J]
    (J' : Kernel S' (E' × ℝ)) [IsMarkovKernel J']
    (b : ℝ)
    (K : ℝ → Kernel S E) [∀ μ, IsMarkovKernel (K μ)]
    (K' : ℝ → Kernel S' E') [∀ μ, IsMarkovKernel (K' μ)]
    (hexp : ∀ᵐ s ∂ρ, HasAllExpMoments (J s) Prod.snd)
    (hexp' : ∀ᵐ s' ∂ρ', HasAllExpMoments (J' s') Prod.snd)
    (hrep : ∀ (μ : ℝ) (V : Set E), MeasurableSet V → ∀ᵐ s ∂ρ,
      (K μ s).real V = realCondRatio (J s) Prod.fst Prod.snd b V μ)
    (hrep' : ∀ (μ : ℝ) (W : Set E'), MeasurableSet W → ∀ᵐ s' ∂ρ',
      (K' μ s').real W = realCondRatio (J' s') Prod.fst Prod.snd b W μ)
    {μ_seq : ℕ → ℝ} (hinj : Function.Injective μ_seq)
    (hlim : Tendsto μ_seq atTop (𝓝 b))
    (hseq_ker : ∀ k : ℕ,
      (K' (μ_seq k)).comap τ_S hτ_S =ᵐ[ρ] (K (μ_seq k)).map τ_E) :
    ∀ μ : ℝ, (K' μ).comap τ_S hτ_S =ᵐ[ρ] (K μ).map τ_E :=
  kernel_equivariance_of_countablyGenerated hτ_S hac hτ_E J J'
    measurable_fst measurable_snd measurable_fst measurable_snd b K K'
    hexp hexp' hrep hrep' hlim (frequently_ne_of_injective hinj b) hseq_ker

/-- Kernel equivariance `K'.comap τ_S hτ_S =ᵐ[ρ] K.map τ_E` implies simultaneous integral
equivariance outside a single `ρ`-null set for all measurable test functions `f : E' → ℝ`. -/
theorem ae_integral_eq_of_kernel_equivariance
    {S S' E E' : Type*}
    [MeasurableSpace S] [MeasurableSpace S'] [MeasurableSpace E] [MeasurableSpace E']
    {ρ : Measure S} {τ_S : S → S'} (hτ_S : Measurable τ_S)
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    {K : Kernel S E} {K' : Kernel S' E'}
    (hequiv : K'.comap τ_S hτ_S =ᵐ[ρ] K.map τ_E) :
    ∀ᵐ s ∂ρ, ∀ f : E' → ℝ, Measurable f →
      (∫ y, f y ∂(K' (τ_S s))) = ∫ x, f (τ_E x) ∂(K s) := by
  filter_upwards [hequiv] with s hs f hf
  rw [Kernel.comap_apply, Kernel.map_apply _ hτ_E] at hs
  rw [hs, integral_map hτ_E.aemeasurable hf.aestronglyMeasurable]

end MassContinuationAndEquivariance

section ConditionalLawTransport

/-- Pullback sub-σ-algebra induced by an exterior observation map `extObs : Φ → W`.
Note that any sub-σ-algebra `m ≤ mΦ` is recovered by taking `W` equipped with `m` and `extObs = id`. -/
abbrev exteriorSigma {Φ W : Type*} [MeasurableSpace W] (extObs : Φ → W) :
    MeasurableSpace Φ :=
  MeasurableSpace.comap extObs inferInstance

/-- Exterior-conditioned interior law identity for a state `P : Measure Φ` with interior
observation map `obs : Φ → E`, exterior observation map `extObs : Φ → W`, trace map `γ : Φ → S`,
and interior kernel `K : Kernel S E`. -/
def SatisfiesConditionalLaw {Φ W S E : Type*}
    [MeasurableSpace Φ] [MeasurableSpace W] [MeasurableSpace S] [MeasurableSpace E]
    (P : Measure Φ) (extObs : Φ → W) (obs : Φ → E) (γ : Φ → S)
    (K : Kernel S E) : Prop :=
  ∀ A : Set E, MeasurableSet A →
    (fun φ => (K (γ φ)).real A) =ᵐ[P]
      P[(obs ⁻¹' A).indicator (fun _ => (1 : ℝ)) | exteriorSigma extObs]

/-- Transport of the exterior-conditioned interior law under a measurable field transformation
`g_Φ : Φ → Φ'`, using trace absolute continuity `P.map γ ≪ ρ` and kernel equivariance
`K'.comap τ_S hτ_S =ᵐ[ρ] K.map τ_E`. -/
theorem transport_conditionalLaw
    {Φ Φ' W W' S S' E E' : Type*}
    [MeasurableSpace Φ] [MeasurableSpace Φ']
    [MeasurableSpace W] [MeasurableSpace W']
    [MeasurableSpace S] [MeasurableSpace S']
    [MeasurableSpace E] [MeasurableSpace E']
    {P : Measure Φ} [IsFiniteMeasure P]
    {extObs : Φ → W} (hextObs : Measurable extObs)
    {extObs' : Φ' → W'} (hextObs' : Measurable extObs')
    {g_Φ : Φ → Φ'} (hg_Φ : Measurable g_Φ)
    {τ_W : W → W'} (hτ_W : Measurable τ_W)
    (hext_comm : extObs' ∘ g_Φ = τ_W ∘ extObs)
    {obs : Φ → E} (hobs : Measurable obs)
    {obs' : Φ' → E'} (hobs' : Measurable obs')
    {γ : Φ → S} (hγ : Measurable γ)
    {γ' : Φ' → S'} (hγ' : Measurable γ')
    (hγ'_read : ∃ γ'_FromW : W' → S', Measurable γ'_FromW ∧
      γ' =ᵐ[P.map g_Φ] (γ'_FromW ∘ extObs'))
    {τ_S : S → S'} (hτ_S : Measurable τ_S)
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    (hobs_comm : obs' ∘ g_Φ = τ_E ∘ obs)
    (hγ_comm : (fun φ => γ' (g_Φ φ)) =ᵐ[P] (fun φ => τ_S (γ φ)))
    {ρ : Measure S} (hnorm : P.map γ ≪ ρ)
    {K : Kernel S E} [IsMarkovKernel K]
    {K' : Kernel S' E'} [IsMarkovKernel K']
    (hequiv : K'.comap τ_S hτ_S =ᵐ[ρ] K.map τ_E)
    (hcond : SatisfiesConditionalLaw P extObs obs γ K) :
    SatisfiesConditionalLaw (P.map g_Φ) extObs' obs' γ' K' := by
  intro A' hA'
  have : IsFiniteMeasure (P.map g_Φ) := Measure.isFiniteMeasure_map P g_Φ
  have hmExt : exteriorSigma extObs ≤ (inferInstance : MeasurableSpace Φ) := hextObs.comap_le
  have hmExt' : exteriorSigma extObs' ≤ (inferInstance : MeasurableSpace Φ') := hextObs'.comap_le
  rcases hγ'_read with ⟨γ'_FromW, hγ'_FromW_meas, hγ'_ae⟩
  let g_pred : Φ' → ℝ := fun φ' => (K' (γ' φ')).real A'
  let g_ext : Φ' → ℝ := fun φ' => (K' (γ'_FromW (extObs' φ'))).real A'
  let f_ind : Φ' → ℝ := (obs' ⁻¹' A').indicator (fun _ => (1 : ℝ))
  have hg_ae_ext : g_pred =ᵐ[P.map g_Φ] g_ext := by
    filter_upwards [hγ'_ae] with φ' hφ'
    dsimp only [g_pred, g_ext]
    rw [hφ']
    rfl
  have hK'_real_meas : Measurable (fun s' : S' => (K' s').real A') :=
    ENNReal.measurable_toReal.comp (K'.measurable_coe hA')
  have hg_ext_mExt' : Measurable[exteriorSigma extObs'] g_ext :=
    (hK'_real_meas.comp hγ'_FromW_meas).comp (Measurable.of_comap_le le_rfl)
  have hg_pred_mΦ' : Measurable g_pred :=
    hK'_real_meas.comp hγ'
  have hg_pred_int : Integrable g_pred (P.map g_Φ) := by
    refine Integrable.of_bound hg_pred_mΦ'.aestronglyMeasurable 1
      (Eventually.of_forall fun φ' => ?_)
    dsimp only [g_pred]
    rw [Real.norm_of_nonneg measureReal_nonneg]
    calc
      (K' (γ' φ')).real A' ≤ (K' (γ' φ')).real Set.univ :=
        measureReal_mono (Set.subset_univ A') (measure_ne_top _ _)
      _ = 1 := by simp
  have hf_ind_meas : Measurable f_ind :=
    measurable_const.indicator (hobs' hA')
  have hf_ind_int : Integrable f_ind (P.map g_Φ) := by
    refine Integrable.of_bound hf_ind_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun φ' => ?_)
    dsimp only [f_ind]
    by_cases h : φ' ∈ obs' ⁻¹' A' <;> simp [h]
  have hequiv_P : ∀ᵐ φ ∂P, K' (τ_S (γ φ)) = (K (γ φ)).map τ_E := by
    filter_upwards [ae_comp_of_map_absolutelyContinuous hγ hnorm hequiv] with φ hφ
    rwa [Kernel.comap_apply, Kernel.map_apply _ hτ_E] at hφ
  have hpull_ae : (fun φ => g_pred (g_Φ φ)) =ᵐ[P]
      P[(obs ⁻¹' (τ_E ⁻¹' A')).indicator (fun _ => (1 : ℝ)) | exteriorSigma extObs] := by
    filter_upwards [hγ_comm, hequiv_P, hcond (τ_E ⁻¹' A') (hτ_E hA')] with φ hcomm heq hcd
    dsimp only [g_pred]
    rw [hcomm, heq, Measure.real, Measure.map_apply hτ_E hA', ← Measure.real, hcd]
  refine ae_eq_condExp_of_forall_setIntegral_eq hmExt' hf_ind_int
    (fun B' _ _ => hg_pred_int.integrableOn) ?_
    (hg_ext_mExt'.stronglyMeasurable.aestronglyMeasurable.congr hg_ae_ext.symm)
  intro B' hB'_ext _
  have hB' : MeasurableSet B' := hmExt' B' hB'_ext
  have hB'_pre_ext : MeasurableSet[exteriorSigma extObs] (g_Φ ⁻¹' B') := by
    rcases hB'_ext with ⟨S_W', hSW', rfl⟩
    refine ⟨τ_W ⁻¹' S_W', hτ_W hSW', ?_⟩
    change (τ_W ∘ extObs) ⁻¹' S_W' = (extObs' ∘ g_Φ) ⁻¹' S_W'
    rw [hext_comm]
  rw [setIntegral_map hB' hg_pred_mΦ'.aestronglyMeasurable hg_Φ.aemeasurable,
    setIntegral_map hB' hf_ind_meas.aestronglyMeasurable hg_Φ.aemeasurable,
    setIntegral_congr_ae (hg_Φ hB') (hpull_ae.mono fun φ h _ => h),
    setIntegral_condExp hmExt
      (Integrable.of_bound
        (measurable_const.indicator (hobs (hτ_E hA'))).aestronglyMeasurable 1
        (Eventually.of_forall fun φ => by
          by_cases h : φ ∈ obs ⁻¹' (τ_E ⁻¹' A') <;> simp [h]))
      hB'_pre_ext]
  congr 1
  ext φ
  have hmem : (g_Φ φ ∈ obs' ⁻¹' A') ↔ (φ ∈ obs ⁻¹' (τ_E ⁻¹' A')) := by
    change (obs' ∘ g_Φ) φ ∈ A' ↔ (τ_E ∘ obs) φ ∈ A'
    rw [hobs_comm]
  by_cases h : φ ∈ obs ⁻¹' (τ_E ⁻¹' A')
  · have h' : g_Φ φ ∈ obs' ⁻¹' A' := hmem.mpr h
    simp [f_ind, h, h']
  · have h' : g_Φ φ ∉ obs' ⁻¹' A' := mt hmem.mp h
    simp [f_ind, h, h']

/-- Transport of local absolute continuity (local normality): if the local marginal `P.map obs`
is absolutely continuous with respect to a reference marginal `T.map obs`, and the transported
reference marginal `(T.map obs).map τ_E` is absolutely continuous with respect to `T'.map obs'`,
then `(P.map g_Φ).map obs' ≪ T'.map obs'`. -/
theorem transport_marginal_absolutelyContinuous
    {Φ Φ' E E' : Type*}
    [MeasurableSpace Φ] [MeasurableSpace Φ'] [MeasurableSpace E] [MeasurableSpace E']
    {P T : Measure Φ} {T' : Measure Φ'}
    {g_Φ : Φ → Φ'} (hg_Φ : Measurable g_Φ)
    {obs : Φ → E} (hobs : Measurable obs)
    {obs' : Φ' → E'} (hobs' : Measurable obs')
    {τ_E : E → E'} (hτ_E : Measurable τ_E)
    (hobs_comm : obs' ∘ g_Φ = τ_E ∘ obs)
    (hP_ac : P.map obs ≪ T.map obs)
    (hT_ac : (T.map obs).map τ_E ≪ T'.map obs') :
    (P.map g_Φ).map obs' ≪ T'.map obs' := by
  have hrew : (P.map g_Φ).map obs' = (P.map obs).map τ_E := by
    rw [Measure.map_map hobs' hg_Φ, hobs_comm, ← Measure.map_map hτ_E hobs]
  rw [hrew]
  exact (hP_ac.map hτ_E).trans hT_ac

end ConditionalLawTransport

end Ordered.Tilt
end
