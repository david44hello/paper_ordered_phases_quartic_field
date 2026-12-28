-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Convexity
public import Ordered.Proofs.SurfaceInputs
public import Ordered.Proofs.SurfaceEntropy
public import Ordered.Proofs.Main

/-! Section 3, Lemma 3.2.

* `lemma_3_2` compares the inner cube in both directions for every DLR state.
* `ball_entropy` gives the uniform area bound on balls.
* `Inputs.lower` supplies the one-sided hypothesis of Ordered.Proofs.Results.
  `Inputs.lattice` supplies its other lattice hypothesis from the same estimates.
* `Inputs.of_ratio` takes the pointwise exterior comparison on marginal measures
  (`RatioAtQuarter`) directly, if given in place of the equivalent test bound.

The external estimates are `Cutoff` ([G] Lemma 2.1 for single sites) and
`FixedDistance` ([G] Proposition 2.2 at width 1/4). For DLR states the only
additional input to the cube estimate is the box-limit direction of [G]
Proposition 5.1. Entropy also uses existence of large dyadic references.
-/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Surface

open Ordered.Comparison

variable {n s : ℕ} {p : Parameters} {K : Specification} {lo hi P Q T : State}
  {κ b C : ℝ} {U : Set Space}

/-- Approximate a local Borel event under both measures at once.
The finite coordinate sets may depend on the approximation index. -/
theorem event_sequence (P Q : State) {A : Set Field} (ha : MeasurableSet[regionSigma U] A) :
    ∃ F : ℕ → Field → ℝ, (∀ j, Cylinder U (F j)) ∧
      Tendsto (fun j => ∫ X, F j X ∂P.toMeasure) atTop (𝓝 (P.toMeasure.real A)) ∧
      Tendsto (fun j => ∫ X, F j X ∂Q.toMeasure) atTop (𝓝 (Q.toMeasure.real A)) := by
  obtain ⟨R,hr⟩ := Mix.exists_state P Q (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
  obtain ⟨F,hf,he⟩ := cylinder_sequence R ha
  rw [hr,ae_add_measure_iff,Measure.ae_ennreal_smul_measure_iff (by norm_num),
    Measure.ae_ennreal_smul_measure_iff (by norm_num)] at he
  have hlim (S : State)
      (hs : ∀ᵐ X ∂S.toMeasure, ∀ᶠ j in atTop, F j X = A.indicator (1 : Field → ℝ) X) :
      Tendsto (fun j => ∫ X, F j X ∂S.toMeasure) atTop (𝓝 (S.toMeasure.real A)) := by
    rw [← integral_indicator_one (regionSigma_le U A ha)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (hf j).measurable.aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le ((hf j).abs_le X)) ?_
    filter_upwards [hs] with X hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ h => h.symm)
  exact ⟨F,hf,hlim P he.1,hlim Q he.2⟩

theorem marginal_bound (hc : 0 ≤ C) (h : ∀ F, Cylinder U F →
    (∫ X, F X ∂P.toMeasure) ≤ C * ∫ X, F X ∂Q.toMeasure) :
    marginal P U ≤ ENNReal.ofReal C • marginal Q U := by
  refine Measure.le_iff.mpr fun A ha => ?_
  have hm : MeasurableSet[regionSigma U] (observe U ⁻¹' A) := ⟨A,ha,rfl⟩
  obtain ⟨F,hf,hP,hQ⟩ := event_sequence P Q hm
  have he := le_of_tendsto_of_tendsto' hP (hQ.const_mul C) (fun i => h _ (hf i))
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul hc,ofReal_measureReal,ofReal_measureReal] at hh
  rwa [marginal,marginal,smul_apply,smul_eq_mul,Measure.map_apply (measurable_observe _) ha,
    Measure.map_apply (measurable_observe _) ha]

/-- Both measure bounds at any fixed side at least eight. The hypothesis
on P is precisely the box-limit representation of [G] Proposition 5.1. -/
theorem of_boxLimit (hs : 8 ≤ (side s : ℝ)) (hκ : 0 < κ) (ht : Cutoff p κ)
    (hb : 0 ≤ b) (hd : Surface.FixedDistance p b)
    (hp : BoxLimit p P) (hr : Reference p s T) :
    let C := ENNReal.ofReal (Real.exp ((24*b)*(side s : ℝ)^2))
    marginal T (inner s) ≤ C • marginal P (inner s) ∧
    marginal P (inner s) ≤ C • marginal T (inner s) :=
  ⟨marginal_bound (Real.exp_pos _).le fun _ hf => (cylinders hs hκ ht hb hd hp hr hf).2,
    marginal_bound (Real.exp_pos _).le fun _ hf => (cylinders hs hκ ht hb hd hp hr hf).1⟩

/-- The reverse of Ordered.SurfaceLower. -/
def SurfaceUpper (p : Parameters) (P : State) (a : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ s : ℕ, (side s : ℝ) = L → ∀ T : State, Reference p s T →
    let W := Metric.ball (0:Space) (L/4)
    marginal P W ≤ ENNReal.ofReal (Real.exp (a*L^2)) • marginal T W

/-- Uniform in the DLR state, including the threshold on the physical side. -/
def TwoSided (p : Parameters) (K : Specification) (a : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ s : ℕ, (side s : ℝ) = L → ∀ T : State, Reference p s T →
    ∀ P : State, DLR p K P →
      let W := Metric.ball (0:Space) (L/4)
      let C := ENNReal.ofReal (Real.exp (a*L^2))
      marginal T W ≤ C • marginal P W ∧ marginal P W ≤ C • marginal T W

/-- Lemma 3.2, with explicit constant 24 b for width 1/4. -/
theorem lemma_3_2 (box : ∀ P, DLR p K P → BoxLimit p P)
    (hκ : 0 < κ) (ht : Cutoff p κ) (hb : 0 ≤ b) (hd : Surface.FixedDistance p b) :
    TwoSided p K (24*b) := by
  filter_upwards [eventually_ge_atTop (8:ℝ)] with L hL
  rintro s rfl T hr P hp
  exact of_boxLimit hL hκ ht hb hd (box P hp) hr

theorem TwoSided.dlr (h : TwoSided p K b) (hp : DLR p K P) :
    SurfaceLower p P b ∧ SurfaceUpper p P b := by
  constructor
  · filter_upwards [h] with L hL
    exact fun s he T hr => (hL s he T hr P hp).1
  · filter_upwards [h] with L hL
    exact fun s he T hr => (hL s he T hr P hp).2

theorem surfaceLower (pub : Goel p K lo hi)
    (hκ : 0 < κ) (ht : Cutoff p κ) (hb : 0 ≤ b) (hd : Surface.FixedDistance p b) :
    SurfaceLower p hi (24*b) :=
  ((lemma_3_2 (fun P => (pub.box P).mpr) hκ ht hb hd).dlr pub.endpoints.2.1).1


theorem Inputs.surface (h : Inputs p) (box : ∀ P, DLR p K P → BoxLimit p P) :
    ∃ a : ℝ, 0 ≤ a ∧ TwoSided p K a := by
  obtain ⟨κ,hκ,ht⟩ := h.tail
  obtain ⟨b,hb,hd⟩ := h.distance
  exact ⟨24*b,by positivity,lemma_3_2 box hκ ht hb hd⟩

theorem Inputs.lower (h : Inputs p) (pub : Goel p K lo hi) :
    ∃ a : ℝ, 0 ≤ a ∧ SurfaceLower p hi a := by
  obtain ⟨a,ha,hs⟩ := h.surface (K := K) (fun P => (pub.box P).mpr)
  exact ⟨a,ha,(hs.dlr pub.endpoints.2.1).1⟩

section Entropy

open InformationTheory
variable {r : ℝ}

theorem translated_bounds (v : Site) (hs : 8 ≤ (side s : ℝ))
    (hκ : 0 < κ) (ht : Cutoff p κ) (hb : 0 ≤ b) (hd : Surface.FixedDistance p b)
    (hp : BoxLimit p P) (hr : Reference p s T) :
    let C := ENNReal.ofReal (Real.exp ((24*b)*(side s : ℝ)^2))
    let W := marginal (P.map (translateField (vec v))) (inner s)
    marginal T (inner s) ≤ C • W ∧ W ≤ C • marginal T (inner s) :=
  ⟨marginal_bound (Real.exp_pos _).le fun _ hf =>
      (translated_cylinders v hs hκ ht hb hd hp hr hf).2,
    marginal_bound (Real.exp_pos _).le fun _ hf =>
      (translated_cylinders v hs hκ ht hb hd hp hr hf).1⟩

/-- Compare two box limits via the same torus. An integer shift, uniform
over the meshes, suffices even for arbitrary real ball centres. -/
theorem ball_bound (u : E) (hr : 1 ≤ r) (hs : 8*r ≤ (side s : ℝ))
    (hκ : 0 < κ) (ht : Cutoff p κ) (hb : 0 ≤ b) (hd : Surface.FixedDistance p b)
    (hT : Reference p s T) (hp : BoxLimit p P) (hq : BoxLimit p Q) :
    marginal P (ball u r) ≤
      ENNReal.ofReal (Real.exp (48*b*(side s : ℝ)^2)) • marginal Q (ball u r) := by
  obtain ⟨v,hv⟩ := ball_offset u hr hs
  have hs' : 8 ≤ (side s : ℝ) := by linarith
  have hl := (translated_bounds v hs' hκ ht hb hd hp hT).2
  have hu := (translated_bounds v hs' hκ ht hb hd hq hT).1
  rw [show 48*b*(side s : ℝ)^2 = 24*b*(side s : ℝ)^2 + 24*b*(side s : ℝ)^2 by ring]
  exact chart_bound v hv (combine_bound hl hu)

/-- The existence part of [G] Proposition 3.2 suffices here. -/
def References (p : Parameters) : Prop :=
  ∃ s₀ : ℕ, ∀ s ≥ s₀, (∃ j : ℕ, side s = 2 ^ j) → ∃ T, Reference p s T

/-- The final assertion of Lemma 3.2. The bound is in ℝ≥0∞ so that
it also asserts finiteness of the relative entropy. -/
theorem ball_entropy (input : Inputs p) (htorus : References p)
    (box : ∀ P, DLR p K P → BoxLimit p P) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (u : E) (P Q : State),
      DLR p K P → DLR p K Q →
      klDiv (marginal P (ball u r)) (marginal Q (ball u r)) ≤ ENNReal.ofReal (C' * r^2) := by
  obtain ⟨κ,hκ,ht⟩ := input.tail
  obtain ⟨b,hb,hd⟩ := input.distance
  obtain ⟨s₀,href⟩ := htorus
  let k := (s₀:ℝ) + 1
  have hk : 1 ≤ k := by unfold k; linarith [Nat.cast_nonneg (α := ℝ) s₀]
  refine ⟨48*b*(128*k)^2,by positivity,fun r hr u P Q hp hq => ?_⟩
  have hkr : r ≤ k*r := le_mul_of_one_le_left (by linarith) hk
  have h₀ : (s₀:ℝ) ≤ k*r :=
    le_trans (show (s₀:ℝ) ≤ k by unfold k; linarith)
      (le_mul_of_one_le_right (by linarith) hr)
  obtain ⟨s,hlarge,hpow,hl,hu⟩ := dyadic_side (hr.trans hkr) h₀
  obtain ⟨T,hT⟩ := href s hlarge hpow
  have hs : 8*r ≤ (side s : ℝ) := by linarith
  have hbound {P Q : State} := ball_bound (P := P) (Q := Q) u hr hs hκ ht hb hd hT
  have hprob (S : State) : IsProbabilityMeasure (marginal S (ball u r)) :=
    (S.map (observe (ball u r))).property
  have := hprob P
  have := hprob Q
  refine (entropy_bound (hbound (box P hp) (box Q hq)) (hbound (box Q hq) (box P hp))).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
    (show 0 ≤ 48*b by positivity)).trans_eq (by ring)

end Entropy


/-- Both conclusions with the existing publication bundle and the two
lattice estimates. Neither covariance nor translation invariance is needed. -/
theorem Inputs.lemma_3_2 (h : Inputs p) (pub : Goel p K lo hi) :
    (∃ a : ℝ, 0 ≤ a ∧ SurfaceLower p hi a ∧ TwoSided p K a) ∧
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (u : E) (P Q : State),
      DLR p K P → DLR p K Q →
      InformationTheory.klDiv (marginal P (ball u r)) (marginal Q (ball u r)) ≤
        ENNReal.ofReal (C' * r^2) := by
  have box : ∀ P, DLR p K P → BoxLimit p P := fun P => (pub.box P).mpr
  obtain ⟨a,ha,hs⟩ := h.surface box
  obtain ⟨s₀,href,_⟩ := pub.common
  have ht : References p := ⟨s₀,fun s hlarge hp => (href s hlarge hp).exists⟩
  exact ⟨⟨a,ha,(hs.dlr pub.endpoints.2.1).1,hs⟩,ball_entropy h ht box⟩

end Ordered.Surface
end
