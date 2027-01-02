-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Ordering
public import Ordered.Proofs.MeanHilbert
public import Ordered.Proofs.MeanScale
public import Ordered.Proofs.MeanLocal

/-! Strong block convergence in Section 3.

The single analytic input is a local second moment estimate. Local
normality gives us the Sobolev realization used to linearize the smears.
The proof of the mean formula and of the approximation uses a continuous
partition of unity, indexed by all translates of a smooth unit-mass test.
No joint measurability of pointwise versions of the random field is used.
The Hilbert argument applies to the full translation group. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Ordered.Mean

open QuarticField

variable {P : State} {p : Parameters} {K : Specification} {w : Blocks}

/-- Section 3. Given the mean density m, the rescaled smears converge
in mean square to m times the mass of the profile. -/
theorem blockLimit (hP : FieldLaw P) (h : CompactMoments P)
    (hi : Invariant P) (he : TranslationErgodic P)
    (hw : Rescaled w) {m : ℝ} (hm : HasMean P m) :
    BlockLimit P w.f (m*w.b) := by
  let c : H P := Lp.const 2 P.toMeasure (m*w.b)
  let x : ℕ → H P := fun n => smear hP h (w.f n) - c
  have hc (t : Space) : shift hi t c = c := shift_const hi t _
  have ha (t : Space) : Tendsto (fun n => shift hi t (x n) - x n) atTop (𝓝 0) := by
    obtain ⟨A,_,hA⟩ := shift_bound hP h hi hw t
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [x, map_sub, hc, sub_sub_sub_cancel_right]
    exact squeeze_zero (fun _ => norm_nonneg _) hA (by simpa using R_inv_zero.const_mul A)
  have ho (v : H P) (hv : ∀ t, shift hi t v = v) (n : ℕ) : ⟪v,x n⟫_ℝ = 0 :=
    centered_orthogonal hP h hi he (w.f n) _ (by rw [(hm _).2, w.mass]) v hv
  let g := unitTest w
  obtain ⟨d,hd,hb⟩ := piece_domination hP h hi hw g 0
  have hpart (n : ℕ) : (∫ y, piece hP h w g 0 n y) = x n + c := by
    rw [integral_piece hP h hi w g (unit_mass w), shift_zero]
    exact (sub_add_cancel _ _).symm
  have ht := strong_of_partition (shift hi) (shift_zero hi) (shift_add hi) x hc ha ho
    (piece hP h w g 0) (integrable_piece hP h hi hw g 0) hpart hd hb
    (fun y => w.f 0 y • smear hP h g) (fun n y => R n • y)
    (piece_approx hP h hi hw g 0)
  exact ⟨fun n => memLp h (w.f n), ht.congr' (.of_forall fun n => norm_sq_error hP h _ _)⟩

/-- A DLR law supplies the Sobolev realization. All remaining moment
control comes from the one-cube estimate and invariance. -/
theorem of_dlr (hp : DLR p K P) (hi : Invariant P) (he : TranslationErgodic P)
    (hw : Rescaled w) {r : ℝ} (hr : 0 < r) (hl : MomentsOn P (Metric.ball 0 r)) :
    ∃ m, HasMean P m ∧ BlockLimit P w.f (m*w.b) := by
  have hP := hp.1.1
  have h := compactMoments hP hi hr hl
  have hm := hasMean hP h hi (unitTest w) (unit_mass w)
  exact ⟨_,hm,blockLimit hP h hi he hw hm⟩

theorem meanLimit (hw : Rescaled w)
    (hl : ∀ P, DLR p K P → Invariant P → ∃ r : ℝ, 0 < r ∧ MomentsOn P (Metric.ball 0 r)) :
    MeanLimit p K w := by
  intro P hp hi he
  obtain ⟨r,hr,h⟩ := hl P hp hi
  exact of_dlr hp hi he hw hr h

/-- Version with a second-moment estimate on a fixed cube. Neither the
comparison area estimate nor the local moment estimate is asserted here. -/
theorem meanLimit_of_cube (hw : Rescaled w) {r : ℝ} (hr : 0 < r)
    (hl : ∀ P, DLR p K P → Invariant P → CubeSecondMoment P r) :
    MeanLimit p K w :=
  meanLimit hw fun P hp hi => ⟨r,hr,momentsOn_of_cube (hl P hp hi)⟩

/-- Section 3 for any smooth compactly supported profile of positive
integral. The extra bounds 0 ≤ f ≤ 1 and support in the unit cube are
only needed in the separate periodic comparison. -/
theorem meanLimit_dyadic (f : Test) (hf : 0 < ∫ x, f x) {r : ℝ} (hr : 0 < r)
    (hl : ∀ P, DLR p K P → Invariant P → CubeSecondMoment P r) :
    MeanLimit p K (dyadicBlocks f hf) :=
  meanLimit_of_cube (rescaled_dyadicBlocks f hf) hr hl

/-- The second block may move by a different amount at each scale,
in particular by the displacement `Ordered.separated`. -/
theorem movingBlockLimit (hi : Invariant P) {f : ℕ → Test} {a : ℝ}
    (hf : BlockLimit P f a) (z : ℕ → Space) :
    BlockLimit P (fun n => translateTest (z n) (f n)) a := by
  refine ⟨fun n => (hf.1 n).comp_measurePreserving (preserving hi (z n)),?_⟩
  refine hf.2.congr' (.of_forall fun n => ?_)
  let q : Field → ℝ := fun X => (X (f n) - a)^2
  have hq : Measurable q := ((measurable_pi_apply _).sub measurable_const).pow_const _
  have e := integral_map (μ := P.toMeasure)
    (measurable_translateField (z n)).aemeasurable hq.aestronglyMeasurable
  rw [(preserving hi (z n)).map_eq] at e
  exact e

/-- Interface for the upper area comparison with a fixed reference T
and its local second moments. No comparison uniform in the chart size,
or even in the choice of P, is needed for the mean argument. -/
theorem meanLimit_of_reference (hw : Rescaled w) {r : ℝ} (hr : 0 < r)
    {T : State} (hT : CubeSecondMoment T r) {U : Set Space}
    (hU : Metric.closedBall (0 : Space) r ⊆ U)
    (hdom : ∀ P, DLR p K P → Invariant P →
      ∃ c : ENNReal, c ≠ ⊤ ∧ marginal P U ≤ c • marginal T U) :
    MeanLimit p K w := by
  apply meanLimit_of_cube hw hr
  intro P hp hi
  obtain ⟨c,hc,hd⟩ := hdom P hp hi
  exact cube_of_marginal_le hU hc hd hT

end Ordered.Mean
end
