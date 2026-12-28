-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxProcess

/-!
# Section 22. Gaussian approximation and the finite-step reflection test

Use `Mesh.testLimits_of_free_process` at one prescribed twist.
Use `Mesh.midpoint_model` for a uniform grid of midpoint exponentials.
For a general ordered mesh use `Mesh.blockModel_of_free_process`, or
`Mesh.physical` for independently named one-step operators. All conclude
`Ordered.Pressure.BlockModel` in the original slice Hilbert space.

## Construction

* `Gaussian.functions` approximates any half-measurable function in a
  prescribed finite Lᵖ, 1 ≤ p. Only one-dimensional Gaussian laws of the
  generating smears are used here. The proof uses the exponential moments
  to approximate sines, then recovers indicators of half-lines and the
  sigma-field they generate.
* `ofLine` gets the Lᵖ kernel improvement for an untwisted positive interval
  from `LineOperator.Line.free_moment` and the rectangle identifications.
  `Smoothing.of_rows` gives an L² to Lᵖ map. `factor` factors a twisted
  gap of length d through the ordinary gap of length d(1−|κ|).
* `Gain.insert_continuous` uses 1/2 = 1/p + 1/q and an L^(2q) approximation
  to each half. `Slice.Step.block` needs invariance only of the full limiting
  weight. `Mesh.approx` and `Mesh.endpoint_limit` pass to ordered products
  and their repeated double blocks in operator norm.
* `Window.family` reserves a fixed positive smoothing portion and continues
  the remaining portion in the twist. `Mesh.entry_analytic` treats the
  reversed list with the same parameter. `Link.Markov.sew` identifies the
  ordinary real-rotation calculation using one-step conditional expectations.
* `Moments.Normal.wick` derives the two-power Wick formula from Gaussian
  MGFs. `Directions.power_mul` supplies polarization. `Expansion.ordinary_wick`
  applies the formula to the two observed polynomials. `Mesh.upper_wick`
  uses analytic continuation and Hermitian symmetry, so a separate
  reversal identity for the lower off-diagonal entry is unnecessary.
* `Smears.limit` supplies finite point quadrature in all tensor degrees.
  `Mesh.limits` invokes `MeridianDensity.Rings.testLimits_of_cutoffs`.
  The companion is the propagated product F ΘF, fixed before the number
  of repetitions and independent of the approximation.

## Model data to provide

1. A `Slice` with its Gaussian smears, reflection, rotations,
   chaos isometry and untwisted free kernels. `Slice.Realizes` identifies
   the vacuum and the finite positive-half Wick polynomials under that
   isometry. `ofLine` is an optional constructor for each free kernel.
2. A finite `Mesh` with strictly positive left and right free lengths at
   each insertion. Its real half-weights must be measurable in the smear
   sigma-field and have all finite moments. Their doubled products must
   be rotation invariant. For midpoint exponentials, `Energy` instead takes
   measurability, negative-tail exponential moments and invariance of
   the doubled energy. The exterior
   free length b is positive.
3. `Mesh.FreeProcess` on the ordinary rotated free line. It asks for
   stationary one-step regression and, for each finite choice of observed
   times and smears, the joint centered Gaussian law of the positive and
   reflected readings with the specified three covariance matrices.
   The equal-time same-half covariance is supplied as B. The compact
   smear descriptions must be common to all real rotations in the window.

No interacting norm estimate, polynomial approximation, tilted conditional
law, Wick formula, or reflection inequality is part of this input.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings

variable {Ω E ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι} {d b : ℝ} {n : ℕ}

/-- Interaction before including its cell length. The exponential moment
input is precisely for the negative tail of the real half-interaction. -/
structure Energy (S : Slice P μ ι) where
  V : Ω → ℝ
  measurable : Measurable[generated S.X] V
  tail : ∀ t : ℝ, 0 < t → Integrable (fun x => Real.exp (-t * V x)) μ
  invariant : ∀ r, (fun x => V (S.α r x) + V (S.θ (S.α r x))) =ᵐ[μ]
    fun x => V x + V (S.θ x)

namespace Energy
variable (V : Energy S)

def half (d : ℝ) (x : Ω) := Real.exp (-d * V.V x)

def full (d : ℝ) (x : Ω) := Real.exp (-d * (V.V x + V.V (S.θ x)))

omit [IsProbabilityMeasure μ] in
theorem factorization (d : ℝ) : V.full d = doubled S.θ (V.half d) := by
  funext x
  rw [full,doubled,half,half,mul_add,Real.exp_add]

omit [IsProbabilityMeasure μ] in
theorem moments (hd : 0 < d) (p : ℝ≥0∞) [h : Fact (1 ≤ p)] (hp : p ≠ ∞) :
    MemLp (V.half d) p μ := by
  have hm : Measurable V.V := V.measurable.mono (generated_le S.gaussian) le_rfl
  have hm' : Measurable (V.half d) := (measurable_const.mul hm).exp
  have hn := (zero_lt_one.trans_le h.out).ne'
  rw [← integrable_norm_rpow_iff hm'.aestronglyMeasurable hn hp]
  refine (V.tail (d*p.toReal) (mul_pos hd (ENNReal.toReal_pos hn hp))).congr ?_
  refine ae_of_all _ fun x => ?_
  simp only [half,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_mul]
  congr 1
  ring

def step (hd : 0 < d) : S.Step where
  left := d/2
  right := d/2
  lpos := half_pos hd
  rpos := half_pos hd
  half := V.half d
  measurable := (measurable_const.mul V.measurable).exp
  moments := V.moments hd
  invariant r := by
    rw [← V.factorization d]
    filter_upwards [V.invariant r] with x hx
    simp only [Function.comp_apply,full,hx]

end Energy

namespace Mesh

/-- A mesh of n equal cells, with one (possibly different) interaction
at each midpoint. The exterior intervals are the two half-cells. -/
def midpoint (hd : 0 < d) (hn : 0 < n) (V : Fin n → Energy S) : Mesh S where
  n := n
  atStep i := (V i).step (show 0 < d/n by positivity)

omit [IsProbabilityMeasure μ] in
theorem midpoint_duration (hd : 0 < d) (hn : 0 < n) (V : Fin n → Energy S) :
    (midpoint hd hn V).duration = d := by
  simp only [duration,midpoint,Energy.step,add_halves]
  simp
  field_simp

/-- Finite-mesh angular input for midpoint exponentials. The given one-step
operators can be specified entirely by ordinary two-sided matrix elements. -/
theorem midpoint_model (hd : 0 < d) (hn : 0 < n) (V : Fin n → Energy S)
    (hb : 0 < b) {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e)
    (h : ∀ W : Window, (midpoint hd hn V).FreeProcess W hb)
    (K : Fin n → Op μ)
    (hK : ∀ i (u v : H μ), ⟪u,K i v⟫_ℂ =
      ∫ x, conj (untwisted P S.J (show 0 < d/n/2 by positivity) u x) *
        (((V i).full (d/n) x : ℂ) * untwisted P S.J (show 0 < d/n/2 by positivity) v x) ∂μ) :
    BlockModel (subspace S.J) d P.radius ((List.finRange n).map K).prod := by
  have H := (midpoint hd hn V).physical hb hr h K (fun i => (V i).full (d/n))
    (fun i => EventuallyEq.of_eq ((V i).factorization (d/n))) hK
  rw [midpoint_duration] at H
  exact H

end Mesh

namespace Mesh

/-- The concrete witness at one prescribed twist. Only one strictly larger
window of ordinary rotations is needed for these tests. -/
theorem testLimits_of_free_process (L : Mesh S) {κ : ℝ} (hk : |κ| < 1)
    (hb : 0 < b) {e : OrthonormalBasis (Index E) ℂ E} (hr : S.Realizes e)
    (h : L.FreeProcess (Window.around hk) hb) : ShiftBlock.TestLimits (L.blocks hk) :=
  L.limits hk hb hr (L.of_path (Window.around hk) hb hr
    (L.pathData _ hb (L.readings _ hb (L.observations _ hb h))) (Window.covers hk))

end Mesh

omit [IsProbabilityMeasure μ] in
/-- The one-dimensional laws required for density follow directly from
the Gaussian process on the generating smears. -/
theorem Gaussian.of_process {X : ι → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (h : ProbabilityTheory.IsGaussianProcess X μ) : Gaussian μ X :=
  ⟨hm,fun i => ⟨_,_,(h.hasGaussianLaw_eval i).map_eq_gaussianReal⟩⟩

end Ordered.MeridianApprox
end
