-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsSew
public import Ordered.Proofs.FreeIntervalsScaling
public import Ordered.Proofs.FreeIntervalsCanonical
public import Ordered.Proofs.FreeIntervalsCutoff
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! §§22–23. Ordinary input for the normalization theorem at fixed rings.
The only periodic identifications here are scalar: one squared kernel
integral for the rising half and one per frozen parameter. -/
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

/-- The real singular-system theorem for square-integrable nonnegative
kernels on this slice. A zero singular tail may be filled by any real
orthonormal vectors in the corresponding null space. -/
def RealSVD (μ : Measure Ω) : Prop :=
  ∀ (A : Op μ) (k : Ω × Ω → ℝ), Represents k A → MemLp k 2 (μ.prod μ) →
    Nonempty (System A A) ∧ Nonempty (System A A.adjoint)

section
variable {I : Type} [Countable I] (b : HilbertBasis I ℂ (H μ))

include b in
theorem square_integral (svd : RealSVD μ) {K : Op μ} {k : Ω × Ω → ℝ}
    (h : Represents k K) (hm : MemLp k 2 (μ.prod μ)) :
    HasSum (fun i => singular K i ^ 2) (∫ p, k p ^ 2 ∂μ.prod μ) := by
  obtain ⟨Y⟩ := (svd _ _ h hm).2
  have he := Y.right_sum 1 (k := k) (by simpa using h) hm b
  simpa [Y.orth.norm_eq_one] using he

namespace Flow.Regular
variable {F : Flow S ν} {V : ℝ → Energy S} (G : F.Regular V)
  {R : ℝ} {T : Traces}

/-- Squared L² norm of the positive half-interval kernel in the loop and
in the constant reference at one half-period. -/
structure Scalars (G : F.Regular V) (T : Traces) (hR : 0 < R) : Prop where
  rising : (∫ p, F.kernel G.profile (halfTime_pos hR) p ^ 2 ∂μ.prod μ) = T.loop
  constant : ∀ a ∈ Icc 0 (halfTime R),
    (∫ p, F.kernel (G.frozen a) (half_pos (halfTime_pos hR)) p ^ 2 ∂μ.prod μ) =
      T.short (rise R a)

include b in
theorem constantTrace (svd : RealSVD μ) {hR : 0 < R} (hb : G.Scalars T hR) :
    G.ConstantTrace R T := by
  apply G.trace_of_reference hR
  intro a ha
  let d := halfTime R / 2
  have hd : 0 < d := half_pos (halfTime_pos hR)
  have hr := F.represents (G.frozen a) hd
  have hs := square_integral b svd hr (F.kernel_mem (G.frozen a) hd)
  rw [← hb.constant a ha]
  refine hs.congr_fun fun i => ?_
  have he := F.spectral (V a) (G.frozen a) hd (show 0 < 2 by decide) i
  rw [← F.semigroup_nat _ _ _ hd.le,Nat.cast_ofNat,two_mul] at he
  unfold d at he
  rw [add_halves] at he
  exact he

def sewn (svd : RealSVD μ) {hR : 0 < R} (hb : G.Scalars T hR)
    (b : HilbertBasis I ℂ (H μ)) : G.Collars R T := by
  obtain ⟨h₁,_,h₃⟩ := collar_lengths hR
  have hl : 0 < leftCut R := by linarith [halfTime_pos hR]
  have hr : rightCut R < halfTime R := by linarith [halfTime_pos hR]
  let L := (svd _ _ (F.represents G.profile hl) (F.kernel_mem G.profile hl)).1.some
  let Y := (svd _ _ (F.represents G.profile hr) (F.kernel_mem G.profile hr)).2.some
  exact G.collars hR b L Y hb.rising

end Flow.Regular
end

omit [IsProbabilityMeasure μ] in
theorem basis_countable [TopologicalSpace.SeparableSpace (H μ)] {I : Type}
    (b : HilbertBasis I ℂ (H μ)) : Countable I := by
  let s := fun i => Metric.ball (b i) (1/2 : ℝ)
  have hd : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have h : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),b.orthonormal.2 hij]
      simp [b.orthonormal.norm_eq_one]
      norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num))

namespace OU.Transform

variable [NeZero (Module.finrank ℂ E)] {e : OrthonormalBasis (Index E) ℂ E}
  (T : Transform P e) {R : ℝ} {D : Traces}

/-- From the Gaussian isometry, single-slice regularity, general SVD
and the scalar periodic identifications to the exact pressure interface. -/
def pressureInput {V : ℝ → Energy T.S} (G : SliceProfile V) (hR : P.radius = R)
    (svd : RealSVD OU.μ) (hs : (G.regular T.F).Scalars D (hR ▸ P.positive)) :
    LoopInput (H OU.μ) R D (rotateOp T.J) := by
  let b := (exists_hilbertBasis ℂ (H OU.μ)).choose_spec.choose
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : Countable _ := basis_countable b
  exact T.input G hR (Flow.Regular.constantTrace b (G.regular T.F) svd hs)
    ((G.regular T.F).sewn svd hs b)

end OU.Transform

end Ordered.MeridianApprox.FreeIntervals
end
