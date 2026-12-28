-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxGap
public import Ordered.Proofs.LineOperator
public import Ordered.Proofs.MeridianApproxGaussian

/-! Section 22. Gaussian slice and finite step data. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings
variable {Ω E ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {d κ : ℝ}

section Line

/-- An untwisted line interval only has to be identified on rectangles.
The density power strictly above two comes from its oscillator coordinates. -/
def ofLine {Λ : Type} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
    (L : LineOperator.Line ν μ) {A : Op μ}
    (rect : ∀ s t (hs : MeasurableSet s) (ht : MeasurableSet t),
      ⟪ind μ hs,A (ind μ ht)⟫_ℂ = (ν.real (L.x ⁻¹' (s ×ˢ t)) : ℂ)) :
    FreeKernel A := by
  have h : Joint (ν.map L.x) A := by
    refine ⟨L.law.ac,fun s t hs ht => ?_⟩
    rw [rect s t hs ht,Measure.real, Measure.real,Measure.map_apply L.meas (hs.prod ht)]
  exact ⟨L.law.free, h.represents.rows, ENNReal.ofReal L.spectrum.power,
    by simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith [L.spectrum.two_lt] :
      0 < L.spectrum.power)).mpr L.spectrum.two_lt,
    ENNReal.ofReal_ne_top,L.free_moment⟩

end Line

/-- A fixed slice and its half-smears. Only the ordinary line gaps are
inputs. Smoothing at complex shifts is not assumed. -/
structure Slice (P : Rings E) (μ : Measure Ω) (ι : Type) where
  J : Space E ≃ₗᵢ[ℂ] H μ
  X : ι → Ω → ℝ
  gaussian : Gaussian μ X
  θ : Ω → Ω
  reflect : MeasurePreserving θ μ μ
  α : ℝ → Ω → Ω
  preserves : ∀ t, MeasurePreserving (α t) μ μ
  rotate : ∀ t v, ⇑(rotateOp J t v) =ᵐ[μ] v ∘ α t
  kernel : ∀ d (hd : 0 < d), FreeKernel (untwisted P J hd)

namespace Slice
variable (S : Slice P μ ι)

def gain (hd : 0 < d) (hk : |κ| < 1) : Gain (gap P S.J hd hk) :=
  twistedGain P S.J hd hk (S.kernel _ (shorter hd hk))

abbrev Half := {f : Ω → ℝ // Poly S.X f}

def rate (hd : 0 < d) (hk : |κ| < 1) := (S.gain hd hk).exponent

/-- Polynomials are not assumed to be rotation invariant. -/
def polyWeight (hd : 0 < d) (hk : |κ| < 1) (Y : S.Half) :
    Lp ℝ (S.gain hd hk).exponent μ :=
  ((Y.property.good S.gaussian).mem _ (S.gain hd hk).exponent_ne_top).toLp _

theorem polyWeight_ae (hd : 0 < d) (hk : |κ| < 1) (Y : S.Half) :
    ⇑(S.polyWeight hd hk Y) =ᵐ[μ] Y.val := MemLp.coeFn_toLp _

/-- A step has positive gaps on both sides, of possibly different
lengths. Only the limiting full weight needs rotation invariance. -/
structure Step (S : Slice P μ ι) where
  left : ℝ
  right : ℝ
  lpos : 0 < left
  rpos : 0 < right
  half : Ω → ℝ
  measurable : Measurable[generated S.X] half
  moments : ∀ p [Fact (1 ≤ p)], p ≠ ∞ → MemLp half p μ
  invariant : ∀ t, doubled S.θ half ∘ S.α t =ᵐ[μ] doubled S.θ half

end Slice

end Ordered.MeridianApprox
end
