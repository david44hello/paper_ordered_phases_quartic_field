-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineOperatorConvergence
public import Ordered.Proofs.LineOperatorStationary
public import Ordered.Proofs.LineOperatorSewing
public import Ordered.Proofs.LineOperatorStrong
public import Ordered.Proofs.LineOperatorMarkov
public import Ordered.Proofs.LineOperatorTrace

/-! Section 22. Positive line kernels at fixed rings.

`Line.stationary` starts with one free marginal, the standardized
Gaussian endpoint modes generating the slice sigma field, their
two-slice covariance, and the frequency gap and growth estimates.
The diagonal basis, density martingale and endpoint moment are derived.
`Line.convergence` needs convergence of the path multipliers in one
finite exponent, specified by `Line.exponent`. Construction of the
Wick weights and the reflection argument are separate.

For adjacent intervals `Law.compose` uses multiplication of the weights
and the free Markov property. `Line.split_convergence` controls the trace
norm of these products. `Law.periodic_trace` concerns the loop constructed
from conditional bridges. Identifying this loop with a given physical
periodic law requires the free periodic Gaussian identification.
`Strong.from_line` treats constant profiles under doubling, boundedness
on lengths one to two, free weak continuity on bounded tests and L¹
convergence of the weight to one. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate
namespace Ordered.LineOperator
open SlabTransfer

open Oscillator

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {μ : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

/-- The endpoint map on the free line and its real Gaussian modes.
No density, interval operator or moment of the density is an input. -/
structure Line (P : Measure Ω) (μ : Measure X) where
  x : Ω → X × X
  meas : Measurable x
  spectrum : Spectrum
  coordinates : Coordinates (μ.prod μ) (P.map x) spectrum

namespace Line
variable (L : Line P μ) (w v : Weight P)

/-- Construct a line interval directly from the standardized Gaussian
harmonics at the endpoints and their covariance across the interval. -/
def ofModes (x : Ω → X × X) (mx : Measurable x)
    (F : Frequencies) {d : ℝ} (hd : 0 < d)
    (u v : ℕ → X × X → ℝ) (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k))
    (hgen : (⨆ k, MeasurableSpace.comap (u k) inferInstance ⊔
      MeasurableSpace.comap (v k) inferInstance) = (inferInstance : MeasurableSpace (X × X)))
    (h₀ : Modes (μ.prod μ) u v (fun _ => 0))
    (h₁ : Modes (P.map x) u v (fun k => Real.exp (-d * F.ω k))) :
    Line P μ :=
  have : IsProbabilityMeasure (P.map x) :=
    (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr inferInstance
  ⟨x,mx,F.spectrum hd,of_modes F hd hu hv hgen h₀ h₁⟩

/-- One generating coordinate family on the slice. For the free line
only its left marginal and the raw two-slice Gaussian covariance enter. -/
def stationary (x : Ω → X × X) (mx : Measurable x)
    (hs : (P.map x).map Prod.fst = μ) (F : Frequencies) {d : ℝ} (hd : 0 < d)
    (z : ℕ → X → ℝ) (hz : ∀ k, Measurable (z k))
    (hgen : (⨆ k, MeasurableSpace.comap (z k) inferInstance) = (inferInstance : MeasurableSpace X))
    (h : Modes (P.map x) (fun k => z k ∘ Prod.fst) (fun k => z k ∘ Prod.snd)
      (fun k => Real.exp (-d * F.ω k))) : Line P μ :=
  ofModes x mx F hd (fun k => z k ∘ Prod.fst) (fun k => z k ∘ Prod.snd)
    (fun k => (hz k).comp measurable_fst) (fun k => (hz k).comp measurable_snd)
    (pair_gen hz hgen) (independent_modes hz hs h) h

def law : Law P μ :=
  have : IsProbabilityMeasure (P.map L.x) :=
    (Measure.isProbabilityMeasure_map_iff L.meas.aemeasurable).mpr inferInstance
  ⟨L.x,L.meas,L.coordinates.result.1⟩

theorem free_moment :
    MemLp L.law.free (ENNReal.ofReal L.spectrum.power) (μ.prod μ) := by
  have : IsProbabilityMeasure (P.map L.x) :=
    (Measure.isProbabilityMeasure_map_iff L.meas.aemeasurable).mpr inferInstance
  exact L.coordinates.result.2

theorem free_two : MemLp L.law.free 2 (μ.prod μ) :=
  L.free_moment.mono_exponent (by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal L.spectrum.two_lt.le)

def q := Real.conjExponent (L.spectrum.power - 1)
def exponent := ENNReal.ofReal (2 * L.q)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem conjugate : Real.HolderConjugate (L.spectrum.power - 1) L.q :=
  Real.HolderConjugate.conjExponent (by linarith [L.spectrum.two_lt])

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem exponent_finite : 2 < L.exponent ∧ L.exponent < ∞ := by
  have hq := L.conjugate.symm.lt
  have h : (2:ℝ) < 2 * L.q := by linarith
  exact ⟨by simpa only [exponent, ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 2 * L.q)).mpr h,
    ENNReal.ofReal_lt_top⟩

theorem moment : MemLp L.law.free
    (ENNReal.ofReal ((L.spectrum.power - 1) + 1)) (μ.prod μ) := by
  rw [sub_add_cancel]
  exact L.free_moment

def operator (hw : MemLp w.W L.exponent P) : H μ →L[ℂ] H μ :=
  L.law.operator w L.conjugate L.moment hw

variable (hw : MemLp w.W L.exponent P) (hv : MemLp v.W L.exponent P)

include hw in
theorem kernel_mem : MemLp (L.law.kernel w) 2 (μ.prod μ) :=
  L.law.kernel_mem w L.conjugate L.moment hw

theorem represents : Represents (L.law.kernel w) (L.operator w hw) :=
  L.law.represents w L.conjugate L.moment hw

theorem matrix (u v : H μ) :
    ⟪u,L.operator w hw v⟫_ℂ =
      ∫ ω, (w.W ω : ℂ) * (conj (u (L.x ω).1) * v (L.x ω).2) ∂P :=
  L.law.matrix w L.conjugate L.moment hw u v

theorem joint : Joint (w.weighted.map L.x) (L.operator w hw) :=
  L.law.joint w L.conjugate L.moment hw

theorem norm_sub :
    ‖L.operator w hw - L.operator v hv‖ ≤
      Real.sqrt (eLpNorm (L.law.free ∘ L.x) (ENNReal.ofReal (L.spectrum.power-1)) P).toReal *
        (eLpNorm (w.W - v.W) L.exponent P).toReal :=
  L.law.norm_sub w v L.conjugate L.moment hw hv

/-- The same convergence on path weights gives Hilbert–Schmidt and
operator norm convergence. The limit is an actual positive transfer. -/
theorem convergence {ι : Type} {a : Filter ι} (u : ι → Weight P)
    (hu : ∀ k, MemLp (u k).W L.exponent P)
    (ht : Tendsto (fun k => eLpNorm ((u k).W - w.W) L.exponent P) a (𝓝 0)) :
    Tendsto (fun k => HS.size μ (L.law.kernel (u k) - L.law.kernel w)) a (𝓝 0) ∧
    Tendsto (fun k => L.operator (u k) (hu k)) a (𝓝 (L.operator w hw)) :=
  L.law.convergence w L.conjugate L.moment hw u hu ht

section Split
variable {Ψ : Type} [MeasurableSpace Ψ] {Q : Measure Ψ} [IsProbabilityMeasure Q]
  (R : Line Q μ) (b : Weight Q) (hb : MemLp b.W R.exponent Q)

theorem split_trace_finite :
    HS.traceNorm (L.operator w hw * R.operator b hb) < ∞ :=
  HS.trace_finite (L.represents w hw) (R.represents b hb) (L.kernel_mem w hw) (R.kernel_mem b hb)

/-- A fixed positive split and weight approximations on each part
give convergence in the trace norm on the whole interval. -/
theorem split_convergence {ι : Type} {a : Filter ι} (u : ι → Weight P) (y : ι → Weight Q)
    (hu : ∀ k, MemLp (u k).W L.exponent P)
    (hy : ∀ k, MemLp (y k).W R.exponent Q)
    (ht : Tendsto (fun k => eLpNorm ((u k).W - w.W) L.exponent P) a (𝓝 0))
    (hs : Tendsto (fun k => eLpNorm ((y k).W - b.W) R.exponent Q) a (𝓝 0)) :
    Tendsto (fun k => HS.traceNorm (L.operator (u k) (hu k) * R.operator (y k) (hy k) -
      L.operator w hw * R.operator b hb)) a (𝓝 0) :=
  HS.trace_convergence (L.represents w hw) (R.represents b hb)
    (L.kernel_mem w hw) (R.kernel_mem b hb)
    (fun k => L.represents _ (hu k)) (fun k => R.represents _ (hy k))
    (fun k => L.kernel_mem _ (hu k)) (fun k => R.kernel_mem _ (hy k))
    (L.convergence w hw u hu ht).1 (R.convergence b hb y hy hs).1

end Split
end Line
end Ordered.LineOperator
end
