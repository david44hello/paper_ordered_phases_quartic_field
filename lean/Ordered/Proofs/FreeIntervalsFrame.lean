-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsEndpoint

/-! §22. The ordinary Mehler process and generating standardized coordinates
supply the slice kernel, the moment above two and the filtered flow. -/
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

open ProbabilityTheory

/-- Number the real sine and cosine oscillators in blocks. The harmonic
bound includes the zero mode. -/
structure Enumeration (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  k : ℕ → ℤ
  index : ℕ → Index E
  size : ℕ
  pos : 0 < size
  lower : ∀ i, ((i / size : ℕ) : ℝ) ≤ |(k i : ℝ)|

def Enumeration.frequencies (P : Rings E) (N : Enumeration E) : Oscillator.Frequencies :=
  Oscillator.Frequencies.of_blocks P.radius N.size P.positive N.pos
    (fun i => P.omega (N.k i) (N.index i)) (fun i => P.one_le (N.k i) (N.index i))
    (fun i => (div_le_div_of_nonneg_right (N.lower i) P.positive.le).trans (P.frequency _ _))

/-- The standard free-line data before putting a kernel on the slice.
The regression field is the ordinary second-quantization Mehler theorem. -/
structure Mehler (P : Rings E) (ν : Measure Λ) (μ : Measure Ω) where
  J : Space E ≃ₗᵢ[ℂ] H μ
  x : ℝ → Λ → Ω
  stationary : ∀ t, MeasurePreserving (x t) ν μ
  past : ℝ → MeasurableSpace Λ
  sub : ∀ t, past t ≤ mΛ
  mono : Monotone past
  adapted : ∀ t, Measurable[past t] (x t)
  regress : ∀ a b (h : a < b) (v : H μ),
    ν[(⇑v ∘ x b) | past a] =ᵐ[ν] untwisted P J (sub_pos.mpr h) v ∘ x a
  N : Enumeration E
  z : ℕ → Ω → ℝ
  meas : ∀ k, Measurable (z k)
  generates : (⨆ k, MeasurableSpace.comap (z k) inferInstance) =
    (inferInstance : MeasurableSpace Ω)
  modes : ∀ d : ℝ, 0 < d →
    Oscillator.Modes (ν.map (fun ω => (x 0 ω,x d ω)))
      (fun k => z k ∘ Prod.fst) (fun k => z k ∘ Prod.snd)
      (fun k => Real.exp (-d * P.omega (N.k k) (N.index k)))

namespace Mehler
variable (L : Mehler P ν μ) {d : ℝ}

def line (hd : 0 < d) : Line ν μ :=
  Line.stationary (fun ω => (L.x 0 ω,L.x d ω))
    ((L.stationary 0).measurable.prodMk (L.stationary d).measurable)
    (by rw [Measure.map_map measurable_fst
          ((L.stationary 0).measurable.prodMk (L.stationary d).measurable)]
        exact (L.stationary 0).map_eq)
    (L.N.frequencies P) hd L.z L.meas L.generates (L.modes d hd)

/-- The rectangle tests for the untwisted kernel follow by conditioning
a single final indicator on the past at time zero. -/
theorem rect (hd : 0 < d) (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ⟪ind μ hs,untwisted P L.J hd (ind μ ht)⟫_ℂ =
      (ν.real ((L.line hd).x ⁻¹' (s ×ˢ t)) : ℂ) := by
  let v := ind μ ht
  let u := untwisted P L.J hd v
  have hx := L.stationary 0
  have hy := L.stationary d
  have he : ν[(⇑v ∘ L.x d) | L.past 0] =ᵐ[ν] ⇑u ∘ L.x 0 := by
    simpa only [sub_zero] using L.regress 0 d hd v
  have hi := hy.integrable_comp_of_integrable ((Lp.memLp v).integrable (by norm_num))
  have hq := (Lp.aestronglyMeasurable u (μ := μ)).mono_ac
    hx.quasiMeasurePreserving.absolutelyContinuous
  change ⟪ind μ hs,u⟫_ℂ = _
  rw [ind_inner hs]
  have hmap := setIntegral_map hs hq hx.measurable.aemeasurable
  rw [hx.map_eq] at hmap
  rw [hmap]
  have hh := setIntegral_condExp (L.sub 0) hi (L.adapted 0 hs)
  rw [setIntegral_congr_ae (hx.measurable hs)
    (he.mono fun ω hω _ => hω)] at hh
  refine hh.trans ?_
  have h₂ := hy.quasiMeasurePreserving.ae_eq_comp
    (show ⇑v =ᵐ[μ] t.indicator (fun _ => (1:ℂ)) from indicatorConstLp_coeFn)
  let A := (L.line hd).x ⁻¹' (s ×ˢ t)
  have hm : MeasurableSet A := (L.line hd).meas (hs.prod ht)
  have e : (∫ ω, A.indicator (fun _ => (1:ℂ)) ω ∂ν) = (ν.real A : ℂ) := by
    rw [integral_indicator hm,setIntegral_const]; simp
  rw [← integral_indicator (hx.measurable hs)]
  refine (integral_congr_ae ?_).trans e
  filter_upwards [h₂] with ω hω
  have ha : ω ∈ A ↔ L.x 0 ω ∈ s ∧ L.x d ω ∈ t := Iff.rfl
  simp only [Function.comp_apply] at hω
  by_cases h : L.x 0 ω ∈ s <;> by_cases k : L.x d ω ∈ t <;>
    simp [ha,h,k,Function.comp_apply,hω]

def kernel (hd : 0 < d) : FreeKernel (untwisted P L.J hd) :=
  ofLine (L.line hd) (L.rect hd)

/-- The spatial operations on a single slice. -/
structure Spatial (L : Mehler P ν μ) (ι : Type) where
  X : ι → Ω → ℝ
  measurable : ∀ i, Measurable (X i)
  gaussian : IsGaussianProcess X μ
  θ : Ω → Ω
  reflect : MeasurePreserving θ μ μ
  α : ℝ → Ω → Ω
  preserves : ∀ t, MeasurePreserving (α t) μ μ
  rotate : ∀ t v, ⇑(rotateOp L.J t v) =ᵐ[μ] v ∘ α t

def slice (A : L.Spatial ι) : Slice P μ ι where
  J := L.J
  X := A.X
  gaussian := Gaussian.of_process A.measurable A.gaussian
  θ := A.θ
  reflect := A.reflect
  α := A.α
  preserves := A.preserves
  rotate := A.rotate
  kernel _ hd := L.kernel hd

def flow (A : L.Spatial ι) : Flow (L.slice A) ν :=
  ⟨L.x,L.stationary,L.past,L.sub,L.mono,L.adapted,L.regress⟩

end Mehler

end Ordered.MeridianApprox.FreeIntervals
end
