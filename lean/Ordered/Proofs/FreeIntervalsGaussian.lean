-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsModes
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! §22. Real Gaussian readings of the line, with either choice of
meridional reflection and with arbitrary deterministic rotations. -/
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

def mirror (S : Slice P μ ι) (b : Bool) : Ω → Ω := if b then S.θ else id

omit [IsProbabilityMeasure μ] in
theorem mirror_preserves (S : Slice P μ ι) (b : Bool) :
    MeasurePreserving (mirror S b) μ μ := by
  cases b
  · exact MeasurePreserving.id _
  · exact S.reflect

def vector (S : Slice P μ ι) (b : Bool) (i : ι) : H μ :=
  (((S.gaussian.mem i 2 (by norm_num)).comp_measurePreserving
    (mirror_preserves S b)).ofReal).toLp _

omit [IsProbabilityMeasure μ] in
theorem vector_ae (S : Slice P μ ι) (b : Bool) (i : ι) :
    ⇑(vector S b i) =ᵐ[μ] fun x => (S.X i (mirror S b x) : ℂ) :=
  MemLp.coeFn_toLp _

namespace Flow

variable (F : Flow S ν)

def read (b : Bool) (i : ι) (t r : ℝ) (ω : Λ) := S.X i (mirror S b (S.α r (F.x t ω)))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem read_meas (b : Bool) (i : ι) (t r : ℝ) : Measurable (F.read b i t r) :=
  (S.gaussian.meas i).comp ((mirror_preserves S b).measurable.comp
    ((S.preserves r).measurable.comp (F.stationary t).measurable))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem read_mean (h : ∀ i, (∫ x, S.X i x ∂μ) = 0)
    (b : Bool) (i : ι) (t r : ℝ) : (∫ x, F.read b i t r x ∂ν) = 0 := by
  have hm := (mirror_preserves S b).comp ((S.preserves r).comp (F.stationary t))
  have he := integral_map hm.measurable.aemeasurable (μ := ν)
    (S.gaussian.meas i).aestronglyMeasurable
  rw [hm.map_eq,h] at he
  exact he.symm

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem read_ae (b : Bool) (i : ι) (t r : ℝ) :
    ⇑(F.pull t (rotateOp S.J r (vector S b i))) =ᵐ[ν]
      fun ω => (F.read b i t r ω : ℂ) := by
  have he := (S.rotate r (vector S b i)).trans
    ((S.preserves r).quasiMeasurePreserving.ae_eq_comp (vector_ae S b i))
  exact (F.pull_ae t _).trans ((F.stationary t).quasiMeasurePreserving.ae_eq_comp he)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem read_cov (h : ∀ i, (∫ x, S.X i x ∂μ) = 0) (b c : Bool) (i j : ι) (t s r q : ℝ) :
    (ProbabilityTheory.covariance (F.read b i t r) (F.read c j s q) ν : ℂ) =
      ⟪F.pull t (rotateOp S.J r (vector S b i)), F.pull s (rotateOp S.J q (vector S c j))⟫_ℂ := by
  rw [ProbabilityTheory.covariance,F.read_mean h,F.read_mean h,← integral_complex_ofReal,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.read_ae b i t r,F.read_ae c j s q] with x hx hy
  simp only [RCLike.inner_apply',hx,hy,sub_zero,Complex.ofReal_mul,Complex.conj_ofReal]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem same_inner (a r : ℝ) (u v : H μ) :
    ⟪F.pull a (rotateOp S.J r u),F.pull a (rotateOp S.J r v)⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [(F.pull a).inner_map_map,L2.inner_def,L2.inner_def]
  have hm : Measurable (fun x => ⟪u x,v x⟫_ℂ) :=
    (Lp.stronglyMeasurable u).measurable.inner (Lp.stronglyMeasurable v).measurable
  have he := integral_map (S.preserves r).measurable.aemeasurable (μ := μ)
    hm.aestronglyMeasurable
  rw [(S.preserves r).map_eq] at he
  refine (integral_congr_ae ?_).trans he.symm
  filter_upwards [S.rotate r u,S.rotate r v] with x hx hy
  rw [hx,hy]
  rfl

/-- A single centered Gaussian process suffices, with no covariance input. -/
structure GaussianReadings (F : Flow S ν) : Prop where
  mean : ∀ i, (∫ x, S.X i x ∂μ) = 0
  law : IsGaussianProcess
    (fun p : Bool × ι × ℝ × ℝ => F.read p.1 p.2.1 p.2.2.1 p.2.2.2) ν

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem GaussianReadings.joint {F : Flow S ν} (G : F.GaussianReadings)
    {I : Type} [Fintype I] (i : I → ι) (t r : I → ℝ) :
    HasGaussianLaw (fun ω => (fun j => F.read true (i j) (t j) (r j) ω,
      fun j => F.read false (i j) (t j) (r j) ω)) ν := by
  let f : Bool × I → Bool × ι × ℝ × ℝ := fun j => (j.1,i j.2,t j.2,r j.2)
  let A := (Finset.univ : Finset (Bool × I))
  let L (b : Bool) : (A → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj ⟨(b,j),Finset.mem_univ _⟩
  exact ((G.law.comp_right f).hasGaussianLaw A).map ((L true).prod (L false))

end Flow

end Ordered.MeridianApprox.FreeIntervals
end
