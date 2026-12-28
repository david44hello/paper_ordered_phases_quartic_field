-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsContinuity

/-! §22. A slice criterion and its passage to continuous free paths. -/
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

section
def lower (f : Lp ℝ 2 ν) : Lp ℝ 1 ν := ((Lp.memLp f).mono_exponent one_le_two).toLp _

theorem lower_ae (f : Lp ℝ 2 ν) : ⇑(lower f) =ᵐ[ν] f := MemLp.coeFn_toLp _

theorem lower_continuous : Continuous (lower (ν := ν)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,Lp.dist_def,Lp.dist_def,
    eLpNorm_congr_ae ((lower_ae f).sub (lower_ae g))]
  exact ENNReal.toReal_mono ((Lp.memLp f).sub (Lp.memLp g)).eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

end

def potential (V : Energy S) (x : Ω) := V.V x + V.V (S.θ x)

omit [IsProbabilityMeasure μ] in
theorem measurable_potential (V : Energy S) : Measurable (potential V) := by
  have hm := V.measurable.mono (generated_le S.gaussian) le_rfl
  exact hm.add (hm.comp S.reflect.measurable)

/-- One-slice L² continuity and uniform bounds on compact parameter ranges. -/
structure SliceProfile (V : ℝ → Energy S) where
  u : ℝ → H μ
  version : ∀ s, ⇑(u s) =ᵐ[μ] fun x => (potential (V s) x : ℂ)
  continuous : Continuous u
  tail : ∀ a b d : ℝ, 0 < d → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s ∈ Icc a b, eLpNorm ((V s).full d) p μ ≤ C

def SliceProfile.regular {V : ℝ → Energy S} (D : SliceProfile V) (F : Flow S ν) :
    F.Regular V where
  f s t := lower (Complex.reCLM.compLpL 2 ν (F.pull t (D.u s)))
  version s t := by
    filter_upwards [lower_ae (Complex.reCLM.compLpL 2 ν (F.pull t (D.u s))),
      Complex.reCLM.coeFn_compLpL (F.pull t (D.u s)), F.pull_ae t (D.u s),
      (F.stationary t).quasiMeasurePreserving.ae_eq_comp (D.version s)] with ω hx hy hz hu
    simp only [Function.comp_apply] at hu hz
    rw [hx,hy,hz,hu]
    exact Complex.ofReal_re _
  continuous := lower_continuous.comp ((Complex.reCLM.compLpL 2 ν).continuous.comp
    (F.continuous_joint D.continuous))
  tail a b d hd p hp ht := by
    obtain ⟨C,hC,hb⟩ := D.tail a b d hd p hp ht
    refine ⟨C,hC,fun s hs t => ?_⟩
    have hm : Measurable ((V s).full d) :=
      (measurable_const.mul (measurable_potential (V s))).exp
    exact (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (F.stationary t)).trans_le
      (hb s hs)

end Ordered.MeridianApprox.FreeIntervals
end
