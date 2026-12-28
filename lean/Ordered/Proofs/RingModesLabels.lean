-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesRealization
public import Ordered.Proofs.LongitudeBoundTime
public import Ordered.Proofs.RingModesData

/-!
# The normalized parameter measure for the two periods
Half-open labels
ensure every representative is in range. Doubling stretches time and
volume, without changing the underlying probability space.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory
open scoped ENNReal

def uniform (b : ℝ) : Measure (Set.Ico (0:ℝ) b) :=
  ENNReal.ofReal (1/b) • (volume : Measure ℝ).comap Subtype.val

theorem uniform_map (b : ℝ) :
    (uniform b).map Subtype.val = ENNReal.ofReal (1/b) • volume.restrict (Set.Icc 0 b) := by
  rw [uniform, Measure.map_smul _ measurable_subtypeVal.aemeasurable, map_comap_subtypeVal measurableSet_Ico,
    restrict_Ico_eq_restrict_Icc]

theorem uniform_prob {b : ℝ} (hb : 0 < b) : IsProbabilityMeasure (uniform b) := by
  constructor
  have hm := congrArg (fun μ : Measure ℝ => μ Set.univ) (uniform_map b)
  simp only [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ,
    smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,sub_zero] at hm
  rw [hm, ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one]

namespace Model

variable {n : ℕ} {R b : ℝ} (P : Model n R b)

def ringProb : Measure (Fin n) :=
  Measure.sum fun i => ENNReal.ofReal (P.data.w i / (2*R^2)) • Measure.dirac i

instance prob_ring : IsProbabilityMeasure P.ringProb := by
  have hr := P.pos
  have hn : 0 < n := by have := P.rings; omega
  constructor
  rw [ringProb, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  change (∑ i : Fin n, ENNReal.ofReal (weight R i / (2*R^2))) = 1
  have he (i : Fin n) (_ : i ∈ univ) : 0 ≤ weight R i / (2*R^2) :=
    div_nonneg (weight_pos hr _).le (by positivity)
  rw [← ENNReal.ofReal_sum_of_nonneg he, ← Finset.sum_div, total R hn,
    div_self (by positivity), ENNReal.ofReal_one]

theorem ring_value (i : Fin n) :
    P.ringProb.real {i} = weight R i / (2*R^2) := by
  rw [measureReal_def, ringProb, Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton i),
    Set.indicator,Set.mem_singleton_iff,Pi.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true]
  exact ENNReal.toReal_ofReal (div_nonneg (weight_pos P.pos i).le
    (by positivity : 0 ≤ 2*R^2))

def labels : Measure (Labels n b) :=
  P.ringProb.prod ((uniform b).prod (uniform (2*π)))

instance prob_labels : IsProbabilityMeasure P.labels := by
  let _ := uniform_prob P.period
  let _ := uniform_prob (by positivity : 0 < 2*π)
  unfold labels
  infer_instance

def labelLaw : ProbabilityMeasure (Labels n b) := ⟨P.labels, P.prob_labels⟩

theorem uniformTime : Row.UniformTime P.labels P.data.time b := by
  let _ := uniform_prob P.period
  let _ := uniform_prob (by positivity : 0 < 2*π)
  refine ⟨P.period,measurable_subtypeVal.comp measurable_snd.fst,
    fun t => Set.Ico_subset_Icc_self (P.time_range t),?_⟩
  change P.labels.map (Subtype.val ∘ Prod.fst ∘ Prod.snd) = _
  rw [labels, ← Measure.map_map measurable_subtypeVal (measurable_fst.comp measurable_snd),
    ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_fst_prod,measure_univ,one_smul,uniform_map]

theorem doubledTime : Row.Time P.labels P.data.double.time (2*b) :=
  Row.Time.double P.uniformTime.time

end Model

end Ordered.RingModes
