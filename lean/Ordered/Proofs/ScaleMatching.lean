-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkProjective
public import Ordered.Proofs.Scale
public import Aesop.Main
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init

/-! Matching charts by testing at a fixed smoothing scale. A limit
for the unsmoothed fields is constructed, without assuming tightness or
a limiting distribution on an infinite-dimensional space. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Ordered.ScaleMatching

variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]

def UnitTest (f : X → ℝ) : Prop :=
  (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ ∀ x y, |f x - f y| ≤ dist x y

omit [MeasurableSpace X] [BorelSpace X] in
theorem UnitTest.lip {f : X → ℝ} (h : UnitTest f) : LipschitzWith 1 f := by
  rw [lipschitzWith_iff_dist_le_mul]
  simpa only [Real.dist_eq, NNReal.coe_one,one_mul] using h.2

theorem UnitTest.integrable {f : X → ℝ} (h : UnitTest f) (ν : ProbabilityMeasure X) :
    Integrable f ν.toMeasure :=
  Integrable.of_bound h.lip.continuous.measurable.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h.1 x).1]; exact (h.1 x).2)

def avg (ν : ProbabilityMeasure X) (f : X → ℝ) := ∫ x, f x ∂ν.toMeasure

def Near (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X) (δ : ℝ) : Prop :=
  ∀ f, UnitTest f → ∀ᶠ j in atTop, |avg (μ j) f - avg ν f| ≤ δ

def Share (μ ν : ℕ → ProbabilityMeasure X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ τ, Near μ τ δ ∧ Near ν τ δ

def ramp (R : ℝ) (x : X) := min 1 (max 0 (‖x‖ - R))

omit [MeasurableSpace X] [BorelSpace X] in
theorem test_ramp (R : ℝ) : UnitTest (ramp (X := X) R) := by
  constructor
  · intro x
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · have h (x y : X) : ramp R x - ramp R y ≤ dist x y := by
      have hn : ‖x‖ - ‖y‖ ≤ dist x y := by
        rw [dist_eq_norm]; exact norm_sub_norm_le _ _
      have h₀ : 0 ≤ dist x y := dist_nonneg
      unfold ramp
      rw [sub_le_iff_le_add, add_min, le_min_iff]
      refine ⟨(min_le_left _ _).trans (by linarith), (min_le_right _ _).trans ?_⟩
      exact max_le (add_nonneg h₀ (le_max_left _ _)) (by linarith [le_max_right (0:ℝ) (‖y‖ - R)])
    intro x y
    exact abs_sub_le_iff.mpr ⟨h x y,(h y x).trans_eq (dist_comm _ _)⟩

theorem ramp_limit (ν : ProbabilityMeasure X) :
    Tendsto (fun R => avg ν (ramp R)) atTop (𝓝 0) := by
  have h (x : X) : Tendsto (fun R => ramp R x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ‖x‖] with R hR
    rw [ramp,max_eq_left (sub_nonpos.mpr hR),min_eq_right zero_le_one]
  have hl := tendsto_integral_filter_of_dominated_convergence (μ := ν.toMeasure)
    (F := fun R : ℝ => ramp R) (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (Eventually.of_forall fun R => ((test_ramp R).integrable ν).aestronglyMeasurable)
    (Eventually.of_forall fun R => ae_of_all _ fun x => by
      have hx := (test_ramp R).1 x
      rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
      exact hx.2)
    (integrable_const _) (ae_of_all _ h)
  simpa only [avg, integral_zero] using hl

theorem tail (ν : ProbabilityMeasure X) (R : ℝ) :
    ν.toMeasure {x | R < ‖x‖} ≤ ENNReal.ofReal (avg ν (ramp (R-1))) := by
  have h := test_ramp (X := X) (R-1)
  have hb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (h.1 x).1)
    (h.integrable ν) 1
  rw [one_mul] at hb
  have h' := ENNReal.ofReal_le_ofReal hb
  rw [ofReal_measureReal] at h'
  refine (measure_mono ?_).trans h'
  intro x hx
  exact le_min le_rfl ((show 1 ≤ ‖x‖ - (R-1) by linarith [show R < ‖x‖ from hx]).trans
    (le_max_right _ _))

variable {μ ν : ℕ → ProbabilityMeasure X}

theorem Share.tight [ProperSpace X] (h : Share μ ν) :
    IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range μ) := by
  rw [← range_comp]
  have : ∀ j, IsFiniteMeasure ((ProbabilityMeasure.toMeasure ∘ μ) j) :=
    fun j => inferInstanceAs (IsFiniteMeasure (μ j).toMeasure)
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge bot_le ha).elim,?_⟩
  intro ε hε
  have he : Tendsto (fun b : ℝ => ENNReal.ofReal (2*b)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hb : Tendsto (fun b : ℝ => 2*b) (𝓝[>] (0:ℝ)) (𝓝 (2*0)) :=
      tendsto_const_nhds.mul nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal hb
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hlt⟩ := (hpos.and (he.eventually_lt_const hε)).exists
  obtain ⟨τ,hτ,_⟩ := h δ hδ
  have ht : Tendsto (fun R : ℝ => R - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro y
    filter_upwards [eventually_ge_atTop (y+1)] with R hR using by linarith
  have hr := (ramp_limit τ).comp ht
  filter_upwards [hr.eventually_lt_const hδ] with R hR
  apply lt_of_le_of_lt _ hlt
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hτ _ (test_ramp (R-1))] with j hj
  refine (tail (μ j) R).trans (ENNReal.ofReal_le_ofReal ?_)
  change avg τ (ramp (R-1)) < δ at hR
  linarith [le_abs_self (avg (μ j) (ramp (R-1)) - avg τ (ramp (R-1)))]

theorem weak_of_tests {τ : ProbabilityMeasure X}
    (h : ∀ f, UnitTest f → Tendsto (fun j => avg (μ j) f) atTop (𝓝 (avg τ f))) :
    Tendsto μ atTop (𝓝 τ) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  have h₀ : 0 ≤ C := (dist_nonneg.trans (hC 0 0))
  have hl : 0 ≤ (L : ℝ) := L.coe_nonneg
  let b := 2*C + (L:ℝ) + 1
  have hb : 0 < b := by unfold b; linarith
  let v := fun x => (f x - f 0 + C) / b
  have hv : UnitTest v := by
    constructor
    · intro x
      have hx := hC x 0
      rw [Real.dist_eq,abs_le] at hx
      refine ⟨div_nonneg (by linarith) hb.le,(div_le_iff₀ hb).mpr ?_⟩
      unfold b
      linarith
    · intro x y
      have hx := hL.dist_le_mul x y
      rw [Real.dist_eq] at hx
      unfold v
      rw [← sub_div,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,
        abs_div,abs_of_pos hb,div_le_iff₀ hb,mul_comm (dist x y)]
      exact hx.trans (mul_le_mul_of_nonneg_right (by unfold b; linarith) dist_nonneg)
  have hid (ρ : ProbabilityMeasure X) : (∫ x, f x ∂ρ.toMeasure) = b * avg ρ v + (f 0 - C) := by
    have he : f = fun x => b * v x + (f 0 - C) := by
      funext x
      dsimp only [v]
      field_simp
      ring
    conv => lhs; rw [he]
    rw [integral_add ((hv.integrable ρ).const_mul b) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    rfl
  simp_rw [hid]
  exact ((h v hv).const_mul b).add_const _

theorem Share.limit [ProperSpace X] (h : Share μ ν) :
    ∃ τ, Tendsto μ atTop (𝓝 τ) ∧ Tendsto ν atTop (𝓝 τ) := by
  have hc : IsCompact (closure (range μ)) := isCompact_closure_of_isTightMeasureSet h.tight
  obtain ⟨τ,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := μ) (fun n => subset_closure (mem_range_self n))
  have both (f) (hf : UnitTest f) :
      Tendsto (fun j => avg (μ j) f) atTop (𝓝 (avg τ f)) ∧
      Tendsto (fun j => avg (ν j) f) atTop (𝓝 (avg τ f)) := by
    have hs : Tendsto (fun j => avg (μ (φ j)) f) atTop (𝓝 (avg τ f)) := by
      apply tendsto_iff_forall_lipschitz_integral_tendsto.mp ht f _ ⟨1,hf.lip⟩
      refine ⟨1,fun x y => ?_⟩
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [(hf.1 x).1,(hf.1 x).2,(hf.1 y).1,(hf.1 y).2]
    have hε (ε : ℝ) (he : 0 < ε) : ∀ᶠ j in atTop,
        dist (avg (μ j) f) (avg τ f) < ε ∧ dist (avg (ν j) f) (avg τ f) < ε := by
      obtain ⟨σ,ha,hb⟩ := h (ε/3) (by positivity)
      have hσ := le_of_tendsto ((hs.sub_const (avg σ f)).abs)
        (hφ.tendsto_atTop.eventually (ha f hf))
      filter_upwards [ha f hf,hb f hf] with j hj hk
      rw [Real.dist_eq,Real.dist_eq]
      rw [abs_sub_comm] at hσ
      exact ⟨(abs_sub_le _ (avg σ f) _).trans_lt (by linarith),
        (abs_sub_le _ (avg σ f) _).trans_lt (by linarith)⟩
    exact ⟨Metric.tendsto_nhds.mpr fun ε he => (hε ε he).mono fun _ h => h.1,
      Metric.tendsto_nhds.mpr fun ε he => (hε ε he).mono fun _ h => h.2⟩
  exact ⟨τ,weak_of_tests fun f hf => (both f hf).1,weak_of_tests fun f hf => (both f hf).2⟩

end Ordered.ScaleMatching
end
