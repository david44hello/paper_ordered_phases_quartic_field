-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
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
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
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
public import Std.Internal.Order.Automation

/-! Section 14. Heat convergence on each fixed vector of tests implies
the double limit required when removing the smoothing. A separate bound
at time zero for the discretized kernels is unnecessary. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Ordered.ScaleMatching

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def resolvent (q : ℝ) (v : ℝ → V) :=
  ∫ t in Ioi (0:ℝ), Real.exp (-(q*t)) • v t

def average (q : ℝ) (v : ℝ → V) :=
  ∫ t in Ioi (0:ℝ), Real.exp (-t) • v (t / q)

omit [CompleteSpace V] in
theorem average_eq {q : ℝ} (hq : 0 < q) (v : ℝ → V) :
    average q v = q • resolvent q v := by
  have he := integral_comp_mul_left_Ioi' (fun t => Real.exp (-t) • v (t/q)) 0 hq
  simp only [mul_zero,mul_div_cancel_left₀ _ hq.ne'] at he
  exact he.symm

omit [CompleteSpace V] in
theorem weighted_tendsto {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {v : ι → ℝ → V} {w : ℝ → V} {M : ℝ}
    (hm : ∀ i, ContinuousOn (v i) (Ioi 0)) (hb : ∀ i t, 0 < t → ‖v i t‖ ≤ M)
    (ht : ∀ t : ℝ, 0 < t → Tendsto (fun i => v i t) l (𝓝 (w t))) :
    Tendsto (fun i => ∫ t in Ioi (0:ℝ), Real.exp (-t) • v i t) l
      (𝓝 (∫ t in Ioi (0:ℝ), Real.exp (-t) • w t)) := by
  have hm' : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0:ℝ))) (fun t => Real.exp (-t) * M)
    (Eventually.of_forall fun i =>
      (hm'.continuousOn.smul (hm i)).aestronglyMeasurable measurableSet_Ioi)
    (Eventually.of_forall fun i => ?_) ((integrableOn_exp_neg_Ioi 0).mul_const M) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t h
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hb i t h) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t h
    exact tendsto_const_nhds.smul (ht t h)

theorem average_tendsto {w : ℝ → V} {f : V} {M : ℝ}
    (hm : ContinuousOn w (Ioi 0)) (hb : ∀ t, 0 < t → ‖w t‖ ≤ M)
    (h0 : Tendsto w (𝓝[>] 0) (𝓝 f)) :
    Tendsto (fun q => average q w) atTop (𝓝 f) := by
  have hc (q : ℝ) (hq : 0 < q) : ContinuousOn (fun t : ℝ => w (t/q)) (Ioi 0) :=
    hm.comp (continuous_id.div_const q).continuousOn (fun _ ht => div_pos ht hq)
  let v (q t : ℝ) := w (t / max q 1)
  have hp (q : ℝ) : 0 < max q 1 := zero_lt_one.trans_le (le_max_right _ _)
  have h : Tendsto (fun q => average (max q 1) w) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), Real.exp (-t) • f)) := by
    apply weighted_tendsto (v := v) (w := fun _ => f) (M := M)
      (fun q => hc _ (hp q)) (fun q t ht => hb _ (div_pos ht (hp q)))
    intro t ht
    apply h0.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop ?_,?_⟩
    · exact tendsto_atTop_mono (fun q => le_max_left q (1:ℝ)) tendsto_id
    · exact Eventually.of_forall fun q => div_pos ht (hp q)
  rw [integral_smul_const, integral_exp_neg_Ioi_zero, one_smul] at h
  exact h.congr' ((eventually_ge_atTop (1:ℝ)).mono fun q hq => by rw [max_eq_left hq])

omit [CompleteSpace V] in
theorem average_mesh {v : ℕ → ℝ → V} {w : ℝ → V} {M q : ℝ} (hq : 0 < q)
    (hm : ∀ i, ContinuousOn (v i) (Ioi 0)) (hb : ∀ i t, 0 < t → ‖v i t‖ ≤ M)
    (ht : ∀ t : ℝ, 0 < t → Tendsto (fun i => v i t) atTop (𝓝 (w t))) :
    Tendsto (fun i => average q (v i)) atTop (𝓝 (average q w)) :=
  weighted_tendsto (v := fun i t => v i (t/q)) (w := fun t => w (t/q))
    (fun i => (hm i).comp (continuous_id.div_const q).continuousOn (fun _ h => div_pos h hq))
    (fun i _ h => hb i _ (div_pos h hq)) (fun _ h => ht _ (div_pos h hq))

def varianceCost (B q : ℝ) (f z : V) := B * ‖f-z‖ ^ 2 + ‖z‖ ^ 2 / q

omit [CompleteSpace V] [NormedSpace ℝ V] in
theorem varianceCost_zero (B : ℝ) {v : ℝ → V} {f : V} (hv : Tendsto v atTop (𝓝 f)) :
    Tendsto (fun q => varianceCost B q f (v q)) atTop (𝓝 0) := by
  have h := (((hv.const_sub f).norm.pow 2).const_mul B).add
    ((hv.norm.pow 2).div_atTop (tendsto_id (α := ℝ)))
  simpa only [varianceCost,id_eq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using h

omit [CompleteSpace V] in
theorem varianceCost_eq (B : ℝ) {q : ℝ} (hq : 0 < q) (f : V) (v : ℝ → V) :
    varianceCost B q f (average q v) =
      B * ‖f - q • resolvent q v‖ ^ 2 + q * ‖resolvent q v‖ ^ 2 := by
  rw [varianceCost,average_eq hq,norm_smul,Real.norm_of_nonneg hq.le]
  field_simp

/-- The heat paths are those of fᵢ and f in a common isometric embedding.
The bound can depend on the list of test functions. -/
structure HeatTest (V : Type) [NormedAddCommGroup V] where
  test : ℕ → V
  limit : V
  heat : ℕ → ℝ → V
  path : ℝ → V
  M : ℝ
  fixed : Tendsto test atTop (𝓝 limit)
  continuous : ∀ i, ContinuousOn (heat i) (Ioi 0)
  continuous' : ContinuousOn path (Ioi 0)
  bound : ∀ i t, 0 < t → ‖heat i t‖ ≤ M
  lim : ∀ t, 0 < t → Tendsto (fun i => heat i t) atTop (𝓝 (path t))
  strong : Tendsto path (𝓝[>] 0) (𝓝 limit)

namespace HeatTest
variable (v : HeatTest V) (B : ℝ)

def cost (q : ℝ) (i : ℕ) := varianceCost B q (v.test i) (average q (v.heat i))
def upper (q : ℝ) := varianceCost B q v.limit (average q v.path)

omit [CompleteSpace V] in
theorem fixed_limit {q : ℝ} (hq : 0 < q) :
    Tendsto (v.cost B q) atTop (𝓝 (v.upper B q)) := by
  have h := average_mesh hq v.continuous v.bound v.lim
  exact (((v.fixed.sub h).norm.pow 2).const_mul B).add ((h.norm.pow 2).div_const q)

theorem remove : Tendsto (v.upper B) atTop (𝓝 0) :=
  varianceCost_zero B (average_tendsto v.continuous'
    (fun t ht => le_of_tendsto (v.lim t ht).norm
      (Eventually.of_forall fun i => v.bound i t ht)) v.strong)

end HeatTest
end Ordered.ScaleMatching
end
