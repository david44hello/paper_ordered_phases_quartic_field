-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsGrid
public import Aesop.Main
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic

/-! §22. An L¹-continuous interaction with locally uniform negative exponential
moments has midpoint weights converging in every finite Lᵖ. The integral lives
in L¹, so this argument needs no pathwise continuity or joint choice of versions. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals

variable {Λ : Type} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]

/-- A uniform bound in a higher power controls the norms on small sets. -/
theorem uniform_of_bound {F : ℕ → Λ → ℝ} {p q C : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p < q) (hq : q ≠ ∞) (hC : C ≠ ∞)
    (hm : ∀ i, AEStronglyMeasurable (F i) ν) (h : ∀ i, eLpNorm (F i) q ν ≤ C) :
    UniformIntegrable F p ν := by
  have hpos : 0 < 1 / p.toReal - 1 / q.toReal :=
    sub_pos.mpr (one_div_lt_one_div_of_lt
      (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' (hpq.trans_le le_top).ne)
      ((ENNReal.toReal_lt_toReal (hpq.trans_le le_top).ne hq).mpr hpq))
  constructor
  · refine tendsto_nhds_bot_mono
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC hpos) ?_
    filter_upwards with ε
    simp only [iSup_le_iff]
    intro i s hs
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le
      ((hm i).mono_measure (Measure.restrict_le_self (s := s)))).trans ?_
    rw [Measure.restrict_apply_univ]
    exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h i))
      (ENNReal.rpow_le_rpow hs hpos.le)
  · refine lt_of_le_of_lt (iSup_le fun i => ?_) (lt_top_iff_ne_top.mpr hC)
    simpa using (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le (hm i)).trans
      (mul_le_mul' (h i) le_rfl)

theorem exp_neg_tendsto {f : ℕ → Λ → ℝ} {g : Λ → ℝ} (hm : ∀ i, Measurable (f i))
    (h : TendstoInMeasure ν f atTop g) :
    TendstoInMeasure ν (fun i ω => Real.exp (-f i ω)) atTop (fun ω => Real.exp (-g ω)) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff
    (fun i => (hm i).neg.exp.aestronglyMeasurable)).mpr fun n hn => ?_
  obtain ⟨m,hm',he⟩ := (h.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨m,hm',?_⟩
  filter_upwards [he] with x hx using hx.neg.rexp

/-- The raw midpoint interaction along a path. -/
def action (V : ℝ → Λ → ℝ) (a b : ℝ) (m : ℕ) (x : Λ) :=
  ∑ i ∈ Finset.range (m+1), width a b m * V (mid a (width a b m) i) x

def weights (V : ℝ → Λ → ℝ) (a b : ℝ) (m : ℕ) (x : Λ) :=
  Real.exp (-action V a b m x)

variable {V : ℝ → Λ → ℝ} {a b : ℝ} {m : ℕ}

theorem action_meas (hv : ∀ t, Measurable (V t)) (a b : ℝ) (m : ℕ) :
    Measurable (action V a b m) :=
  Finset.measurable_sum _ fun _i _ => measurable_const.mul (hv _)

omit [IsProbabilityMeasure ν] in
theorem jensen (h : a < b) (m : ℕ) {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hv : ∀ t, Measurable (V t))
    (hc : ∀ t ∈ Icc a b, eLpNorm (fun x => Real.exp (-(b-a) * V t x)) p ν ≤ C) :
    eLpNorm (weights V a b m) p ν ≤ C := by
  let N := m+1
  let F := fun i x => Real.exp (-(b-a) * V (mid a (width a b m) i) x)
  have hn : 0 < (N : ℝ) := by unfold N; positivity
  have he : N ≠ 0 := Nat.succ_ne_zero _
  apply le_trans (b := eLpNorm (((N:ℝ)⁻¹) • ∑ i ∈ Finset.range N, F i) p ν)
  · apply eLpNorm_mono_real (action_meas hv a b m).neg.exp.aestronglyMeasurable
    intro x
    have hsum : ∑ _i ∈ Finset.range N, (N:ℝ)⁻¹ = 1 := by simp [he]
    have hj := convexOn_exp.map_sum_le (fun _ _ => (inv_pos.mpr hn).le) hsum
      (fun i _ => mem_univ (-(b-a) * V (mid a (width a b m) i) x))
    simp only [smul_eq_mul] at hj
    change ‖Real.exp (-action V a b m x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.smul_apply,Finset.sum_apply,
      smul_eq_mul,action,← Finset.sum_neg_distrib,Finset.mul_sum]
    apply le_trans _ hj
    apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold width N
    ring
  · rw [eLpNorm_const_smul,eNorm_inv hn.ne',Real.eNorm_natCast]
    refine (mul_le_mul' le_rfl (eLpNorm_sum_le hp)).trans ?_
    apply le_trans (b := ((N:ℝ≥0∞)⁻¹) * ∑ _i ∈ Finset.range N, C)
    · exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i hi =>
        hc _ (mid_mem h (Finset.mem_range.mp hi)))
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
        ENNReal.inv_mul_cancel (by exact_mod_cast he) (by finiteness),one_mul]

/-- The minimal path regularity used below. -/
structure Profile (ν : Measure Λ) (V : ℝ → Λ → ℝ) where
  measurable : ∀ t, Measurable (V t)
  f : ℝ → Lp ℝ 1 ν
  version : ∀ t, ⇑(f t) =ᵐ[ν] V t
  continuous : Continuous f
  tail : ∀ a b : ℝ, a < b → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ t ∈ Icc a b, eLpNorm (fun x => Real.exp (-(b-a) * V t x)) p ν ≤ C

namespace Profile
variable (D : Profile ν V)

def integral (a b : ℝ) : Lp ℝ 1 ν := ∫ t in a..b, D.f t

def weight (a b : ℝ) (x : Λ) := Real.exp (-D.integral a b x)

omit [IsProbabilityMeasure ν] in
theorem sum_ae (a b : ℝ) (m : ℕ) : ⇑(sum D.f a b m) =ᵐ[ν] action V a b m := by
  unfold sum
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have he (i : ℕ) : ⇑(width a b m • D.f (mid a (width a b m) i)) =ᵐ[ν]
      fun x => width a b m * V (mid a (width a b m) i) x := by
    filter_upwards [Lp.coeFn_smul (width a b m) (D.f (mid a (width a b m) i)),
      D.version (mid a (width a b m) i)] with x hx hy
    rw [hx,Pi.smul_apply,hy,smul_eq_mul]
  exact (eventuallyEq_sum (s := Finset.range (m+1)) fun i _ => he i).trans
    (ae_of_all _ fun x => by simp [action])

theorem inMeasure (h : a < b) :
    TendstoInMeasure ν (weights V a b) atTop (D.weight a b) :=
  exp_neg_tendsto (action_meas D.measurable a b)
    ((tendstoInMeasure_of_tendsto_Lp (tendsto_sum D.continuous h)).congr_left (D.sum_ae a b))

omit [IsProbabilityMeasure ν] in
theorem multiplicative (a b c : ℝ) :
    D.weight a c =ᵐ[ν] D.weight a b * D.weight b c := by
  have he : D.integral a c = D.integral a b + D.integral b c :=
    (intervalIntegral.integral_add_adjacent_intervals
      (D.continuous.intervalIntegrable _ _) (D.continuous.intervalIntegrable _ _)).symm
  filter_upwards [Lp.coeFn_add (D.integral a b) (D.integral b c)] with x hx
  simp only [weight,he,hx,Pi.add_apply,Pi.mul_apply,neg_add,Real.exp_add]

include D in
theorem uniform (h : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    UniformIntegrable (weights V a b) p ν := by
  have hq : p < p + 1 := ENNReal.lt_add_right ht one_ne_zero
  obtain ⟨C,hC,hb⟩ := D.tail a b h _ (hp.trans hq.le) (by finiteness)
  exact uniform_of_bound hp hq (by finiteness) hC
    (fun i => (action_meas D.measurable a b i).neg.exp.aestronglyMeasurable)
    (fun i => jensen h i (hp.trans hq.le) D.measurable hb)

include D in
theorem mem_weights (h : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) (i : ℕ) :
    MemLp (weights V a b i) p ν :=
  (D.uniform h hp ht).memLp (zero_lt_one.trans_le hp).ne' _

theorem mem_weight (h : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    MemLp (D.weight a b) p ν :=
  (D.uniform h hp ht).memLp_of_tendstoInMeasure (D.inMeasure h) (zero_lt_one.trans_le hp).ne'

theorem converge (h : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    Tendsto (fun i => eLpNorm (weights V a b i - D.weight a b) p ν) atTop (𝓝 0) :=
  tendsto_Lp_finite_of_tendstoInMeasure hp ht (D.uniform h hp ht).aestronglyMeasurable
    (D.mem_weight h hp ht) (D.uniform h hp ht).unifIntegrable (D.inMeasure h)

end Profile

end Ordered.MeridianApprox.FreeIntervals
end
