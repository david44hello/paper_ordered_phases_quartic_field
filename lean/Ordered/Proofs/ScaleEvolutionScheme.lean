-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionIto

/-! Data of one finite graph and its free scale process. Both logarithms
and both probabilities are computed from the same free path law. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {q : ℝ}

structure Scheme (E H I Ω : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype I] [MeasurableSpace Ω] (q : ℝ) where
  hq : 1 ≤ q
  M : Modes E I
  A : Action E
  γ : Measure (I → ℝ)
  [standardProb : IsProbabilityMeasure γ]
  std : Standard γ
  J : ℝ → E →L[ℝ] H
  decreasing : DecreasingNorm J
  continuous : ContinuousOn (fun p : ℝ × E => ‖J p.1 p.2‖) (Ici q ×ˢ univ)
  lower : ∃ k : ℝ, 0 ≤ k ∧ ∀ t ≥ q, ∀ x, ‖x‖ ≤ k * ‖J t x‖
  X : Paths E Ω q
  free : Measure Ω
  [freeProb : IsProbabilityMeasure free]
  Φ : Ω → E
  measurable : Measurable Φ
  limit : ∀ᵐ x ∂free, Tendsto (fun t => X.X t x) atTop (𝓝 (Φ x))
  support : ∀ U ∈ 𝓝 (0:E), free (X.X q ⁻¹' U) ≠ 0
  int : Integrable (fun x => Real.exp (-(A.U (Φ x) + A.W (Φ x)))) free
  g : Girsanov M X free
  ito : Ito g

namespace Scheme
attribute [local instance] Scheme.freeProb Scheme.standardProb

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (S : Scheme E H I Ω q)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
include S in
lemma pos : 0 < q := zero_lt_one.trans_le S.hq

def P := S.A.P S.M S.γ
def R := S.A.R S.M S.γ
def Z := S.A.S S.M S.γ
def V := S.A.V S.M S.γ

def u : Control E I q where
  a := S.M.G S.V
  gate t x := ‖S.J t x‖ - barrier t
  ca := S.M.G_cont (S.A.testV S.M S.std) S.pos
  cg := S.continuous.sub ((continuousOn_fst.rpow_const
    (fun _ ht => Or.inl (S.pos.trans_le ht.1).ne')))

def data : PathData Ω where
  size := S.X.size S.J
  terminal x := S.A.U (S.Φ x) + S.A.W (S.Φ x)
  initial x := S.M.atScale S.V q (S.X.X q x)
  mart := S.g.last ((S.M.uncut (S.A.testV S.M S.std) S.pos).value S.X)
  generator x t := S.M.L S.V t (S.X.X t x)
  bracketDensity x t := ‖S.M.G S.V t (S.X.X t x)‖ ^ 2
  ball := S.X.ball

def raw (y : E) := density q ‖S.J q y‖ (S.M.atScale S.V q y)
def L := Real.log (∫ x, S.raw (S.X.X q x) ∂S.free)
def F := Real.log (∫ x, Real.exp (-S.data.terminal x) ∂S.free)
def ψ (y : E) := Real.exp (-S.L) * S.raw y
def trueLaw := tilt S.free (S.data.trueWeight S.F)
def trialLaw := S.g.trial S.u S.ψ

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma raw_cont : Continuous S.raw := by
  have hv : Continuous (S.M.atScale S.V q) :=
    (S.A.testV S.M S.std).smooth.continuous.comp (continuous_id.prodMk continuous_const)
  exact (continuous_density q).comp ((S.J q).continuous.norm.prodMk hv)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma raw_nonneg (y : E) : 0 ≤ S.raw y :=
  mul_nonneg (cutoff_range _ _).1 (Real.exp_pos _).le

lemma raw_int : Integrable (S.raw ∘ S.X.X q) S.free := by
  obtain ⟨k,hk,hk'⟩ := S.lower
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) (k * barrier q)).exists_bound_of_continuousOn
    S.raw_cont.continuousOn
  refine (integrable_const (μ := S.free) |B|).mono'
    (S.raw_cont.measurable.comp (S.X.meas q)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hz : cutoff q ‖S.J q (S.X.X q x)‖ = 0
  · simp [raw, density, hz]
  · apply le_trans _ (le_abs_self B)
    apply hB
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hk' q le_rfl _).trans (mul_le_mul_of_nonneg_left
      (by linarith [cutoff_support S.pos hz, norm_nonneg (S.J q (S.X.X q x))]) hk)

lemma raw_pos : 0 < ∫ x, S.raw (S.X.X q x) ∂S.free := by
  apply (integral_pos_iff_support_of_nonneg (fun x => S.raw_nonneg (S.X.X q x)) S.raw_int).mpr
  have h : 0 < S.raw 0 := by
    rw [raw, density, map_zero, norm_zero, cutoff_one S.pos
      (by simpa using (barrier_pos S.pos).le), one_mul]
    exact Real.exp_pos _
  exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr
    (S.support _ (S.raw_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))))
    (measure_mono fun _ hx => ne_of_gt hx)

lemma start : Start S.free S.X S.ψ := by
  refine ⟨(measurable_const.mul S.raw_cont.measurable),
    fun y => mul_nonneg (Real.exp_pos _).le (S.raw_nonneg y),
    S.raw_int.const_mul _, ?_⟩
  unfold ψ L
  rw [integral_const_mul, Real.exp_neg, Real.exp_log S.raw_pos, inv_mul_cancel₀ S.raw_pos.ne']

omit [FiniteDimensional ℝ E] in
lemma true_meas : Measurable (S.data.trueWeight S.F) := by
  have hu := S.A.quartic.smooth.continuous.measurable.comp S.measurable
  have hw := S.A.quadratic.smooth.continuous.measurable.comp S.measurable
  exact (measurable_const.sub (hu.add hw)).exp

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma true_probability : IsProbabilityMeasure S.trueLaw := by
  let w : Ω → ℝ := fun x => Real.exp (-S.data.terminal x)
  have hi : Integrable w S.free := S.int
  have hp : 0 < ∫ x, w x ∂S.free := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi]
    simp [Function.support, Real.exp_ne_zero]
  have he : S.data.trueWeight S.F = fun x => Real.exp (-S.F) * w x := by
    funext x
    rw [PathData.trueWeight, sub_eq_add_neg, Real.exp_add]
  unfold trueLaw
  rw [he]
  refine tilt_probability (hi.const_mul _) (fun _ => mul_nonneg
    (Real.exp_pos _).le (Real.exp_pos _).le) ?_
  change (∫ x, Real.exp (-Real.log (∫ y, w y ∂S.free)) * w x ∂S.free) = 1
  rw [integral_const_mul, Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']

end Scheme
end Ordered.ScaleEvolution
end
