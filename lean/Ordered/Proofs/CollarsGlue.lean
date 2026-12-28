-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsReflect
public import Ordered.Proofs.CollarsSize

/-!
# Cut spins, two buffer layers and gluing the physical charts

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Pressure

/-- Spins on all the sites subject to a cut, after marginalizing out the
remaining sites. Bounds V and M may depend on the fixed radius. -/
structure Cut (ε V M : ℝ) where
  n : ℕ
  μ : Measure (Fin n → ℝ)
  prob : IsProbabilityMeasure μ
  count : (n : ℝ) * ε^3 ≤ V
  moment : ∀ i, Integrable (fun x => |x i|^8) μ ∧
    (∫ x, |x i|^8 ∂μ) ≤ M / ε^4

variable {ε V M : ℝ}

namespace Cut

variable (P : Cut ε V M)

def event := {x : Fin P.n → ℝ | ∀ i, |x i| ≤ ε⁻¹}
def mass := P.μ.real P.event

theorem site (he : 0 < ε) (i : Fin P.n) :
    P.μ.real {x | ε⁻¹ < |x i|} ≤ M * ε^4 := by
  let := P.prob
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => pow_nonneg (abs_nonneg _) _) (P.moment i).1 (ε⁻¹ ^ 8)
  refine (measureReal_mono (s₂ := {x : Fin P.n → ℝ | ε⁻¹ ^ 8 ≤ |x i|^8}) ?_).trans ?_
  · intro x hx
    change ε⁻¹ < |x i| at hx
    exact pow_le_pow_left₀ (inv_nonneg.mpr he.le) hx.le 8
  · apply (mul_le_mul_iff_right₀ (show 0 < ε⁻¹ ^ 8 by positivity)).mp
    refine (h.trans (P.moment i).2).trans_eq ?_
    field_simp

theorem bounds (he : 0 < ε) (hm : 0 ≤ M) : P.mass ∈ Icc (1-V*M*ε) 1 := by
  let := P.prob
  have heq : P.eventᶜ = ⋃ i, {x : Fin P.n → ℝ | ε⁻¹ < |x i|} := by
    ext x
    simp [event]
  have h : P.μ.real P.eventᶜ ≤ V*M*ε := by
    rw [heq]
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun i _ => P.site he i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right P.count (mul_nonneg hm he.le)]
  have hm' : MeasurableSet P.event := by
    simp only [event,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  rw [measureReal_compl hm',probReal_univ] at h
  exact ⟨by unfold mass; linarith, (measureReal_mono (subset_univ P.event)).trans_eq
    (probReal_univ (μ := P.μ))⟩

end Cut

/-- The numerator and denominator have separate laws. No supremum
bound on a Radon-Nikodym derivative between them is needed. -/
structure Ratio (ε V M : ℝ) where
  base : Cut ε V M
  test : Cut ε V M

def Ratio.logCut (p : Ratio ε V M) (f : ℝ) :=
  f + Real.log p.test.mass - Real.log p.base.mass

theorem Ratio.error (p : Ratio ε V M) (he : 0 < ε) (hm : 0 ≤ M)
    (hs : 0 < 1-V*M*ε) (f : ℝ) :
    |p.logCut f - f| ≤ -Real.log (1-V*M*ε) := by
  have aux (P : Cut ε V M) : Real.log P.mass ∈ Icc (Real.log (1-V*M*ε)) 0 := by
    have h := P.bounds he hm
    exact ⟨Real.log_le_log hs h.1, Real.log_nonpos (hs.le.trans h.1) h.2⟩
  unfold logCut
  rw [abs_le]
  constructor <;> linarith [(aux p.test).1,(aux p.test).2,(aux p.base).1,(aux p.base).2]

/-- First-layer pins may be correlated. Conditional on them, each second
layer has a law controlled by its cut torus marginal. The function insert
is the common conditional expectation inside that second layer. -/
structure Buffer (Ω : Type) (logRatio cost : ℝ) where
  n : ℕ
  torus : Measure (Fin n → ℝ)
  pinned : Ω → Measure (Fin n → ℝ)
  insert : (Fin n → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ insert x
  finite : Integrable insert torus
  identity : (∫ x, insert x ∂torus) = Real.exp logRatio
  marginal : ∀ ω, pinned ω ≤ ENNReal.ofReal (Real.exp cost) • torus

namespace Buffer

variable {Ω : Type} {f cost : ℝ} (P : Buffer Ω f cost)

def average (ω : Ω) := ∫ x, P.insert x ∂P.pinned ω

theorem bound (ω : Ω) : P.average ω ∈ Icc 0 (Real.exp (cost + f)) := by
  refine ⟨integral_nonneg P.nonneg, ?_⟩
  have h := integral_mono_measure (P.marginal ω) (Eventually.of_forall P.nonneg)
    (P.finite.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
    P.identity, ← Real.exp_add] at h

end Buffer

/-- Conditional independence on the cut charted graph and the common
nearest-neighbor specifications in the two buffers. -/
structure Gluing (ε V M C D f g : ℝ) where
  chart : Ratio ε V M
  first : Ratio ε V M
  second : Ratio ε V M
  Ω : Type
  measurable : MeasurableSpace Ω
  pins : Measure Ω
  law : IsProbabilityMeasure pins
  a : ℝ
  b : ℝ
  cover : a+b ≤ C
  left : Buffer Ω (first.logCut f) a
  right : Buffer Ω (second.logCut g) b
  conditional : (∫ ω, left.average ω * right.average ω ∂pins) = Real.exp (chart.logCut D)

namespace Gluing

variable {C D f g : ℝ} (G : Gluing ε V M C D f g)

theorem cut_bound :
    G.chart.logCut D ≤ G.first.logCut f + G.second.logCut g + C := by
  let := G.measurable
  let := G.law
  have hi : Integrable (fun ω => G.left.average ω * G.right.average ω) G.pins := by
    by_contra h
    exact (Real.exp_pos _).ne (by rw [← G.conditional, integral_undef h])
  have h := integral_mono hi (integrable_const
    (Real.exp (G.a + G.first.logCut f) * Real.exp (G.b + G.second.logCut g)))
    (fun ω => mul_le_mul (G.left.bound ω).2 (G.right.bound ω).2 (G.right.bound ω).1
      (Real.exp_pos _).le)
  rw [G.conditional,integral_const,probReal_univ,one_smul,← Real.exp_add,Real.exp_le_exp] at h
  linarith [G.cover]

include G in
theorem bound (he : 0 < ε) (hm : 0 ≤ M) (hs : 0 < 1-V*M*ε) :
    D ≤ f + g + C - 3*Real.log (1-V*M*ε) := by
  linarith [G.cut_bound,(abs_le.mp (G.chart.error he hm hs D)).1,
    (abs_le.mp (G.first.error he hm hs f)).2, (abs_le.mp (G.second.error he hm hs g)).2]

end Gluing

/-- A test on one finite torus. Values need not be distinct. -/
structure Test {N : ℕ} [NeZero N] (m : ℕ) (F : (Site N → ℝ) → ℝ) where
  c : Site N → ℝ
  parameter : ∀ x, c x ∈ ratios
  cut : ∀ b : Site N → range c, ∀ d k,
    Bond.Split (F (fun x => b x)) (F (fun x => b (Site.left m d k x)))
      (F (fun x => b (Site.right m d k x)))

namespace Test

variable {N m : ℕ} [NeZero N] {F : (Site N → ℝ) → ℝ} (U : Test m F)

def logRatio := F U.c - F (fun _ => 1)

def sum (ε : ℝ) (p : ℝ → ℝ) := ε^3 * ∑ x, p (U.c x)

theorem bound {H η : ℝ} (Φ : Flat) (hH : 2 ≤ H) (he : 0 < ε) (hN : N = 2*m)
    (hside : (N : ℝ)*ε = H)
    (hu : ∀ a ∈ ratios, dist (Φ.P H a) (homogeneous F H a) < η) :
    U.logRatio ≤ U.sum ε Φ.bulk + H^3 * η + Φ.C * H^2 := by
  have hp : 0 < H := by linarith
  refine (site_reflection hN F hp hside U.c U.cut).trans ?_
  have hle (x : Site N) :
      homogeneous F H (U.c x) ≤ Φ.bulk (U.c x) + (η + Φ.C / H) := by
    have hx := hu (U.c x) (U.parameter x)
    rw [Real.dist_eq] at hx
    linarith [(abs_lt.mp hx).1, (abs_le.mp (Φ.size (U.parameter x) hH)).2]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hle x))
    (by positivity : 0 ≤ ε^3)).trans_eq ?_
  have hn : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 3 := by simp [Site,ZMod.card]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn,
    mul_add, ← mul_assoc, ← mul_pow, mul_comm ε, hside, sum]
  field_simp
  ring

end Test

/-- Both auxiliary tori have the same size, mesh and homogeneous integrals. -/
structure Mesh (H : ℝ) where
  N : ℕ
  nonzero : NeZero N
  m : ℕ
  even : N = 2*m
  step : ℝ
  positive : 0 < step
  size : (N : ℝ) * step = H
  F : (Site N → ℝ) → ℝ
  left : Test m F
  right : Test m F

namespace Mesh

attribute [local instance] nonzero

variable {H : ℝ} (W : Mesh H)

def pressure := homogeneous W.F H
def bulkSum (Φ : Flat) := W.left.sum W.step Φ.bulk + W.right.sum W.step Φ.bulk

def Buffers (V M C D : ℝ) :=
  Nonempty (Gluing W.step V M C D W.left.logRatio W.right.logRatio)

theorem estimate (Φ : Flat) (hH : 2 ≤ H) {C D η : ℝ} (hM : 0 ≤ M)
    (hs : 0 < 1 - V*M*W.step) (h : W.Buffers V M C D)
    (hu : ∀ a ∈ ratios, dist (Φ.P H a) (W.pressure a) < η) :
    D ≤ W.bulkSum Φ + C + 2*Φ.C*H^2 + 2*H^3*η - 3*Real.log (1 - V*M*W.step) := by
  obtain ⟨g⟩ := h
  unfold bulkSum
  linarith [g.bound W.positive hM hs, W.left.bound Φ hH W.positive W.even W.size hu,
    W.right.bound Φ hH W.positive W.even W.size hu]

end Mesh

/-- (fpres:glue) followed by (fpres:reflection) and (fpres:size).
The Riemann sum input involves just the continuous bulk function, with
the torus background giving zero by Flat.unit. -/
theorem reverse_flat (Φ : Flat) {H T C : ℝ} (hH : 2 ≤ H) (hM : 0 ≤ M)
    (W : ℕ → Mesh H) (D : ℕ → ℝ)
    (hmesh : Tendsto (fun i => (W i).step) atTop (𝓝 0))
    (hconv : TendstoUniformlyOn (fun i => (W i).pressure) (Φ.P H) atTop ratios)
    (hr : Tendsto (fun i => (W i).bulkSum Φ) atTop (𝓝 T))
    (hb : ∀ᶠ i in atTop, (W i).Buffers V M C (D i)) :
    UpperLimit D (T + C + 2*Φ.C*H^2) := by
  intro δ hδ
  have hp : 0 < H := by linarith
  let η := δ/(6*H^3)
  have hη : 0 < η := by unfold η; positivity
  have hu := Metric.tendstoUniformlyOn_iff.mp hconv η hη
  have hs : Tendsto (fun i => 1 - V*M*(W i).step) atTop (𝓝 1) := by
    simpa using (hmesh.const_mul (V*M)).const_sub 1
  have hl := (hs.log one_ne_zero).eventually (lt_mem_nhds
    (show -δ/9 < Real.log 1 by rw [Real.log_one]; linarith))
  filter_upwards [hu, hb, hs.eventually (lt_mem_nhds zero_lt_one), hl,
    hr.eventually (gt_mem_nhds (show T < T + δ/3 by linarith))] with i hi hbi hsi hli hri
  have he := (W i).estimate Φ hH hM hsi hbi hi
  rw [show 2*H^3*η = δ/3 by unfold η; field_simp; ring] at he
  linarith

/-- Eighth-moment input from the actual free diagonal and the centered
interacting pair. The factor 105 is the number of pairings of eight legs.
This is used separately in all six cut laws at fixed R. -/
def Cut.of_wick {n : ℕ} {B D : ℝ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (he : 0 < ε) (he' : ε ≤ 1) (hB : 0 ≤ B) (hV : (n : ℝ)*ε^3 ≤ V)
    (C : Fin n → ℝ) (free : ∀ i, C i ≤ D/ε)
    (pair : ∀ i, |(∫ x, x i ^ 2 ∂μ) - C i| ≤ B)
    (wick : ∀ i, Integrable (fun x => |x i|^8) μ ∧
      (∫ x, |x i|^8 ∂μ) ≤ 105 * (∫ x, x i ^ 2 ∂μ)^4) :
    Cut ε V (105 * (D+B)^4) where
  n := n
  μ := μ
  prob := inferInstance
  count := hV
  moment i := by
    have hp : 0 ≤ ∫ x, x i ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hu : (∫ x, x i ^ 2 ∂μ) * ε ≤ D+B := by
      have h := (abs_le.mp (pair i)).2
      linarith [mul_le_mul_of_nonneg_right h he.le,(le_div_iff₀ he).mp (free i),
        mul_le_of_le_one_right hB he']
    refine ⟨(wick i).1, (wick i).2.trans ((le_div_iff₀ (pow_pos he 4)).mpr ?_)⟩
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp he.le) hu _) (by norm_num)

end Ordered.Collars
