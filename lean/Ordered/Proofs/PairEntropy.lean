-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

/-!
# Adjacent-pair entropy and real matrix elements


On the joint probability space, ratios are oriented as *reference over law*.
The factors are needed only almost everywhere for the law. In particular, reference
mass outside the support of the law need not vanish. Entropy against a subprobability
is the uncorrected integral of the log likelihood ratio, as in Section 24 of the paper.

* `Factorization.of_densities` starts with densities evaluated on the joint space.
  `Factorization.of_measures` uses actual reference measures and a finite KL divergence.
* `Factorization.integrable_logs`, `sum_D_eq`, and `sum_D_le` use no Markov property
  of the joint law. The choice and mass of the comparison chain are external inputs.
* `pair_of_densities` turns a full amplitude mass bound into the pair ratio and
  omission estimates. The application supplies the pair law, the mass bound from
  contraction, and the representation of the real matrix element by the cosine integral.
* `Factorization.sum_matrix_deficit_le_increments` and `Factorization.sum_le_of_deficit`
  put the entropy estimate in the form needed for summation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace Ordered.PairEntropy

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Logarithm of the positive ratio on a pair, or of a reference-to-law ratio. -/
def Z (r : Ω → ℝ) (ω : Ω) : ℝ := log (r ω)

/-- Cost of a real log random variable. All bounds below establish or require integrability. -/
def D (P : Measure Ω) (X : Ω → ℝ) : ℝ := -(∫ ω, X ω ∂P)

/-- A positive ratio with at most unit mass on the support of the joint law.
The integrability field prevents an infinite integral from counting as zero. -/
structure UnitMass (P : Measure Ω) (r : Ω → ℝ) : Prop where
  pos : ∀ᵐ ω ∂P, 0 < r ω
  integrable : Integrable r P
  bound : (∫ ω, r ω ∂P) ≤ 1

variable {r : Ω → ℝ}

theorem UnitMass.of_lintegral (hp : ∀ᵐ ω ∂P, 0 < r ω) (hm : AEMeasurable r P)
    (h : (∫⁻ ω, ENNReal.ofReal (r ω) ∂P) ≤ 1) : UnitMass P r := by
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (hp.mono fun _ hω => hω.le)).mp (ne_of_lt (lt_of_le_of_lt h ENNReal.one_lt_top))
  refine ⟨hp, hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (hp.mono fun _ hω => hω.le)] at h
  exact ENNReal.ofReal_le_one.mp h

theorem UnitMass.exp_Z (h : UnitMass P r) : (fun ω => exp (Z r ω)) =ᵐ[P] r :=
  h.pos.mono fun _ hω => Real.exp_log hω

theorem UnitMass.integrable_exp (h : UnitMass P r) : Integrable (fun ω => exp (Z r ω)) P :=
  h.integrable.congr h.exp_Z.symm

theorem UnitMass.integral_exp_le_one (h : UnitMass P r) :
    (∫ ω, exp (Z r ω) ∂P) ≤ 1 :=
  (integral_congr_ae h.exp_Z).trans_le h.bound

/-- The one-sided bound used to recover integrability, even for unbounded log ratios. -/
theorem UnitMass.integrable_log_of_lower {l : Ω → ℝ} (h : UnitMass P r)
    (hl : Integrable l P) (hle : l ≤ᵐ[P] Z r) : Integrable (Z r) P := by
  refine integrable_of_le_of_le h.integrable.aemeasurable.log.aestronglyMeasurable hle ?_
    hl h.integrable
  filter_upwards [h.pos] with ω hw
  exact (Real.log_le_sub_one_of_pos hw).trans (sub_le_self _ zero_le_one)

theorem UnitMass.integrable_pos_log (h : UnitMass P r) :
    Integrable (fun ω => max (Z r ω) 0) P := by
  refine h.integrable.mono' (h.integrable.aemeasurable.log.max aemeasurable_const
    |>.aestronglyMeasurable) ?_
  filter_upwards [h.pos] with ω hw
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((Real.log_le_sub_one_of_pos hw).trans (sub_le_self _ zero_le_one)) hw.le

/-- It suffices to check the positive part of the entropy integrand `-log r`.
The negative part is already integrable by the unit-mass condition. -/
theorem UnitMass.integrable_log_iff (h : UnitMass P r) :
    Integrable (Z r) P ↔ (∫⁻ ω, ENNReal.ofReal (-Z r ω) ∂P) ≠ ∞ := by
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (-Z r ω)) P :=
    h.integrable.aemeasurable.log.neg.ennreal_ofReal
  rw [← integrable_toReal_iff hm (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)]
  constructor
  · exact fun hi => hi.neg_part
  · intro hi
    refine h.integrable_log_of_lower hi.neg (ae_of_all _ fun ω => ?_)
    change -max (-Z r ω) 0 ≤ Z r ω
    linarith only [le_max_left (-Z r ω) 0]

section Probability

variable [IsProbabilityMeasure P] {X : Ω → ℝ}

/-- Missing mass on the support is paid for by the negative mean log. -/
theorem one_sub_integral_exp_le_D (hX : Integrable X P)
    (he : Integrable (fun ω => exp (X ω)) P) :
    1 - (∫ ω, exp (X ω) ∂P) ≤ D P X := by
  have h := integral_mono (hX.add (integrable_const (1 : ℝ))) he
    (fun ω => Real.add_one_le_exp (X ω))
  rw [integral_add' hX (integrable_const _)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  unfold D
  linarith

theorem D_nonneg (hX : Integrable X P) (he : Integrable (fun ω => exp (X ω)) P)
    (h : (∫ ω, exp (X ω) ∂P) ≤ 1) : 0 ≤ D P X :=
  (sub_nonneg.mpr h).trans (one_sub_integral_exp_le_D hX he)

theorem UnitMass.D_nonneg (h : UnitMass P r) (hi : Integrable (Z r) P) :
    0 ≤ D P (Z r) :=
  PairEntropy.D_nonneg hi h.integrable_exp h.integral_exp_le_one

end Probability

/-- The factors are positive ratios under the joint law. Here `q` corresponds to
the normalized reference Λ/z, `m` to the adjacent-law Markov chain and `a, b`
to the endpoint references. The pair ratios `r` include both square roots.
Only the *total* log is assumed integrable. -/
structure Factorization [Fintype ι] (P : Measure Ω) (z : ℝ)
    (q m a b : Ω → ℝ) (r : ι → Ω → ℝ) : Prop where
  z_pos : 0 < z
  finite : Integrable (Z q) P
  markov : UnitMass P m
  left : UnitMass P a
  right : UnitMass P b
  pair : ∀ i, UnitMass P (r i)
  factor : ∀ᵐ ω ∂P, z * q ω =
    m ω * √(a ω) * √(b ω) * ∏ i, r i ω

namespace Factorization

variable [Fintype ι] {z : ℝ} {q m a b : Ω → ℝ} {r : ι → Ω → ℝ}

/-- The additive identity before integration. The product forces positivity of `q`. -/
theorem log_factor (h : Factorization P z q m a b r) :
    ∀ᵐ ω ∂P, log z + Z q ω =
      Z m ω + Z a ω / 2 + Z b ω / 2 + ∑ i, Z (r i) ω := by
  filter_upwards [h.factor, h.markov.pos, h.left.pos, h.right.pos,
    ae_all_iff.mpr (fun i => (h.pair i).pos)] with ω hf hm ha hb hr
  have hp : 0 < ∏ i, r i ω := Finset.prod_pos (fun i _ => hr i)
  have hq : 0 < q ω := pos_of_mul_pos_right (hf.symm ▸ (by positivity) :
    0 < z * q ω) h.z_pos.le
  have heq := congrArg log hf
  rw [Real.log_mul h.z_pos.ne' hq.ne', Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul hm.ne' (by positivity),
    Real.log_sqrt ha.le, Real.log_sqrt hb.le, Real.log_prod (fun i _ => (hr i).ne')] at heq
  exact heq

private theorem integrable_log_of_gap {u g : Ω → ℝ} (hu : UnitMass P u)
    (hg : Integrable g P) (hle : ∀ᵐ ω ∂P, u ω - Z u ω ≤ g ω) :
    Integrable (Z u) P :=
  hu.integrable_log_of_lower (hu.integrable.sub hg)
    (hle.mono fun _ hw => sub_le_comm.mp hw)

variable [IsProbabilityMeasure P]

/-- Each gap `u - log u` is nonnegative. The weighted sum of all gaps is integrable
by the log product identity, so twice this sum dominates every individual gap. -/
theorem integrable_logs (h : Factorization P z q m a b r) :
    Integrable (Z m) P ∧ Integrable (Z a) P ∧ Integrable (Z b) P ∧
    ∀ i, Integrable (Z (r i)) P := by
  let g := fun ω => 2 * ((m ω + a ω / 2 + b ω / 2 + ∑ i, r i ω) - (log z + Z q ω))
  have hs : Integrable (fun ω => ∑ i, r i ω) P :=
    integrable_finsetSum _ fun i _ => (h.pair i).integrable
  have hg : Integrable g P :=
    (((((h.markov.integrable.add (h.left.integrable.div_const 2)).add
      (h.right.integrable.div_const 2)).add hs).sub
        ((integrable_const _).add h.finite)).const_mul 2)
  have hdom : ∀ᵐ ω ∂P, m ω - Z m ω ≤ g ω ∧ a ω - Z a ω ≤ g ω ∧
      b ω - Z b ω ≤ g ω ∧ ∀ i, r i ω - Z (r i) ω ≤ g ω := by
    filter_upwards [h.log_factor, h.markov.pos, h.left.pos, h.right.pos,
      ae_all_iff.mpr (fun i => (h.pair i).pos)] with ω hf hm ha hb hr
    have gap {u : Ω → ℝ} (hu : 0 < u ω) : 0 ≤ u ω - Z u ω :=
      sub_nonneg.mpr ((Real.log_le_sub_one_of_pos hu).trans (sub_le_self _ zero_le_one))
    have hsum : 0 ≤ ∑ i, (r i ω - Z (r i) ω) := Finset.sum_nonneg fun i _ => gap (hr i)
    rw [Finset.sum_sub_distrib] at hsum
    dsimp only [g]
    rw [hf]
    refine ⟨?_, ?_, ?_, fun i => ?_⟩
    · linarith only [gap hm, gap ha, gap hb, hsum]
    · linarith only [gap hm, gap hb, hsum]
    · linarith only [gap hm, gap ha, hsum]
    · have hsingle : r i ω - Z (r i) ω ≤ ∑ j, (r j ω - Z (r j) ω) :=
        Finset.single_le_sum (f := fun j => r j ω - Z (r j) ω)
          (fun j _ => gap (hr j)) (Finset.mem_univ i)
      rw [Finset.sum_sub_distrib] at hsingle
      linarith only [gap hm, gap ha, gap hb, hsum, hsingle]
  exact ⟨integrable_log_of_gap h.markov hg (hdom.mono fun _ hw => hw.1),
    integrable_log_of_gap h.left hg (hdom.mono fun _ hw => hw.2.1),
    integrable_log_of_gap h.right hg (hdom.mono fun _ hw => hw.2.2.1),
    fun i => integrable_log_of_gap (h.pair i) hg (hdom.mono fun _ hw => hw.2.2.2 i)⟩

theorem integrable_Z (h : Factorization P z q m a b r) (i : ι) :
    Integrable (Z (r i)) P := h.integrable_logs.2.2.2 i

theorem D_nonneg (h : Factorization P z q m a b r) (i : ι) : 0 ≤ D P (Z (r i)) :=
  (h.pair i).D_nonneg (h.integrable_Z i)

/-- The three terms subtracted in the adjacent-pair entropy identity. -/
theorem costs_nonneg (h : Factorization P z q m a b r) :
    0 ≤ D P (Z m) ∧ 0 ≤ D P (Z a) ∧ 0 ≤ D P (Z b) := by
  obtain ⟨hm, ha, hb, _⟩ := h.integrable_logs
  exact ⟨h.markov.D_nonneg hm, h.left.D_nonneg ha, h.right.D_nonneg hb⟩

theorem sum_D_eq (h : Factorization P z q m a b r) :
    ∑ i, D P (Z (r i)) =
      D P (Z q) - log z - D P (Z m) - D P (Z a) / 2 - D P (Z b) / 2 := by
  obtain ⟨hm, ha, hb, hr⟩ := h.integrable_logs
  have hi := integral_congr_ae h.log_factor
  have hs := integrable_finsetSum Finset.univ (f := fun i => Z (r i)) (μ := P)
    fun i _ => hr i
  have hma : Integrable (fun ω => Z m ω + Z a ω / 2) P := hm.add (ha.div_const 2)
  have hmab : Integrable (fun ω => Z m ω + Z a ω / 2 + Z b ω / 2) P :=
    hma.add (hb.div_const 2)
  rw [integral_add (integrable_const _) h.finite,
    integral_add hmab hs, integral_add hma (hb.div_const 2),
    integral_add hm (ha.div_const 2), integral_div, integral_div,
    integral_finsetSum _ (fun i _ => hr i), integral_const, probReal_univ, one_smul] at hi
  unfold D
  rw [Finset.sum_neg_distrib]
  linarith only [hi]

theorem sum_D_le (h : Factorization P z q m a b r) :
    ∑ i, D P (Z (r i)) ≤ D P (Z q) - log z := by
  obtain ⟨hm, ha, hb⟩ := h.costs_nonneg
  rw [h.sum_D_eq]
  linarith

theorem sum_D_nonneg (h : Factorization P z q m a b r) :
    0 ≤ ∑ i, D P (Z (r i)) :=
  Finset.sum_nonneg fun i _ => h.D_nonneg i

end Factorization

section Matrix

/-- A pointwise estimate before integrating. Retaining the full exponential
remainder also retains the improvement due to missing mass. -/
theorem exp_mul_one_sub_cos_le (x θ : ℝ) :
    exp x * (1 - cos θ) ≤ θ ^ 2 + 4 * (exp x - 1 - x) := by
  have hs : exp (x / 2) ^ 2 = exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  have hgap : (exp (x / 2) - 1) ^ 2 ≤ exp x - 1 - x := by
    linarith only [hs, Real.add_one_le_exp (x / 2)]
  have he : exp x ≤ 2 + 2 * (exp (x / 2) - 1) ^ 2 := by
    linarith only [hs, sq_nonneg (exp (x / 2) - 2)]
  have hc : 1 - cos θ ≤ 2 := by linarith only [Real.neg_one_le_cos θ]
  have h₁ := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (Real.cos_le_one θ))
  have h₂ := mul_le_mul_of_nonneg_left hc (sq_nonneg (exp (x / 2) - 1))
  linarith only [h₁, h₂, hgap, Real.one_sub_sq_div_two_le_cos (x := θ)]

variable {X θ : Ω → ℝ} {R : ℝ}

theorem integrable_exp_mul_cos (he : Integrable (fun ω => exp (X ω)) P)
    (hθ : AEMeasurable θ P) : Integrable (fun ω => exp (X ω) * cos (θ ω)) P := by
  refine he.mul_bdd (c := 1) hθ.cos.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

variable [IsProbabilityMeasure P]

/-- Loss on the part of the pair space seen by the joint law. -/
theorem integral_exp_sub_cos_le (hX : Integrable X P)
    (he : Integrable (fun ω => exp (X ω)) P) (hθ : AEMeasurable θ P)
    (hθ₂ : Integrable (fun ω => θ ω ^ 2) P) :
    (∫ ω, exp (X ω) ∂P) - (∫ ω, exp (X ω) * cos (θ ω) ∂P) ≤
      (∫ ω, θ ω ^ 2 ∂P) + 4 * ((∫ ω, exp (X ω) ∂P) - 1 + D P X) := by
  have hc := integrable_exp_mul_cos he hθ
  have hg := (he.sub' (integrable_const (1 : ℝ))).sub' hX
  have h := integral_mono (he.sub' hc) (hθ₂.add (hg.const_mul 4)) (fun ω => by
    simpa only [Pi.add_apply, mul_sub, mul_one] using exp_mul_one_sub_cos_le (X ω) (θ ω))
  rw [integral_sub he hc, integral_add' hθ₂ (hg.const_mul 4), integral_const_mul,
    integral_sub (he.sub' (integrable_const _)) hX, integral_sub he (integrable_const _),
    integral_const, probReal_univ, one_smul] at h
  simpa only [D, sub_eq_add_neg] using h

/-- The omitted real contribution can have either sign. -/
def Omission (P : Measure Ω) (X θ : Ω → ℝ) (R : ℝ) : Prop :=
  |R - (∫ ω, exp (X ω) * cos (θ ω) ∂P)| ≤ 1 - (∫ ω, exp (X ω) ∂P)

theorem Omission.le_D (ho : Omission P X θ R) (hX : Integrable X P)
    (he : Integrable (fun ω => exp (X ω)) P) :
    |R - (∫ ω, exp (X ω) * cos (θ ω) ∂P)| ≤ D P X :=
  le_trans ho (one_sub_integral_exp_le_D hX he)

/-- The support estimate gives a slightly sharper constant by keeping the missing
mass in the exponential remainder until after accounting for the omission. -/
theorem matrix_deficit_le_four (hX : Integrable X P)
    (he : Integrable (fun ω => exp (X ω)) P) (hm : (∫ ω, exp (X ω) ∂P) ≤ 1)
    (hθ : AEMeasurable θ P) (hθ₂ : Integrable (fun ω => θ ω ^ 2) P)
    (ho : Omission P X θ R) :
    1 - R ≤ 4 * D P X + ∫ ω, θ ω ^ 2 ∂P := by
  have hl := (abs_le.mp ho).1
  linarith only [hm, hl, integral_exp_sub_cos_le hX he hθ hθ₂]

/-- Version for applications in which only the coarser omission bound by `D`
has been retained. -/
theorem matrix_deficit_le_of_omission_le_D (hX : Integrable X P)
    (he : Integrable (fun ω => exp (X ω)) P) (hm : (∫ ω, exp (X ω) ∂P) ≤ 1)
    (hθ : AEMeasurable θ P) (hθ₂ : Integrable (fun ω => θ ω ^ 2) P)
    (ho : |R - (∫ ω, exp (X ω) * cos (θ ω) ∂P)| ≤ D P X) :
    1 - R ≤ 6 * D P X + ∫ ω, θ ω ^ 2 ∂P := by
  linarith only [hm, (abs_le.mp ho).1, integral_exp_sub_cos_le hX he hθ hθ₂, D_nonneg hX he hm]

/-- The Section 24 real matrix deficit. Here `R` is the real part of the full element. -/
theorem matrix_deficit_le (hX : Integrable X P)
    (he : Integrable (fun ω => exp (X ω)) P) (hm : (∫ ω, exp (X ω) ∂P) ≤ 1)
    (hθ : AEMeasurable θ P) (hθ₂ : Integrable (fun ω => θ ω ^ 2) P)
    (ho : Omission P X θ R) :
    1 - R ≤ 6 * D P X + ∫ ω, θ ω ^ 2 ∂P := by
  exact matrix_deficit_le_of_omission_le_D hX he hm hθ hθ₂ (ho.le_D hX he)

end Matrix

section Summation

variable {z : ℝ} {q m a b : Ω → ℝ}

/-- Phase for the edge from slab `i` to its successor. -/
def phase {n : ℕ} (t : ℝ) (F : Fin (n + 1) → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  t * (F i.succ ω - F i.castSucc ω)

theorem integral_phase_sq {n : ℕ} (t : ℝ) (F : Fin (n + 1) → Ω → ℝ) (i : Fin n) :
    (∫ ω, phase t F i ω ^ 2 ∂P) =
      t ^ 2 * ∫ ω, |F i.succ ω - F i.castSucc ω| ^ 2 ∂P := by
  simp only [phase, mul_pow, sq_abs, integral_const_mul]

namespace Factorization

variable [IsProbabilityMeasure P]

section Finite

variable [Fintype ι] {r : ι → Ω → ℝ}

theorem matrix_deficit_le (h : Factorization P z q m a b r) (i : ι)
    {θ : Ω → ℝ} {R : ℝ} (hθ : AEMeasurable θ P)
    (hθ₂ : Integrable (fun ω => θ ω ^ 2) P) (ho : Omission P (Z (r i)) θ R) :
    1 - R ≤ 6 * D P (Z (r i)) + ∫ ω, θ ω ^ 2 ∂P :=
  PairEntropy.matrix_deficit_le (h.integrable_Z i) (h.pair i).integrable_exp
    (h.pair i).integral_exp_le_one hθ hθ₂ ho

theorem sum_matrix_deficit_le (h : Factorization P z q m a b r)
    {θ : ι → Ω → ℝ} {R : ι → ℝ} (hθ : ∀ i, AEMeasurable (θ i) P)
    (hθ₂ : ∀ i, Integrable (fun ω => θ i ω ^ 2) P)
    (ho : ∀ i, Omission P (Z (r i)) (θ i) (R i)) :
    ∑ i, (1 - R i) ≤ 6 * (D P (Z q) - log z) + ∑ i, ∫ ω, θ i ω ^ 2 ∂P := by
  refine (Finset.sum_le_sum fun i _ => h.matrix_deficit_le i (hθ i) (hθ₂ i) (ho i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left h.sum_D_le (by norm_num)) le_rfl

end Finite

variable {n : ℕ} {r : Fin n → Ω → ℝ} {t : ℝ} {F : Fin (n + 1) → Ω → ℝ} {R : Fin n → ℝ}

/-- The increment version only needs square integrability of the slab observables. -/
theorem sum_matrix_deficit_le_increments (h : Factorization P z q m a b r)
    (hF : ∀ j, MemLp (F j) 2 P) (ho : ∀ i, Omission P (Z (r i)) (phase t F i) (R i)) :
    ∑ i, (1 - R i) ≤ 6 * (D P (Z q) - log z) +
      t ^ 2 * ∑ i : Fin n, ∫ ω, |F i.succ ω - F i.castSucc ω| ^ 2 ∂P := by
  have hθ (i : Fin n) : AEMeasurable (phase t F i) P :=
    aemeasurable_const.mul ((hF i.succ).aemeasurable.sub (hF i.castSucc).aemeasurable)
  have hθ₂ (i : Fin n) : Integrable (fun ω => phase t F i ω ^ 2) P := by
    simp only [phase, mul_pow]
    exact ((hF i.succ).sub (hF i.castSucc)).integrable_sq.const_mul (t ^ 2)
  simpa only [integral_phase_sq, Finset.mul_sum] using h.sum_matrix_deficit_le hθ hθ₂ ho

/-- Transfer any pointwise real deficit estimate to the final summed expression. -/
theorem sum_le_of_deficit (h : Factorization P z q m a b r)
    (hF : ∀ j, MemLp (F j) 2 P) (ho : ∀ i, Omission P (Z (r i)) (phase t F i) (R i))
    {C : ℝ} (hC : 0 ≤ C) {T : Fin n → ℝ} (ht : ∀ i, T i ≤ C * (1 - R i)) :
    ∑ i, T i ≤ C * (6 * (D P (Z q) - log z) +
      t ^ 2 * ∑ i : Fin n, ∫ ω, |F i.succ ω - F i.castSucc ω| ^ 2 ∂P) := by
  refine (Finset.sum_le_sum fun i _ => ht i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sum_matrix_deficit_le_increments hF ho) hC

end Factorization

end Summation

section Densities

/- All densities and kernels in this section are evaluated on the joint space,
   e.g. `p j ω` means the density at the j-th coordinate of ω. -/

variable {n : ℕ}

/-- Pair numerator divided by the adjacent-pair density on its support. -/
def pairRatio (p : Fin (n + 1) → Ω → ℝ) (pair L : Fin n → Ω → ℝ)
    (i : Fin n) (ω : Ω) : ℝ :=
  √(p i.castSucc ω) * L i ω * √(p i.succ ω) / pair i ω

/-- Endpoint reference relative to the corresponding marginal. -/
def endpointRatio (A p : Ω → ℝ) (ω : Ω) : ℝ := A ω ^ 2 / p ω

/-- Ratio of the chain with one-step densities `pair i / p i` to the law of density `f`. -/
def markovRatio (f : Ω → ℝ) (p : Fin (n + 1) → Ω → ℝ) (pair : Fin n → Ω → ℝ)
    (ω : Ω) : ℝ :=
  p 0 ω * (∏ i, pair i ω / p i.castSucc ω) / f ω

/-- Ratio of the normalized transfer product to the law of density `f`. -/
def referenceRatio (z : ℝ) (f A B : Ω → ℝ) (L : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  A ω * (∏ i, L i ω) * B ω / z / f ω

private theorem prod_succ_div (u : Fin (n + 1) → ℝ) (hu : ∀ i, 0 < u i) :
    (∏ i : Fin n, u i.succ / u i.castSucc) = u (Fin.last n) / u 0 := by
  have hp : 0 < ∏ i : Fin n, u i.castSucc := Finset.prod_pos fun i _ => hu _
  rw [Finset.prod_div_distrib, div_eq_div_iff hp.ne' (hu 0).ne']
  simpa only [mul_comm] using (Fin.prod_univ_succ u).symm.trans (Fin.prod_univ_castSucc u)

private theorem transition_mul_pair {x y s : ℝ} (l : ℝ) (hx : 0 < x) (hs : 0 < s) :
    s / x * (√x * l * √y / s) = l * (√y / √x) := by
  rw [div_mul_div_comm, mul_comm s, mul_div_mul_right _ _ hs.ne', ← mul_div_assoc,
    div_eq_div_iff hx.ne' (Real.sqrt_pos.mpr hx).ne']
  calc
    _ = √x ^ 2 * (l * √y) := by ring
    _ = _ := by rw [Real.sq_sqrt hx.le, mul_comm]

variable {z : ℝ} {f A B : Ω → ℝ} {p : Fin (n + 1) → Ω → ℝ}
    {pair L : Fin n → Ω → ℝ}

omit [MeasurableSpace Ω] in
/-- Cancellation of all interior marginal densities. The same formula covers zero edges. -/
theorem density_factor (hz : 0 < z) (ω : Ω) (hf : 0 < f ω) (hA : 0 ≤ A ω) (hB : 0 ≤ B ω)
    (hp : ∀ j, 0 < p j ω) (hpair : ∀ i, 0 < pair i ω) :
    z * referenceRatio z f A B L ω = markovRatio f p pair ω *
      √(endpointRatio A (p 0) ω) * √(endpointRatio B (p (Fin.last n)) ω) *
        ∏ i, pairRatio p pair L i ω := by
  have hprod : (∏ i, pair i ω / p i.castSucc ω) * (∏ i, pairRatio p pair L i ω) =
      (∏ i, L i ω) * (√(p (Fin.last n) ω) / √(p 0 ω)) := by
    rw [← Finset.prod_mul_distrib,
      ← prod_succ_div (fun j => √(p j ω)) (fun j => Real.sqrt_pos.mpr (hp j)),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => transition_mul_pair (L i ω) (hp _) (hpair i)
  unfold referenceRatio markovRatio endpointRatio
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq hA, Real.sqrt_sq hB]
  calc
    _ = p 0 ω * ((∏ i, pair i ω / p i.castSucc ω) * (∏ i, pairRatio p pair L i ω)) / f ω *
        (A ω / √(p 0 ω)) * (B ω / √(p (Fin.last n) ω)) := by
      rw [hprod]
      have hx := Real.sqrt_pos.mpr (hp 0)
      have hy := Real.sqrt_pos.mpr (hp (Fin.last n))
      field_simp
      rw [Real.sq_sqrt (hp 0).le]
    _ = _ := by ring

/-- Build the full entropy input from the original densities. There is no hypothesis
that `f` is Markov, or that the log of an individual marginal or kernel is integrable. -/
theorem Factorization.of_densities (hz : 0 < z)
    (hs : ∀ᵐ ω ∂P, 0 < f ω ∧ 0 ≤ A ω ∧ 0 ≤ B ω ∧
      (∀ j, 0 < p j ω) ∧ ∀ i, 0 < pair i ω)
    (hfinite : Integrable (Z (referenceRatio z f A B L)) P)
    (hm : UnitMass P (markovRatio f p pair))
    (ha : UnitMass P (endpointRatio A (p 0)))
    (hb : UnitMass P (endpointRatio B (p (Fin.last n))))
    (hr : ∀ i, UnitMass P (pairRatio p pair L i)) :
    Factorization P z (referenceRatio z f A B L) (markovRatio f p pair)
      (endpointRatio A (p 0)) (endpointRatio B (p (Fin.last n))) (pairRatio p pair L) := by
  refine ⟨hz, hfinite, hm, ha, hb, hr, ?_⟩
  filter_upwards [hs] with ω hω
  exact density_factor hz ω hω.1 hω.2.1 hω.2.2.1 hω.2.2.2.1 hω.2.2.2.2

end Densities

section Measures

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Pullback from a marginal or pair law to the joint probability space. -/
theorem UnitMass.comp {x : Ω → S} {u : S → ℝ} (h : UnitMass (P.map x) u)
    (hx : AEMeasurable x P) : UnitMass P (u ∘ x) := by
  refine ⟨ae_of_ae_map hx h.pos, h.integrable.comp_aemeasurable hx, ?_⟩
  exact (integral_map hx h.integrable.aestronglyMeasurable).symm.trans_le h.bound

theorem UnitMass.congr {s : Ω → ℝ} (h : UnitMass P r) (he : r =ᵐ[P] s) : UnitMass P s := by
  refine ⟨?_, h.integrable.congr he, (integral_congr_ae he).symm.trans_le h.bound⟩
  filter_upwards [h.pos, he] with ω hp hw
  exact hw ▸ hp

/-- Real density of the absolutely continuous part of `Q` with respect to `P`.
Absolute continuity in the opposite direction ensures positivity under `P`. -/
def rnRatio (P Q : Measure Ω) (ω : Ω) : ℝ := (Q.rnDeriv P ω).toReal

variable {Q : Measure Ω}

theorem measurable_rnRatio (P Q : Measure Ω) : Measurable (rnRatio P Q) :=
  (Measure.measurable_rnDeriv Q P).ennreal_toReal

theorem Z_rnRatio [SigmaFinite P] [SigmaFinite Q] (h : P ≪ Q) :
    Z (rnRatio P Q) =ᵐ[P] -llr P Q :=
  (neg_llr h).symm

theorem UnitMass.of_measure [SigmaFinite P] [IsFiniteMeasure Q] (h : P ≪ Q)
    (hm : Q.real Set.univ ≤ 1) : UnitMass P (rnRatio P Q) := by
  refine ⟨?_, Measure.integrable_toReal_rnDeriv, ?_⟩
  · filter_upwards [exp_neg_llr h] with ω hw
    exact (Real.exp_pos _).trans_eq hw
  · unfold rnRatio
    rw [Measure.integral_toReal_rnDeriv']
    exact (sub_le_self _ measureReal_nonneg).trans hm

theorem D_rnRatio [SigmaFinite P] [SigmaFinite Q] (h : P ≪ Q) :
    D P (Z (rnRatio P Q)) = ∫ ω, llr P Q ω ∂P := by
  unfold D
  rw [integral_congr_ae (Z_rnRatio h), integral_neg', neg_neg]

theorem D_rnRatio_map {x : Ω → S} {A : Measure S} [IsFiniteMeasure P] [SigmaFinite A]
    (hx : AEMeasurable x P) (hA : P.map x ≪ A) :
    D P (Z (rnRatio (P.map x) A ∘ x)) = ∫ y, llr (P.map x) A y ∂P.map x := by
  rw [← D_rnRatio hA]
  unfold D
  have hm : Measurable (Z (rnRatio (P.map x) A)) := measurable_llr _ _
  rw [integral_map hx hm.aestronglyMeasurable]
  rfl

theorem D_rnRatio_eq_klDiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : P ≪ Q) :
    D P (Z (rnRatio P Q)) = (InformationTheory.klDiv P Q).toReal := by
  rw [D_rnRatio h, InformationTheory.toReal_klDiv_of_measure_eq h (by simp)]

theorem integrable_Z_rnRatio_iff [SigmaFinite P] [SigmaFinite Q] (h : P ≪ Q) :
    Integrable (Z (rnRatio P Q)) P ↔ Integrable (llr P Q) P := by
  rw [integrable_congr (Z_rnRatio h), integrable_neg_iff]

theorem integrable_Z_rnRatio_map_iff {x : Ω → S} {A : Measure S}
    [IsFiniteMeasure P] [SigmaFinite A] (hx : AEMeasurable x P) (hA : P.map x ≪ A) :
    Integrable (Z (rnRatio (P.map x) A ∘ x)) P ↔ Integrable (llr (P.map x) A) (P.map x) := by
  have hm : Measurable (Z (rnRatio (P.map x) A)) := measurable_llr _ _
  rw [← integrable_Z_rnRatio_iff hA, integrable_map_measure hm.aestronglyMeasurable hx]
  rfl

/-- Identification on the support of `P`, including when `Q` has extra support. -/
theorem rnRatio_eq_div {ν : Measure Ω} [SigmaFinite P] [SigmaFinite Q] [SigmaFinite ν]
    (hp : P ≪ ν) (hq : Q ≪ ν) :
    rnRatio P Q =ᵐ[P] fun ω => rnRatio ν Q ω / rnRatio ν P ω := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := P) hq, Measure.inv_rnDeriv hp] with ω h₁ h₂
  unfold rnRatio
  rw [← h₁, Pi.mul_apply, ← h₂, Pi.inv_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv]

/-- Ordinary numerator/denominator densities against a common base measure. -/
theorem rnRatio_of_densities {ν : Measure Ω} [SigmaFinite P] [SigmaFinite Q] [SigmaFinite ν]
    {p k : Ω → ℝ} (hp : AEMeasurable p ν) (hk : AEMeasurable k ν)
    (hp₀ : ∀ᵐ ω ∂ν, 0 ≤ p ω) (hk₀ : ∀ᵐ ω ∂ν, 0 ≤ k ω)
    (hP : P = ν.withDensity (fun ω => ENNReal.ofReal (p ω)))
    (hQ : Q = ν.withDensity (fun ω => ENNReal.ofReal (k ω))) :
    rnRatio P Q =ᵐ[P] fun ω => k ω / p ω := by
  have hpν : P ≪ ν := hP.symm ▸ withDensity_absolutelyContinuous _ _
  have hqν : Q ≪ ν := hQ.symm ▸ withDensity_absolutelyContinuous _ _
  refine (rnRatio_eq_div hpν hqν).trans (hpν.ae_eq ?_)
  rw [hP, hQ]
  filter_upwards [Measure.rnDeriv_withDensity₀ ν hp.ennreal_ofReal,
    Measure.rnDeriv_withDensity₀ ν hk.ennreal_ofReal, hp₀, hk₀] with ω ep ek h₁ h₂
  unfold rnRatio
  rw [ep, ek, ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂]

section Joint

variable [Fintype ι] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {M : Measure Ω} [IsProbabilityMeasure M] {A : Measure S} {B : Measure T}
    [IsFiniteMeasure A] [IsFiniteMeasure B] {x : Ω → S} {y : Ω → T}
    {z : ℝ} {r : ι → Ω → ℝ}

/-- Input in terms of actual reference measures. The pair ratios can be given
directly on the joint space. Only the relative entropy against `Q` must be finite. -/
theorem Factorization.of_measures (hz : 0 < z) (hQ : InformationTheory.klDiv P Q ≠ ∞)
    (hM : P ≪ M) (hx : AEMeasurable x P) (hy : AEMeasurable y P)
    (hA : P.map x ≪ A) (hB : P.map y ≪ B)
    (ma : A.real Set.univ ≤ 1) (mb : B.real Set.univ ≤ 1)
    (hr : ∀ i, UnitMass P (r i))
    (hf : ∀ᵐ ω ∂P, z * rnRatio P Q ω = rnRatio P M ω *
      √(rnRatio (P.map x) A (x ω)) * √(rnRatio (P.map y) B (y ω)) * ∏ i, r i ω) :
    Factorization P z (rnRatio P Q) (rnRatio P M)
      (rnRatio (P.map x) A ∘ x) (rnRatio (P.map y) B ∘ y) r := by
  obtain ⟨hPQ, hi⟩ := InformationTheory.klDiv_ne_top_iff.mp hQ
  exact ⟨hz, hi.neg.congr (Z_rnRatio hPQ).symm, UnitMass.of_measure hM (by simp),
    (UnitMass.of_measure hA ma).comp hx, (UnitMass.of_measure hB mb).comp hy, hr, hf⟩

omit [IsProbabilityMeasure Q] in
/-- In particular all the subtracted KL terms in the entropy identity are finite. -/
theorem Factorization.finite_klDiv
    (h : Factorization P z (rnRatio P Q) (rnRatio P M)
      (rnRatio (P.map x) A ∘ x) (rnRatio (P.map y) B ∘ y) r)
    (hM : P ≪ M) (hx : AEMeasurable x P) (hy : AEMeasurable y P)
    (hA : P.map x ≪ A) (hB : P.map y ≪ B) :
    InformationTheory.klDiv P M ≠ ∞ ∧ InformationTheory.klDiv (P.map x) A ≠ ∞ ∧
      InformationTheory.klDiv (P.map y) B ≠ ∞ := by
  obtain ⟨hm, ha, hb, _⟩ := h.integrable_logs
  exact ⟨InformationTheory.klDiv_ne_top hM ((integrable_Z_rnRatio_iff hM).mp hm),
    InformationTheory.klDiv_ne_top hA ((integrable_Z_rnRatio_map_iff hx hA).mp ha),
    InformationTheory.klDiv_ne_top hB ((integrable_Z_rnRatio_map_iff hy hB).mp hb)⟩

/-- The entropy identity with likelihoods on the original marginal spaces.
The half-weighted terms have no additive mass correction. -/
theorem Factorization.sum_D_eq_llr
    (h : Factorization P z (rnRatio P Q) (rnRatio P M)
      (rnRatio (P.map x) A ∘ x) (rnRatio (P.map y) B ∘ y) r)
    (hQ : P ≪ Q) (hM : P ≪ M) (hx : AEMeasurable x P) (hy : AEMeasurable y P)
    (hA : P.map x ≪ A) (hB : P.map y ≪ B) :
    ∑ i, D P (Z (r i)) = (InformationTheory.klDiv P Q).toReal - log z -
      (InformationTheory.klDiv P M).toReal -
      (∫ u, llr (P.map x) A u ∂P.map x) / 2 - (∫ v, llr (P.map y) B v ∂P.map y) / 2 := by
  rw [h.sum_D_eq, D_rnRatio_eq_klDiv hQ, D_rnRatio_eq_klDiv hM,
    D_rnRatio_map hx hA, D_rnRatio_map hy hB]

end Joint

end Measures

section Support

variable {Q : Measure Ω} {θ : Ω → ℝ}

/-- On a pair space, the singular part of the amplitude measure is exactly the
omitted contribution. The angle is evaluated for the full amplitude measure. -/
theorem Omission.of_measure [SigmaFinite P] [IsFiniteMeasure Q] (h : P ≪ Q)
    (hm : Q.real Set.univ ≤ 1) (hθ : AEMeasurable θ Q) :
    Omission P (Z (rnRatio P Q)) θ (∫ ω, cos (θ ω) ∂Q) := by
  have he := (UnitMass.of_measure h hm).exp_Z
  have hc (ω : Ω) : ‖cos (θ ω)‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hi := Integrable.of_bound hθ.cos.aestronglyMeasurable 1 (ae_of_all _ hc)
  have hsing := hi.mono_measure (Measure.singularPart_le Q P)
  have hac := hi.mono_measure (Measure.withDensity_rnDeriv_le Q P)
  have hsplit := integral_add_measure hsing hac
  rw [Measure.singularPart_add_rnDeriv, integral_withDensity_eq_integral_toReal_smul
    (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)] at hsplit
  have hb := norm_integral_le_of_norm_le_const (μ := Q.singularPart P)
    (f := fun ω => cos (θ ω)) (ae_of_all _ hc)
  rw [Real.norm_eq_abs, one_mul] at hb
  have hprod : (fun ω => exp (Z (rnRatio P Q) ω) * cos (θ ω)) =ᵐ[P]
      fun ω => (Q.rnDeriv P ω).toReal • cos (θ ω) := by
    filter_upwards [he] with ω hw
    rw [hw]
    rfl
  unfold Omission
  rw [hsplit, integral_congr_ae hprod, add_sub_cancel_right, integral_congr_ae he]
  unfold rnRatio
  rw [Measure.integral_toReal_rnDeriv']
  linarith only [hm, hb]

/-- Transfer the support estimate from a pair space to any joint realization. -/
theorem Omission.comp {S : Type*} [MeasurableSpace S] {x : Ω → S} {X θ : S → ℝ} {R : ℝ}
    (h : Omission (P.map x) X θ R) (hx : AEMeasurable x P)
    (hX : AEMeasurable X (P.map x)) (hθ : AEMeasurable θ (P.map x)) :
    Omission P (X ∘ x) (θ ∘ x) R := by
  unfold Omission at h
  rw [integral_map hx (f := fun y => exp (X y) * cos (θ y))
    (hX.exp.mul hθ.cos).aestronglyMeasurable,
    integral_map hx hX.exp.aestronglyMeasurable] at h
  exact h

theorem Omission.congr {X X' θ' : Ω → ℝ} {R : ℝ} (h : Omission P X θ R)
    (hX : X =ᵐ[P] X') (hθ : θ =ᵐ[P] θ') : Omission P X' θ' R := by
  have he : (fun ω => exp (X ω)) =ᵐ[P] fun ω => exp (X' ω) := hX.fun_comp exp
  have hc : (fun ω => exp (X ω) * cos (θ ω)) =ᵐ[P] fun ω => exp (X' ω) * cos (θ' ω) :=
    he.mul (hθ.fun_comp cos)
  unfold Omission at h ⊢
  rwa [integral_congr_ae he, integral_congr_ae hc] at h

end Support

/-- One pair at a time. Here `x` is the pair projection, `Q` the measure with
density equal to the pair numerator, and `φ` the phase on the *full* pair space.
The hypothesis `hr` can be obtained using `rnRatio_of_densities`. -/
theorem pair_of_measure {S : Type*} [MeasurableSpace S] [IsFiniteMeasure P]
    {x : Ω → S} {Q : Measure S} [IsFiniteMeasure Q] {φ : S → ℝ} {θ : Ω → ℝ}
    (hx : AEMeasurable x P) (hQ : P.map x ≪ Q) (hm : Q.real Set.univ ≤ 1)
    (hr : rnRatio (P.map x) Q ∘ x =ᵐ[P] r)
    (hφ : AEMeasurable φ Q) (hθ : φ ∘ x =ᵐ[P] θ) :
    UnitMass P r ∧ Omission P (Z r) θ (∫ u, cos (φ u) ∂Q) := by
  have hmz : Measurable (Z (rnRatio (P.map x) Q)) := measurable_llr _ _
  refine ⟨((UnitMass.of_measure hQ hm).comp hx).congr hr, ?_⟩
  exact ((Omission.of_measure hQ hm hφ).comp hx hmz.aemeasurable (hφ.mono_ac hQ)).congr
    (hr.fun_comp log) hθ

/-- A direct input for a pair whose law has density `p` and whose nonnegative
matrix amplitude is `k` against `ν`. The mass bound is on the entire pair space,
whereas strict positivity of the amplitude is needed only under the pair law. -/
theorem pair_of_densities {S : Type*} [MeasurableSpace S] [IsFiniteMeasure P]
    {ν : Measure S} [SigmaFinite ν] {x : Ω → S} {p k φ : S → ℝ}
    (hx : AEMeasurable x P) (hp : AEMeasurable p ν) (hp₀ : ∀ᵐ u ∂ν, 0 ≤ p u)
    (hlaw : P.map x = ν.withDensity (fun u => ENNReal.ofReal (p u)))
    (hk : Integrable k ν) (hk₀ : ∀ᵐ u ∂ν, 0 ≤ k u) (hkpos : ∀ᵐ u ∂P.map x, 0 < k u)
    (hm : (∫ u, k u ∂ν) ≤ 1) (hφ : AEMeasurable φ ν) :
    UnitMass P (fun ω => k (x ω) / p (x ω)) ∧
      Omission P (Z (fun ω => k (x ω) / p (x ω))) (φ ∘ x)
        (∫ u, k u * cos (φ u) ∂ν) := by
  let Q := ν.withDensity (fun u => ENNReal.ofReal (k u))
  have he : (∫⁻ u, ENNReal.ofReal (k u) ∂ν) = ENNReal.ofReal (∫ u, k u ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hk hk₀).symm
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity (he ▸ ENNReal.ofReal_ne_top)
  have hmass : Q.real Set.univ ≤ 1 := by
    unfold Q
    rw [measureReal_def, withDensity_apply _ .univ, Measure.restrict_univ, he,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hk₀)]
    exact hm
  have hac : P.map x ≪ ν := hlaw.symm ▸ withDensity_absolutelyContinuous _ _
  have hQ : P.map x ≪ Q := by
    rw [← Measure.ae_le_iff_absolutelyContinuous]
    intro s hs
    have hs' : ∀ᵐ u ∂ν, ENNReal.ofReal (k u) ≠ 0 → u ∈ s :=
      (ae_withDensity_iff' hk.aemeasurable.ennreal_ofReal).mp hs
    filter_upwards [hac.ae_le hs', hkpos] with u hu hku
    exact hu (ENNReal.ofReal_pos.mpr hku).ne'
  have hr := rnRatio_of_densities (Q := Q) hp hk.aemeasurable hp₀ hk₀ hlaw rfl
  have hi : (∫ u, cos (φ u) ∂Q) = ∫ u, k u * cos (φ u) ∂ν := by
    unfold Q
    rw [integral_withDensity_eq_integral_toReal_smul₀ hk.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hk₀] with u hu
    rw [ENNReal.toReal_ofReal hu, smul_eq_mul]
  rw [← hi]
  exact pair_of_measure hx hQ hmass (ae_of_ae_map hx hr)
    (hφ.mono_ac (withDensity_absolutelyContinuous ν _)) Filter.EventuallyEq.rfl

/-- The same mass argument for an endpoint or the full joint law. -/
theorem UnitMass.of_map_density {S : Type*} [MeasurableSpace S] [IsFiniteMeasure P]
    {ν : Measure S} [SigmaFinite ν] {x : Ω → S} {p k : S → ℝ}
    (hx : AEMeasurable x P) (hp : AEMeasurable p ν) (hp₀ : ∀ᵐ u ∂ν, 0 ≤ p u)
    (hlaw : P.map x = ν.withDensity (fun u => ENNReal.ofReal (p u)))
    (hk : Integrable k ν) (hk₀ : ∀ᵐ u ∂ν, 0 ≤ k u) (hkpos : ∀ᵐ u ∂P.map x, 0 < k u)
    (hm : (∫ u, k u ∂ν) ≤ 1) :
    UnitMass P (fun ω => k (x ω) / p (x ω)) :=
  (pair_of_densities (φ := fun _ => 0) hx hp hp₀ hlaw hk hk₀ hkpos hm aemeasurable_const).1

end Ordered.PairEntropy
