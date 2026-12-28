-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesBridge
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Ordered.Proofs.RingModesData

/-!
# Continuous angle and the real oscillator coordinates
Recombine the opposite
Hartley blocks without assigning an extra copy of the zero mode.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

/-- Summing finitely many independent centered normals adds their
variances. The formula allows degenerate projections. -/
theorem sum_normals {Ω K : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset K) (X : K → Ω → ℝ) (q : K → ℝ)
    (hi : iIndepFun X μ)
    (hn : ∀ k, ∃ v : ℝ≥0, (v:ℝ) = q k ∧ HasLaw (X k) (gaussianReal 0 v) μ)
    (hm : ∀ k, Measurable (X k)) :
    ∃ v : ℝ≥0, (v:ℝ) = ∑ k ∈ s, q k ∧
      HasLaw (fun z => ∑ k ∈ s, X k z) (gaussianReal 0 v) μ := by
  choose v hv hl using hn
  have hmeas : Measurable (fun z => ∑ k ∈ s, X k z) :=
    Finset.measurable_fun_sum _ (fun i _ => hm i)
  refine ⟨∑ k ∈ s, v k, by simp [hv], hmeas.aemeasurable, ?_⟩
  let _ : IsProbabilityMeasure (μ.map (fun z => ∑ k ∈ s, X k z)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,measure_univ]⟩
  apply Measure.ext_of_charFun
  rw [(hi.restrict s).charFun_map_fun_finsetSum_eq_prod (fun i _ => (hm i).aemeasurable)]
  funext t
  simp only [Finset.prod_apply, (hl _).map_eq, charFun_gaussianReal,
    Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div,Finset.sum_mul]

def trig (k : ℤ) (a : ℝ) := cos (k*a) + sin (k*a)

theorem trig_filter (f : ℝ → ℝ) (l : ℕ) (a b : ℝ) :
    ∑ k ∈ low l, f |(k:ℝ)| * (trig k a * trig k b) =
    ∑ k ∈ low l, cos (k*(a-b)) * f |(k:ℝ)| := by
  let u := fun k : ℤ => f |(k:ℝ)| * sin (k*(a+b))
  have he : ∑ k ∈ low l, u k = ∑ k ∈ low l, -u k := by
    apply sum_bij (fun k _ => -k)
    · intro k hk; simpa only [mem_low,abs_neg] using hk
    · intro i _ j _ e; exact neg_injective e
    · intro k hk; exact ⟨-k, by simpa only [mem_low,abs_neg] using hk,neg_neg _⟩
    · intro k _; simp [u,neg_mul]
  rw [sum_neg_distrib] at he
  have hz : ∑ k ∈ low l, u k = 0 := by linarith
  conv_rhs => rw [← add_zero (∑ k ∈ low l, cos (k*(a-b)) * f |(k:ℝ)|), ← hz]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [trig,u,mul_add,mul_sub,sin_add,cos_sub]
  ring

variable {n : ℕ} {R b : ℝ}

abbrev Channel (n : ℕ) := ℤ × Level n

def support (n l : ℕ) : Finset (Channel n) := low l ×ˢ univ

theorem support_mono (n : ℕ) : Monotone (support n) := by
  intro l r hl k hk
  obtain ⟨h1,h2⟩ := mem_product.mp hk
  exact mem_product.mpr ⟨mem_low.mpr ((mem_low.mp h1).trans (by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 16) hl)), h2⟩

namespace Model

variable (P : Model n R b)

def omega (k : Channel n) := (P.M.band k.2).freq |(k.1:ℝ)|

theorem omega_pos (k : Channel n) : 0 < P.omega k :=
  (P.M.band k.2).freq_pos (abs_nonneg _)

def coeff (k : Channel n) (x : Labels n b) :=
  ⟪P.data.x x.1,P.M.vec |(k.1:ℝ)| k.2⟫ * trig k.1 x.2.2.val

def scalar (T : ℝ) (k : Channel n) (t u : ℝ) :=
  loop (P.omega k) (2*P.omega k) T |t-u|

theorem cont_cov (s : ℝ) (l : ℕ) (x y : Labels n b) :
    (∑ k ∈ support n l, P.coeff k x * P.coeff k y *
      P.scalar (s*b) k (s*P.data.time x) (s*P.data.time y)) =
      P.M.contCov (s*b) l (s*P.data.time x - s*P.data.time y)
        (P.data.angle x - P.data.angle y) (P.data.x x.1) (P.data.x y.1) := by
  let f (q : ℝ) := P.M.entry q (fun r =>
    loop ((P.M.band r).freq q) (2*(P.M.band r).freq q) (s*b)
      |s*P.data.time x - s*P.data.time y|) (P.data.x x.1) (P.data.x y.1)
  rw [support, sum_product]
  refine Eq.trans ?_ (trig_filter f l (P.data.angle x) (P.data.angle y))
  apply sum_congr rfl
  intro k _
  unfold f
  rw [Meridian.entry, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [real_inner_comm (P.data.x y.1)]
  simp only [coeff, scalar, omega]
  change _ = _ * (trig k x.2.2.val * trig k y.2.2.val)
  ring

theorem measurable_coeff (k : Channel n) : Measurable (P.coeff k) := by
  have hi : Measurable (fun x : Labels n b => ⟪P.data.x x.1,P.M.vec |(k.1:ℝ)| k.2⟫) :=
    (measurable_of_countable (fun i => ⟪P.data.x i,P.M.vec |(k.1:ℝ)| k.2⟫)).comp measurable_fst
  unfold coeff
  apply hi.mul
  unfold trig
  fun_prop

end Model

/-- Scalar periodic Gaussian processes on independent real mode blocks.
Only finite lists of times in one scalar process appear in the law input. -/
structure Oscillators (P : Model n R b) (T : ℝ) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  X : Channel n → Ω → ℝ → ℝ
  joint : ∀ k, Measurable (Function.uncurry (X k))
  independent : iIndepFun X μ
  law : ∀ k (r : ℕ) (t : Fin r → ℝ), (∀ i, t i ∈ Set.Icc 0 T) → ∀ a : Fin r → ℝ,
    ∃ q : ℝ≥0, (q:ℝ) = ∑ i, ∑ j, a i * a j * P.scalar T k (t i) (t j) ∧
      HasLaw (fun z => ∑ i, a i * X k z (t i)) (gaussianReal 0 q) μ

attribute [instance] Oscillators.ms Oscillators.prob

end Ordered.RingModes
