-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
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
public import Mathlib.Probability.Distributions.Gaussian.Real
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
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Std.Internal.Order.Automation

/-!
# Flat torus site reflection

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

/-- Sites of a cubic torus, in units of one mesh step. -/
abbrev Site (N : ℕ) := Fin 3 → ZMod N

namespace Site

variable {N : ℕ} [NeZero N] {m : ℕ}

/-- The two bond planes are just before k and k + N/2. -/
def flip (d : Fin 3) (k : ZMod N) (x : Site N) : Site N :=
  Function.update x d (k - 1 - (x d - k))

omit [NeZero N] in
theorem flip_flip (d : Fin 3) (k : ZMod N) : Function.Involutive (flip d k) := by
  intro x
  ext i
  by_cases hi : i = d
  · subst i
    simp [flip]
    ring
  · simp [flip, hi]

def left (m : ℕ) (d : Fin 3) (k : ZMod N) (x : Site N) :=
  if (x d - k).val < m then x else flip d k x

def right (m : ℕ) (d : Fin 3) (k : ZMod N) (x : Site N) :=
  if (x d - k).val < m then flip d k x else x

theorem flip_val (d : Fin 3) (k : ZMod N) (x : Site N) :
    (flip d k x d - k).val = N - 1 - (x d - k).val := by
  have hn : (-1 : ZMod N).val = N - 1 := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact ZMod.val_neg_one n
  simp only [flip, Function.update_self]
  rw [show k - 1 - (x d - k) - k = -1 - (x d - k) by ring,
    ZMod.val_sub (by rw [hn]; have := (x d - k).val_lt; omega), hn]

/-- Each local scalar occurs twice in the two reflected configurations. -/
theorem sum_reflect (m : ℕ) (d : Fin 3) (k : ZMod N) (f : Site N → ℝ) :
    (∑ x, f (left m d k x)) + (∑ x, f (right m d k x)) = 2 * ∑ x, f x := by
  let σ := (flip_flip d k).toPerm
  have hσ : ∑ x, f (flip d k x) = ∑ x, f x := Equiv.sum_comp σ f
  rw [two_mul]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ x, (f (flip d k x) + f x) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold left right
      split <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, hσ]

variable {Γ : Type*} {F : (Site N → Γ) → ℝ}

/-- The only inequality needed from the spin integral at one bond cut. -/
def Reflects (m : ℕ) (F : (Site N → Γ) → ℝ) : Prop :=
  ∀ c d k, 2 * F c ≤ F (c ∘ left m d k) + F (c ∘ right m d k)

def Maximal (F : (Site N → Γ) → ℝ) (c : Site N → Γ) : Prop := ∀ b, F b ≤ F c

omit [NeZero N] in
theorem Maximal.left_copy {c : Site N → Γ} (hc : Maximal F c) (h : Reflects m F)
    (d : Fin 3) (k : ZMod N) : Maximal F (c ∘ left m d k) := by
  intro b
  linarith [h c d k, hc b, hc (c ∘ right m d k)]

/-- Spread the slice at zero backwards by one lattice spacing at a time.
This uses only one of the two maximizing copies at each step. -/
theorem spread (hN : N = 2 * m) (h : Reflects m F) (d : Fin 3)
    {c : Site N → Γ} (hc : Maximal F c) (r : ℕ) (hr : r ≤ m) :
    ∃ (k : ZMod N) (b : Site N → Γ), Maximal F b ∧
      ∀ x : Site N, (x d - k).val < r → b x = c (Function.update x d 0) := by
  have hn := NeZero.pos N
  induction r with
  | zero => exact ⟨0, c, hc, fun _ hx => (Nat.not_lt_zero _ hx).elim⟩
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      refine ⟨0, c, hc, fun x hx => ?_⟩
      rw [sub_zero] at hx
      have hx' : x d = 0 := (ZMod.val_eq_zero _).mp (by omega)
      rw [← hx', Function.update_eq_self]
    obtain ⟨k, b, hb, he⟩ := ih (by omega)
    refine ⟨k - 1, b ∘ left m d k, hb.left_copy h d k, fun x hx => ?_⟩
    simp only [Function.comp_apply, left]
    by_cases hx0 : x d - (k - 1) = 0
    · have hd := sub_eq_zero.mp hx0
      have hfar : ¬(x d - k).val < m := by
        rw [hd, show k - 1 - k = -1 by ring]
        have hone : (-1 : ZMod N).val = N - 1 := by
          cases N with
          | zero => omega
          | succ n => exact ZMod.val_neg_one n
        omega
      rw [ite_eq_right hfar, he (flip d k x) (by simp [flip, hd]; omega)]
      simp [flip]
    · have hv : 0 < (x d - (k - 1)).val := Nat.pos_of_ne_zero
        (mt (ZMod.val_eq_zero _).mp hx0)
      have hv1 : (1 : ZMod N).val = 1 := by
        simpa using (ZMod.val_natCast_of_lt (show 1 < N by omega))
      have hs : (x d - k).val < r := by
        rw [show x d - k = x d - (k - 1) - 1 by ring, ZMod.val_sub (by omega)]
        omega
      rw [ite_eq_left (by omega)]
      exact he x hs

theorem freeze (hN : N = 2 * m) (h : Reflects m F) (d : Fin 3)
    {c : Site N → Γ} (hc : Maximal F c) :
    Maximal F (fun x => c (Function.update x d 0)) := by
  obtain ⟨k, b, hb, he⟩ := spread hN h d hc m le_rfl
  have hcopy := hb.left_copy h d k
  convert hcopy using 1
  funext x
  simp only [Function.comp_apply, left]
  split
  · exact (he x ‹_›).symm
  · rw [he (flip d k x) (by rw [flip_val]; have := NeZero.pos N; omega)]
    simp [flip]

/-- Chessboard bound for any even side, with no restriction on the alphabet
beyond finiteness. -/
theorem chessboard [Fintype Γ] (hN : N = 2 * m) (h : Reflects m F)
    (hconst : ∀ a, F (fun _ => a) ≤ 0) (c : Site N → Γ) : F c ≤ 0 := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ F ⟨c, Finset.mem_univ _⟩
  have hmax : Maximal F b := fun x => hb x (Finset.mem_univ _)
  have h₃ := freeze hN h 2 (freeze hN h 1 (freeze hN h 0 hmax)) c
  refine h₃.trans ?_
  have he (x : Site N) : Function.update (Function.update (Function.update x 2 0) 1 0) 0 0 =
      (0 : Site N) := by
    funext i
    fin_cases i <;> simp [Function.update]
  simp_rw [he]
  exact hconst (b 0)

end Site
namespace Bond

open ProbabilityTheory

/-- Gaussian factor for a single crossing bond. The argument x includes
the square root of the mesh spacing. -/
def feature (x z : ℝ) := Real.exp (x * z - x ^ 2 / 2)

theorem crossing (x y : ℝ) :
    (∫ z, feature x z * feature y z ∂gaussianReal 0 1) = Real.exp (x * y) := by
  have h (z : ℝ) : feature x z * feature y z =
      Real.exp (-(x ^ 2 + y ^ 2) / 2) * Real.exp ((x + y) * z) := by
    unfold feature
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [integral_const_mul]
  change _ * mgf (fun z => z) (gaussianReal 0 1) (x + y) = _
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add]
  congr 1
  simp
  ring

variable {r : ℕ}

def noise (r : ℕ) := Measure.pi (fun _ : Fin r => gaussianReal 0 1)

instance (r : ℕ) : IsProbabilityMeasure (noise r) := by unfold noise; infer_instance

def boundary (x z : Fin r → ℝ) := ∏ i, feature (x i) (z i)

theorem crossings (x y : Fin r → ℝ) :
    (∫ z, boundary x z * boundary y z ∂noise r) = ∏ i, Real.exp (x i * y i) := by
  simp only [boundary, ← Finset.prod_mul_distrib, noise]
  rw [integral_fintype_prod_eq_prod (fun i z => feature (x i) z * feature (y i) z)]
  simp_rw [crossing]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (q : Ω → Fin r → ℝ)

/-- Half-configuration integration. All local actions and local scalars
are in the two weights, the only links left are the crossing bonds. -/
def partition (f g : Ω → ℝ) :=
  ∫ u : Ω × Ω, (f u.1 * g u.2) * ∏ i, Real.exp (q u.1 i * q u.2 i) ∂μ.prod μ

def half (f : Ω → ℝ) (z : Fin r → ℝ) := ∫ x, f x * boundary (q x) z ∂μ

def FiniteExpansion (f g : Ω → ℝ) : Prop :=
  Integrable (fun u : (Ω × Ω) × (Fin r → ℝ) =>
    (f u.1.1 * boundary (q u.1.1) u.2) * (g u.1.2 * boundary (q u.1.2) u.2))
    ((μ.prod μ).prod (noise r))

theorem factor [SigmaFinite μ] (f g : Ω → ℝ) (h : FiniteExpansion μ q f g) :
    partition μ q f g = ∫ z, half μ q f z * half μ q g z ∂noise r := by
  unfold FiniteExpansion at h
  refine Eq.trans ?_ ((integral_integral_swap (μ := μ.prod μ) (ν := noise r)
    (f := fun u z => (f u.1 * boundary (q u.1) z) * (g u.2 * boundary (q u.2) z)) h).trans ?_)
  · unfold partition
    apply integral_congr_ae
    filter_upwards with u
    rw [← crossings, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    ring
  · apply integral_congr_ae
    filter_upwards with z
    exact integral_prod_mul (fun x => f x * boundary (q x) z) (fun y => g y * boundary (q y) z)

/-- Logarithmic version of Cauchy-Schwarz with the positive entries
specified by their log partition functions. -/
theorem log_gram {f g : Ω → ℝ} {a b c : ℝ}
    (ha : (∫ z, f z * g z ∂μ) = Real.exp a)
    (hb : (∫ z, f z * f z ∂μ) = Real.exp b)
    (hc : (∫ z, g z * g z ∂μ) = Real.exp c) : 2 * a ≤ b + c := by
  have hf : Integrable (fun z => f z * f z) μ := by
    by_contra h
    exact (Real.exp_pos b).ne (by rw [← hb, integral_undef h])
  have hg : Integrable (fun z => g z * g z) μ := by
    by_contra h
    exact (Real.exp_pos c).ne (by rw [← hc, integral_undef h])
  have hfg : Integrable (fun z => f z * g z) μ := by
    by_contra h
    exact (Real.exp_pos a).ne (by rw [← ha, integral_undef h])
  let t := Real.exp (c - a)
  have h := integral_mono (hfg.const_mul (2*t)) ((hf.const_mul (t*t)).add hg)
    (fun z => show 2*t * (f z * g z) ≤ t*t * (f z * f z) + g z * g z by
      nlinarith [sq_nonneg (t*f z - g z)])
  simp only [Pi.add_apply] at h
  rw [integral_add (hf.const_mul _) hg, integral_const_mul, integral_const_mul, ha, hb, hc,
    mul_assoc 2 t, show t * Real.exp a = Real.exp c by
      unfold t; rw [← Real.exp_add, sub_add_cancel]] at h
  have ht : Real.exp c ≤ t*t * Real.exp b := by linarith
  unfold t at ht
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at ht
  linarith

/-- Exact cut identities to be checked in the lattice model. The dimension
r counts crossing bonds with multiplicity, including both planes. -/
structure Split (a b c : ℝ) where
  Ω : Type
  measurable : MeasurableSpace Ω
  law : Measure Ω
  sigma : SigmaFinite law
  r : ℕ
  q : Ω → Fin r → ℝ
  f : Ω → ℝ
  g : Ω → ℝ
  fg : FiniteExpansion law q f g
  ff : FiniteExpansion law q f f
  gg : FiniteExpansion law q g g
  original : partition law q f g = Real.exp a
  left : partition law q f f = Real.exp b
  right : partition law q g g = Real.exp c

theorem Split.bound {a b c : ℝ} (S : Split a b c) : 2 * a ≤ b + c := by
  let := S.measurable
  let := S.sigma
  exact log_gram (noise S.r) ((factor S.law S.q _ _ S.fg).symm.trans S.original)
    ((factor S.law S.q _ _ S.ff).symm.trans S.left)
    ((factor S.law S.q _ _ S.gg).symm.trans S.right)

end Bond

variable {N m : ℕ} [NeZero N]

/-- Discrete log integral on a homogeneous torus, relative to unit
parameter and divided by physical volume. -/
def homogeneous (F : (Site N → ℝ) → ℝ) (H a : ℝ) :=
  (F (fun _ => a) - F (fun _ => 1)) / H ^ 3

/-- (fpres:reflection). The finite alphabet is the range of the test. -/
theorem site_reflection (hN : N = 2 * m) (F : (Site N → ℝ) → ℝ) {ε H : ℝ}
    (hH : 0 < H) (he : (N : ℝ) * ε = H) (c : Site N → ℝ)
    (hcut : ∀ b : Site N → range c, ∀ d k,
      Bond.Split (F (fun x => b x)) (F (fun x => b (Site.left m d k x)))
        (F (fun x => b (Site.right m d k x)))) :
    F c - F (fun _ => 1) ≤ ε ^ 3 * ∑ x, homogeneous F H (c x) := by
  classical
  let defect := fun b : Site N → range c =>
    F (fun x => b x) - F (fun _ => 1) - ε ^ 3 * ∑ x, homogeneous F H (b x)
  have h : Site.Reflects m defect := by
    intro b d k
    have hs := congrArg (fun u : ℝ => ε ^ 3 * u)
      (Site.sum_reflect m d k (fun x => homogeneous F H (b x)))
    dsimp only [defect, Function.comp_apply] at hs ⊢
    linarith [(hcut b d k).bound]
  have hc (a : range c) : defect (fun _ => a) ≤ 0 := by
    have hn : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 3 := by
      simp [Site, ZMod.card]
    simp only [defect, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, homogeneous]
    rw [← mul_assoc, ← mul_pow, mul_comm ε, he, mul_div_cancel₀ _ (by positivity)]
    exact sub_self _ |>.le
  let b : Site N → range c := fun x => ⟨c x, x, rfl⟩
  exact sub_nonpos.mp (Site.chessboard hN h hc b)

namespace Bond

variable {r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : Ω → Fin r → ℝ}
    {f g : Ω → ℝ}

/-- Gaussian disintegration creates no extra integrability obligation.
The partition is the ordinary Bochner integral, so nonzero value already
entails integrability of the original crossing kernel. -/
theorem finiteExpansion (hq : Measurable q) (hf : Measurable f) (hg : Measurable g)
    (h : partition μ q f g ≠ 0) : FiniteExpansion μ q f g := by
  let F := fun u : Ω × Ω => (f u.1 * g u.2) * ∏ i, Real.exp (q u.1 i * q u.2 i)
  have hi : Integrable F (μ.prod μ) := by
    by_contra hn
    exact h (integral_undef hn)
  have hp (x z : Fin r → ℝ) : 0 < boundary x z :=
    Finset.prod_pos fun i _ => Real.exp_pos _
  unfold FiniteExpansion
  refine (integrable_prod_iff ?_).mpr ⟨Eventually.of_forall (fun u => ?_),?_⟩
  · simp only [boundary,feature]
    fun_prop
  · have hz : Integrable (fun z => boundary (q u.1) z * boundary (q u.2) z) (noise r) := by
      by_contra hn
      have hz := integral_undef hn
      rw [crossings] at hz
      exact (Finset.prod_pos fun i _ => Real.exp_pos _).ne' hz
    exact (hz.const_mul (f u.1 * g u.2)).congr (Eventually.of_forall fun z => by ring)
  · refine hi.norm.congr (Eventually.of_forall fun u => ?_)
    have hx : 0 < ∏ i, Real.exp (q u.1 i * q u.2 i) := Finset.prod_pos fun _ _ => Real.exp_pos _
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hx,← crossings, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (hp _ _),abs_of_pos (hp _ _)]
    ring

/-- A direct constructor using a cut of the lattice Lebesgue integral,
with local scalar weights already included. -/
def Split.of_partition {a b c : ℝ} {X : Type} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (q : X → Fin r → ℝ) (f g : X → ℝ) (hq : Measurable q)
    (hf : Measurable f) (hg : Measurable g)
    (ha : partition μ q f g = Real.exp a) (hb : partition μ q f f = Real.exp b)
    (hc : partition μ q g g = Real.exp c) : Split a b c where
  Ω := X
  measurable := inferInstance
  law := μ
  sigma := inferInstance
  r := r
  q := q
  f := f
  g := g
  fg := finiteExpansion hq hf hg (ha.trans_ne (Real.exp_pos _).ne')
  ff := finiteExpansion hq hf hf (hb.trans_ne (Real.exp_pos _).ne')
  gg := finiteExpansion hq hg hg (hc.trans_ne (Real.exp_pos _).ne')
  original := ha
  left := hb
  right := hc

end Bond

end Ordered.Collars
