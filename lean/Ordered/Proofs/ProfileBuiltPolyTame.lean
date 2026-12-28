-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolyRatio

/-! Power counting. All inputs of the polynomial bounds are collected in one structure. A field is tame of order (n,m,l) when each of its moments is bounded by the scale τⁿ vᵐ ellˡ, τ = t^{1/4}, uniformly in the graph. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

/-- One graph, one time and one random configuration with the bounds of `Rough`. -/
structure Input (c : ℝ) (c' : ℕ → ℝ) where
  k : ℕ
  G : Collars.Grid (Fin k)
  L : Fin k → Fin k → ℝ
  T : ℝ → Fin k → Fin k → ℝ
  (κ β a v : Fin k → ℝ)
  (A₀ M A : ℝ)
  hs : Setting G L T κ β a v A₀ M A c
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : Measure Ω
  prob : IsProbabilityMeasure P
  t : ℝ
  ht : 1 ≤ t
  x : Ω → Fin k → ℝ
  hx : Rough G T v P M t c' x

attribute [instance] Input.mΩ Input.prob

variable {c : ℝ} {c' : ℕ → ℝ}

namespace Input
variable (I : Input c c')

theorem heat : MarkovHeatSemigroup I.G.w I.L I.T c := relax I.hs.heat I.hs.heat_le
include I in
theorem c_pos : 0 < c := I.heat.hA₀
theorem v_pos (i : Fin I.k) : 0 < I.v i := (I.hs.weight.positive i).1

theorem slow (m : ℕ) (hm : m ≤ 16) : Slow I.L (fun i => I.v i^m) := fun i => by
  refine ⟨pow_nonneg (I.v_pos i).le _,?_⟩
  have := I.hs.weight.slow (m:ℤ) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hm) i
  simpa only [zpow_natCast] using this

theorem slow_inv : Slow I.L (fun i => (I.v i)⁻¹) := fun i => by
  refine ⟨inv_nonneg.mpr (I.v_pos i).le,?_⟩
  have := I.hs.weight.slow (-1) (by norm_num) i
  simpa only [zpow_neg_one] using this

/-- The size of the field at time t. -/
def τ := I.t^(1/4:ℝ)

theorem t_pos : 0 < I.t := by linarith [I.ht]
theorem one_le_τ : 1 ≤ I.τ := Real.one_le_rpow I.ht (by norm_num)
theorem τ_pos : 0 < I.τ := by linarith [I.one_le_τ]
theorem τ_pow : I.τ^4 = I.t := by
  unfold τ
  rw [← Real.rpow_natCast,← Real.rpow_mul I.t_pos.le]
  norm_num
theorem τ_sqrt : Real.sqrt I.t = I.τ^2 := by
  rw [← I.τ_pow,show I.τ^4 = (I.τ^2)^2 by ring]
  exact Real.sqrt_sq (by positivity)
theorem τ_rpow (n : ℤ) : I.t^((n:ℝ)/4) = I.τ^n := by
  unfold τ
  rw [← Real.rpow_intCast,← Real.rpow_mul I.t_pos.le]
  congr 1
  ring
theorem one_le_ell : 1 ≤ ell I.t := by unfold ell; linarith [Real.log_nonneg I.ht]

/-- The reference size. -/
def size (n : ℤ) (m l : ℕ) (i : Fin I.k) := I.τ^n * I.v i^m * ell I.t^l

theorem size_pos (n : ℤ) (m l : ℕ) (i : Fin I.k) : 0 < I.size n m l i := by
  have := I.τ_pos
  have := I.v_pos i
  have := zero_lt_one.trans_le I.one_le_ell
  unfold size
  positivity

theorem size_mul (n n' : ℤ) (m m' l l' : ℕ) (i : Fin I.k) :
    I.size n m l i * I.size n' m' l' i = I.size (n+n') (m+m') (l+l') i := by
  unfold size
  rw [zpow_add₀ I.τ_pos.ne',pow_add,pow_add]
  ring

theorem size_mono {n n' : ℤ} (m : ℕ) {l l' : ℕ} (hn : n ≤ n') (hl : l ≤ l') (i : Fin I.k) :
    I.size n m l i ≤ I.size n' m l' i := by
  have h₁ := zpow_le_zpow_right₀ I.one_le_τ hn
  have h₂ := pow_le_pow_right₀ I.one_le_ell hl
  have := I.τ_pos
  have := I.v_pos i
  have := zero_lt_one.trans_le I.one_le_ell
  unfold size
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₂ (by positivity) (by positivity)

end Input

/-- A random field on every input. -/
abbrev Field (c : ℝ) (c' : ℕ → ℝ) := ∀ I : Input c c', I.Ω → Fin I.k → ℝ
/-- A kernel on every input. -/
abbrev Kern (c : ℝ) (c' : ℕ → ℝ) := ∀ I : Input c c', Fin I.k → Fin I.k → ℝ
/-- A deterministic function on every input. -/
abbrev Coeff (c : ℝ) (c' : ℕ → ℝ) := ∀ I : Input c c', Fin I.k → ℝ

/-- All moments have the given size at each vertex. -/
def Tame (n : ℤ) (m l : ℕ) (f : Field c c') : Prop :=
  (∀ I i, AEStronglyMeasurable (fun z => f I z i) I.P) ∧ ∀ q : ℕ, ∃ d, 0 ≤ d ∧ ∀ I i,
    eLpNorm (fun z => f I z i) q I.P ≤ ENNReal.ofReal (d * I.size n m l i)

/-- Row bounds of a nonnegative kernel against the constant and against v. -/
def Row (n : ℤ) (l : ℕ) (K : Kern c c') : Prop :=
  (∀ I i j, 0 ≤ K I i j) ∧ ∃ d, 0 ≤ d ∧ ∀ I i, ∀ m ≤ 1,
    Weighted.act I.G.w (K I) (fun j => I.v j^m) i ≤ d * (I.τ^n * ell I.t^l) * I.v i^m

namespace Tame
variable {n n' : ℤ} {m m' l l' : ℕ} {f g : Field c c'}

theorem congr (hf : Tame n m l f) (h : ∀ I z i, f I z i = g I z i) : Tame n m l g := by
  have : f = g := funext fun I => funext fun z => funext fun i => h I z i
  rwa [← this]

theorem const (g : Coeff c c') (d : ℝ) (hd : 0 ≤ d) (h : ∀ I i, |g I i| ≤ d * I.size n m l i) :
    Tame n m l (fun I _ i => g I i) := by
  refine ⟨fun I i => aestronglyMeasurable_const,fun q => ⟨d,hd,fun I i => ?_⟩⟩
  rcases eq_or_ne q 0 with hq | hq
  · subst hq
    rw [Nat.cast_zero,eLpNorm_exponent_zero aestronglyMeasurable_const]
    exact bot_le
  rw [eLpNorm_const _ (by exact_mod_cast hq) (IsProbabilityMeasure.ne_zero I.P),measure_univ,
    ENNReal.one_rpow,mul_one,Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h I i)

theorem weaken (hf : Tame n m l f) (hn : n ≤ n') (hl : l ≤ l') : Tame n' m l' f :=
  ⟨hf.1,fun q => by
    obtain ⟨d,hd,h⟩ := hf.2 q
    exact ⟨d,hd,fun I i => (h I i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (I.size_mono m hn hl i) hd))⟩⟩

theorem add (hf : Tame n m l f) (hg : Tame n m l g) : Tame n m l (fun I z i => f I z i + g I z i) :=
  ⟨fun I i => (hf.1 I i).add (hg.1 I i),fun q => by
    rcases eq_or_ne q 0 with hq | hq
    · subst hq
      refine ⟨0,le_rfl,fun I i => ?_⟩
      rw [Nat.cast_zero]
      exact (eLpNorm_exponent_zero ((hf.1 I i).add (hg.1 I i))).le.trans bot_le
    obtain ⟨d,hd,h⟩ := hf.2 q
    obtain ⟨e,he,h'⟩ := hg.2 q
    refine ⟨d+e,add_nonneg hd he,fun I i => ?_⟩
    refine (eLpNorm_add_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq)).trans ?_
    have hp := (I.size_pos n m l i).le
    rw [add_mul,ENNReal.ofReal_add (mul_nonneg hd hp) (mul_nonneg he hp)]
    exact add_le_add (h I i) (h' I i)⟩

theorem mul (hf : Tame n m l f) (hg : Tame n' m' l' g) :
    Tame (n+n') (m+m') (l+l') (fun I z i => f I z i * g I z i) :=
  ⟨fun I i => (hf.1 I i).mul (hg.1 I i),fun q => by
    obtain ⟨d,hd,h⟩ := hf.2 (2*q)
    obtain ⟨e,he,h'⟩ := hg.2 (2*q)
    have : ENNReal.HolderTriple ((2*q:ℕ):ℝ≥0∞) ((2*q:ℕ):ℝ≥0∞) (q:ℝ≥0∞) := ⟨by
      push_cast
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),← add_mul,
        ENNReal.inv_two_add_inv_two,one_mul]⟩
    refine ⟨d*e,mul_nonneg hd he,fun I i => ?_⟩
    refine (eLpNorm_smul_le_mul_eLpNorm (p := ((2*q:ℕ):ℝ≥0∞)) (q := ((2*q:ℕ):ℝ≥0∞))
      (hf.1 I i) (hg.1 I i)).trans ?_
    refine (mul_le_mul' (h I i) (h' I i)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hd (I.size_pos _ _ _ i).le),← I.size_mul]
    congr 1
    ring⟩

theorem smul (r : ℝ) (hf : Tame n m l f) : Tame n m l (fun I z i => r * f I z i) := by
  have := (const (c := c) (c' := c') (n := 0) (m := 0) (l := 0) (fun _ _ => r) |r| (abs_nonneg r)
    (fun I i => by simp [Input.size])).mul hf
  simpa using this

theorem sub (hf : Tame n m l f) (hg : Tame n m l g) : Tame n m l (fun I z i => f I z i - g I z i) :=
  (hf.add (hg.smul (-1))).congr fun _ _ _ => by ring

/-- Division by the localization weight. -/
theorem quot (hf : Tame n 1 l f) : Tame n 0 l (fun I z i => f I z i / I.v i) :=
  ⟨fun I i => (hf.1 I i).mul_const (I.v i)⁻¹ |>.congr (ae_of_all _ fun z => (div_eq_mul_inv _ _).symm),
  fun q => by
    obtain ⟨d,hd,h⟩ := hf.2 q
    refine ⟨d,hd,fun I i => ?_⟩
    have e : (fun z => f I z i / I.v i) = (I.v i)⁻¹ • fun z => f I z i := by
      funext z; simp [div_eq_inv_mul]
    rw [e,eLpNorm_const_smul,Real.eNorm_of_nonneg (inv_nonneg.mpr (I.v_pos i).le)]
    refine (mul_le_mul_right (h I i) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (I.v_pos i).le)]
    congr 1
    have := (I.v_pos i).ne'
    unfold Input.size
    field_simp⟩

/-- A field passes through a kernel with its weight. -/
theorem kernel {K : Kern c c'} (hK : Row n' l' K) (hf : Tame n m l f) (hm : m ≤ 1) :
    Tame (n+n') m (l+l') (fun I z i => Weighted.act I.G.w (K I) (f I z) i) := by
  obtain ⟨hK₀,D,hD,hK⟩ := hK
  have hme : ∀ I : Input c c', ∀ i j, AEStronglyMeasurable
      (fun z => I.G.w j * K I i j * f I z j) I.P := fun I i j => (hf.1 I j).const_mul _
  have hme' : ∀ I : Input c c', ∀ i, AEStronglyMeasurable
      (fun z => Weighted.act I.G.w (K I) (f I z) i) I.P := fun I i =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => hme I i j
  refine ⟨hme',fun q => ?_⟩
  rcases eq_or_ne q 0 with hq | hq
  · subst hq
    refine ⟨0,le_rfl,fun I i => ?_⟩
    rw [Nat.cast_zero,eLpNorm_exponent_zero (hme' I i)]
    exact bot_le
  obtain ⟨d,hd,h⟩ := hf.2 q
  refine ⟨d*D,mul_nonneg hd hD,fun I i => ?_⟩
  have hw : ∀ j, 0 ≤ I.G.w j * K I i j := fun j => mul_nonneg (I.G.weight j) (hK₀ I i j)
  have e : (fun z => Weighted.act I.G.w (K I) (f I z) i) =
      ∑ j, (I.G.w j * K I i j) • fun z => f I z j := by
    funext z; simp [Weighted.act,Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq)).trans ?_
  calc
    _ ≤ ∑ j, ENNReal.ofReal (I.G.w j * K I i j * (d * I.size n m l j)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [eLpNorm_const_smul,Real.eNorm_of_nonneg (hw j),ENNReal.ofReal_mul (hw j)]
      exact mul_le_mul_right (h I j) _
    _ = ENNReal.ofReal (d*(I.τ^n * ell I.t^l) * Weighted.act I.G.w (K I) (fun j => I.v j^m) i) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg (hw j) (mul_nonneg hd (I.size_pos _ _ _ j).le)]
      congr 1
      unfold Weighted.act Input.size
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ : 0 < I.τ^n := zpow_pos I.τ_pos _
      have h₂ : 0 < ell I.t^l := pow_pos (zero_lt_one.trans_le I.one_le_ell) _
      refine (mul_le_mul_of_nonneg_left (hK I i m hm) (by positivity)).trans_eq ?_
      unfold Input.size
      rw [zpow_add₀ I.τ_pos.ne',pow_add]
      ring

end Tame

end Ordered.Profile.Built.Poly
end
