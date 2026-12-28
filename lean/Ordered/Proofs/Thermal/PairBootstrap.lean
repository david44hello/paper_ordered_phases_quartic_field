-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.Foundations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section
noncomputable section
namespace Ordered.Thermal

open scoped BigOperators
open MeasureTheory Filter Topology

/-!
# Section 5: The High-Mass Pair Bootstrap (`hm:pair`, Lemma 5.1)

Proves the complete Section 5 high-mass pair bootstrap on any finite weighted graph whose
Markov heat kernel satisfies `p_s(x,y) ≤ A₀ (1 + s^{-3/2})`:
1. Free resolvent `C_v = (L + v)⁻¹` integral representation, equation of motion `(L + v) C_v = I_ω`,
   row sum `1 / v`, row $L^2$ bound `O(v^{-1/2})`, row $L^{8/3}$ bound `O(1)`.
2. Off-diagonal cube heat majorant (`hm:cube`, eq. 5.1) and $L^2$ increment estimate (`hm:jump`, eq. 5.2).
3. Skeleton pair equation system (`SkeletonPairEquation`), symmetry of `J`, potential bound `|V - v| ≤ c`,
   maximum-principle row-sum upgrade `≤ 2 / v`, $L^2$ row upgrade, Schur / generalized Young $L^2 \to L^2$
   operator bound on `F`, `‖J C_x‖₂ ≤ c v^{-1/4}`, and `|G(x,y) - C_v(x,y)| ≤ c v^{-1/2}`.
4. Full topological continuity closure on `[0, 1]` (`hm_pair_bootstrap`), discharging `(4.2 / fr:input)`.
-/

/-- Markov heat semigroup on a finite weighted graph `(Ω, ω, L)` satisfying the 3D heat bound
`p s x y ≤ A₀ * (1 + s ^ (-3/2))` for `s > 0`. -/
structure MarkovHeatSemigroup {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ω : Ω → ℝ) (L : Ω → Ω → ℝ) (p : ℝ → Ω → Ω → ℝ) (A₀ : ℝ) : Prop where
  hω : ∀ x, 0 < ω x
  hL : GraphLaplacian ω L
  hA₀ : 0 < A₀
  p_zero : ∀ x y, p 0 x y = if x = y then (ω x)⁻¹ else 0
  nonneg : ∀ s ≥ 0, ∀ x y, 0 ≤ p s x y
  symm : ∀ s ≥ 0, ∀ x y, p s x y = p s y x
  markov : ∀ s ≥ 0, ∀ x, ∑ y, ω y * p s x y = 1
  semi : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x y, ∑ u, ω u * p s x u * p t u y = p (s + t) x y
  hasDeriv : ∀ x y s, HasDerivAt (fun t => p t x y) (- matAct L (fun u => p s u y) x) s
  heat_bound : ∀ s > 0, ∀ x y, p s x y ≤ A₀ * (1 + s ^ (- (3 : ℝ) / 2))

/-! ### Elementary 1D Improper Integral Helpers -/

lemma tendsto_exp_neg_mul_atTop {v : ℝ} (hv : 0 < v) :
    Tendsto (fun t : ℝ => Real.exp (-v * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => -v * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hv) tendsto_id
  exact Real.tendsto_exp_atBot.comp h1

lemma hasDerivAt_neg_exp_div {v : ℝ} (hv : v ≠ 0) (t : ℝ) :
    HasDerivAt (fun u => - Real.exp (-v * u) / v) (Real.exp (-v * t)) t := by
  have h1 : HasDerivAt (fun u => -v * u) (-v) t := by
    simpa using (hasDerivAt_id t).const_mul (-v)
  have h2 := h1.exp.neg.div_const v
  convert h2 using 1
  field_simp [hv]

lemma integrableOn_exp_neg_mul_Ioi {v : ℝ} (hv : 0 < v) (a : ℝ) :
    IntegrableOn (fun t => Real.exp (-v * t)) (Set.Ioi a) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (g := fun u => - Real.exp (-v * u) / v) (l := 0)
    (fun t _ => hasDerivAt_neg_exp_div hv.ne' t)
    (fun t _ => (Real.exp_pos _).le) ?_
  simpa using (tendsto_exp_neg_mul_atTop hv).neg.div_const v

lemma integral_exp_neg_mul_Ioi {v : ℝ} (hv : 0 < v) (a : ℝ) :
    ∫ t in Set.Ioi a, Real.exp (-v * t) = Real.exp (-v * a) / v := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun u => - Real.exp (-v * u) / v) (l := 0)
    (fun t _ => hasDerivAt_neg_exp_div hv.ne' t)
    (fun t _ => (Real.exp_pos _).le)
    (by simpa using (tendsto_exp_neg_mul_atTop hv).neg.div_const v) (a := a)
  rw [h]; ring

lemma rpow_neg_three_halves_eq {t : ℝ} (ht : 0 < t) :
    t ^ (- (3 : ℝ) / 2) = (t * Real.sqrt t)⁻¹ := by
  have h1 : (- (3 : ℝ) / 2) = - ((3 : ℝ) / 2) := by ring
  rw [h1, Real.rpow_neg ht.le]
  congr 1
  have h2 : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
  rw [h2, Real.rpow_add ht, Real.rpow_one, Real.sqrt_eq_rpow]

lemma hasDerivAt_neg_two_inv_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => - 2 * (Real.sqrt u)⁻¹) (t ^ (- (3 : ℝ) / 2)) t := by
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hd := ((Real.hasDerivAt_sqrt ht.ne').inv hsq.ne').const_mul (-2)
  convert hd using 1
  rw [rpow_neg_three_halves_eq ht, Real.sq_sqrt ht.le]
  field_simp [ht.ne', hsq.ne']

lemma continuousOn_finset_sum_fn {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ S, ContinuousOn (f i) A) :
    ContinuousOn (fun t => ∑ i ∈ S, f i t) A := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ih =>
    have hrew : (fun t => ∑ i ∈ insert a S, f i t) =
        fun t => f a t + ∑ i ∈ S, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuousOn_finset_sup'_fn {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {f : ι → ℝ → ℝ} {A : Set ℝ} (hf : ∀ i ∈ S, ContinuousOn (f i) A) :
    ContinuousOn (fun t => S.sup' hS (fun i => f i t)) A := by
  have h := ContinuousOn.finset_sup' hS hf
  refine h.congr fun t _ => ?_
  simp only [Finset.sup'_apply]

lemma integrableOn_finset_sum_fn {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ S, IntegrableOn (f i) A) :
    IntegrableOn (fun s => ∑ i ∈ S, f i s) A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hrew : (fun s => ∑ i ∈ insert a S, f i s) =
        fun s => f a s + ∑ i ∈ S, f i s := by
      ext s; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma setIntegral_finset_sum_fn {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ S, IntegrableOn (f i) A) :
    (∫ s in A, ∑ i ∈ S, f i s) = ∑ i ∈ S, ∫ s in A, f i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hrew : (fun s => ∑ i ∈ insert a S, f i s) =
        fun s => f a s + ∑ i ∈ S, f i s := by
      ext s; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a S))
      (integrableOn_finset_sum_fn S fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨(max 0 b) ^ 2, fun x hx => ?_⟩
  rcases le_or_gt b 0 with hb0 | hb0
  · exact hb0.trans (Real.sqrt_nonneg x)
  · rw [max_eq_right hb0.le] at hx
    exact Real.le_sqrt_of_sq_le hx

lemma integrableOn_rpow_neg_three_halves_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ (- (3 : ℝ) / 2)) (Set.Ioi s) := by
  have hcont : ContinuousWithinAt (fun u => - 2 * (Real.sqrt u)⁻¹) (Set.Ici s) s :=
    (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.inv₀
      (Real.sqrt_pos.mpr hs).ne')).continuousWithinAt
  have htend : Tendsto (fun u => - 2 * (Real.sqrt u)⁻¹) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -2 * 0 by ring]
    exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop)
  exact integrableOn_Ioi_deriv_of_nonneg hcont
    (fun t ht => hasDerivAt_neg_two_inv_sqrt (hs.trans ht.out))
    (fun t ht => Real.rpow_nonneg (hs.trans ht.out).le _) htend

lemma integral_rpow_neg_three_halves_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioi s, t ^ (- (3 : ℝ) / 2) = 2 * (Real.sqrt s)⁻¹ := by
  have hcont : ContinuousWithinAt (fun u => - 2 * (Real.sqrt u)⁻¹) (Set.Ici s) s :=
    (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.inv₀
      (Real.sqrt_pos.mpr hs).ne')).continuousWithinAt
  have htend : Tendsto (fun u => - 2 * (Real.sqrt u)⁻¹) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -2 * 0 by ring]
    exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop)
  have h := integral_Ioi_of_hasDerivAt_of_nonneg hcont
    (fun t ht => hasDerivAt_neg_two_inv_sqrt (hs.trans ht.out))
    (fun t ht => Real.rpow_nonneg (hs.trans ht.out).le _) htend
  rw [h]; ring

/-- Elementary bound `∫_{(0, ∞)} e^{-v t} / √t dt ≤ 3 / √v` for `v > 0`, splitting at `1 / v`. -/
lemma integral_exp_div_sqrt_Ioi_le {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => Real.exp (-v * t) * (Real.sqrt t)⁻¹) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-v * t) * (Real.sqrt t)⁻¹) ≤ 3 * (Real.sqrt v)⁻¹ := by
  have hinv_pos : 0 < v⁻¹ := inv_pos.mpr hv
  have hderiv1 : ∀ t ∈ Set.Ioo (0 : ℝ) v⁻¹,
      HasDerivAt (fun u => 2 * Real.sqrt u) ((Real.sqrt t)⁻¹) t := by
    intro t ht
    have hd := (Real.hasDerivAt_sqrt ht.1.ne').const_mul 2
    convert hd using 1
    field_simp [(Real.sqrt_pos.mpr ht.1).ne']
  have hcont1 : ContinuousOn (fun u => 2 * Real.sqrt u) (Set.Icc 0 v⁻¹) :=
    (continuous_const.mul Real.continuous_sqrt).continuousOn
  have hint_maj1 : IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹) (Set.Ioc 0 v⁻¹) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont1 hderiv1
      (fun t _ => inv_nonneg.mpr (Real.sqrt_nonneg t))
  have hint1_val : ∫ t in Set.Ioc (0 : ℝ) v⁻¹, (Real.sqrt t)⁻¹ = 2 * (Real.sqrt v)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hinv_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hinv_pos.le hcont1 hderiv1
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hinv_pos.le).mpr hint_maj1)]
    simp [Real.sqrt_inv]
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-v * t) * (Real.sqrt t)⁻¹) (Set.Ioc 0 v⁻¹) := by
    refine Integrable.mono' hint_maj1
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        Real.continuous_sqrt.measurable.inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (inv_nonneg.mpr (Real.sqrt_nonneg t)))]
    have hexp1 : Real.exp (-v * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg t)) hexp1
  have hval1 : ∫ t in Set.Ioc (0 : ℝ) v⁻¹, Real.exp (-v * t) * (Real.sqrt t)⁻¹ ≤
      2 * (Real.sqrt v)⁻¹ := by
    rw [← hint1_val]
    refine setIntegral_mono_on hint1 hint_maj1 measurableSet_Ioc fun t ht => ?_
    have hexp1 : Real.exp (-v * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg t)) hexp1
  have hint_maj2 : IntegrableOn (fun t : ℝ => Real.exp (-v * t) * Real.sqrt v) (Set.Ioi v⁻¹) :=
    (integrableOn_exp_neg_mul_Ioi hv v⁻¹).mul_const (Real.sqrt v)
  have hint2 : IntegrableOn (fun t : ℝ => Real.exp (-v * t) * (Real.sqrt t)⁻¹) (Set.Ioi v⁻¹) := by
    refine Integrable.mono' hint_maj2
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        Real.continuous_sqrt.measurable.inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (inv_nonneg.mpr (Real.sqrt_nonneg t)))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hsq : (Real.sqrt v)⁻¹ ≤ Real.sqrt t := by
      rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt ht.out.le
    exact inv_le_of_inv_le₀ (Real.sqrt_pos.mpr hv) (by simpa using hsq)
  have hval2 : ∫ t in Set.Ioi v⁻¹, Real.exp (-v * t) * (Real.sqrt t)⁻¹ ≤ (Real.sqrt v)⁻¹ := by
    have hle : ∫ t in Set.Ioi v⁻¹, Real.exp (-v * t) * (Real.sqrt t)⁻¹ ≤
        ∫ t in Set.Ioi v⁻¹, Real.exp (-v * t) * Real.sqrt v := by
      refine setIntegral_mono_on hint2 hint_maj2 measurableSet_Ioi fun t ht => ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hsq : (Real.sqrt v)⁻¹ ≤ Real.sqrt t := by
        rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt ht.out.le
      exact inv_le_of_inv_le₀ (Real.sqrt_pos.mpr hv) (by simpa using hsq)
    refine hle.trans ?_
    rw [MeasureTheory.integral_mul_const, integral_exp_neg_mul_Ioi hv v⁻¹]
    have hexp1 : Real.exp (-v * v⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul, mul_inv_cancel₀ hv.ne']; norm_num)
    have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    calc Real.exp (-v * v⁻¹) / v * Real.sqrt v
        ≤ 1 / v * Real.sqrt v := by
          refine mul_le_mul_of_nonneg_right ?_ hsqv.le
          exact div_le_div_of_nonneg_right hexp1 hv.le
      _ = (Real.sqrt v)⁻¹ := by
          have hv_eq : v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv.le).symm
          nth_rw 1 [hv_eq]
          field_simp [hsqv.ne']
  have hunion : Set.Ioc (0 : ℝ) v⁻¹ ∪ Set.Ioi v⁻¹ = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi hinv_pos.le
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) v⁻¹) (Set.Ioi v⁻¹) :=
    Set.Ioc_disjoint_Ioi_same
  have hint_all : IntegrableOn (fun t : ℝ => Real.exp (-v * t) * (Real.sqrt t)⁻¹) (Set.Ioi 0) := by
    rw [← hunion]; exact hint1.union hint2
  refine ⟨hint_all, ?_⟩
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  linarith

section FreeResolvent

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {ω : Ω → ℝ} {L : Ω → Ω → ℝ} {p : ℝ → Ω → Ω → ℝ} {A₀ : ℝ}

/-- Free resolvent kernel `C_v = (L + v)⁻¹` defined via the heat integral. -/
def freeResolvent (p : ℝ → Ω → Ω → ℝ) (v : ℝ) (x y : Ω) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * p s x y

/-- Tail resolvent integral `∫_{(s, ∞)} e^{-v t} p_t(x,y) dt`. -/
def tailResolvent (p : ℝ → Ω → Ω → ℝ) (v s : ℝ) (x y : Ω) : ℝ :=
  ∫ t in Set.Ioi s, Real.exp (-v * t) * p t x y

/-- Reference bare mass prescription on a general finite weighted graph (Section 5). -/
def refBareMass (ω : Ω → ℝ) (C : Ω → Ω → ℝ) (v : ℝ) (lam d : Ω → ℝ) (x : Ω) : ℝ :=
  v - 12 * lam x * C x x + 96 * lam x * (∑ z, ω z * lam z * (C x z) ^ 3) + d x

lemma MarkovHeatSemigroup.continuous_p (hp : MarkovHeatSemigroup ω L p A₀) (x y : Ω) :
    Continuous (fun s => p s x y) :=
  Differentiable.continuous fun s => (hp.hasDeriv x y s).differentiableAt

lemma MarkovHeatSemigroup.le_inv_weight (hp : MarkovHeatSemigroup ω L p A₀)
    {s : ℝ} (hs : 0 ≤ s) (x y : Ω) :
    p s x y ≤ (ω y)⁻¹ := by
  have h1 : ω y * p s x y ≤ ∑ z, ω z * p s x z :=
    Finset.single_le_sum (fun z _ => mul_nonneg (hp.hω z).le (hp.nonneg s hs x z))
      (Finset.mem_univ y)
  rw [hp.markov s hs x] at h1
  have h2 : p s x y ≤ 1 / ω y := (le_div_iff₀' (hp.hω y)).mpr h1
  simpa [one_div] using h2

lemma MarkovHeatSemigroup.integrableOn_exp_p (hp : MarkovHeatSemigroup ω L p A₀)
    {v : ℝ} (hv : 0 < v) (x y : Ω) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t => Real.exp (-v * t) * p t x y) (Set.Ioi a) := by
  refine Integrable.mono' ((integrableOn_exp_neg_mul_Ioi hv a).const_mul (ω y)⁻¹)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hp.continuous_p x y)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := ha.trans ht.out.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hp.nonneg t ht0 x y)),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (hp.le_inv_weight ht0 x y) (Real.exp_pos _).le

theorem freeResolvent_nonneg (hp : MarkovHeatSemigroup ω L p A₀) {v : ℝ} (x y : Ω) :
    0 ≤ freeResolvent p v x y := by
  unfold freeResolvent
  exact setIntegral_nonneg measurableSet_Ioi fun s hs =>
    mul_nonneg (Real.exp_pos _).le (hp.nonneg s hs.out.le x y)

theorem freeResolvent_symm (hp : MarkovHeatSemigroup ω L p A₀) (v : ℝ) (x y : Ω) :
    freeResolvent p v x y = freeResolvent p v y x := by
  unfold freeResolvent
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [hp.symm s hs.out.le x y]

theorem freeResolvent_row_sum (hp : MarkovHeatSemigroup ω L p A₀) {v : ℝ} (hv : 0 < v) (x : Ω) :
    ∑ y, ω y * freeResolvent p v x y = 1 / v := by
  unfold freeResolvent
  have hpull : (∑ y, ω y * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * p s x y) =
      ∫ s in Set.Ioi (0 : ℝ), ∑ y, ω y * (Real.exp (-v * s) * p s x y) := by
    simp_rw [← integral_const_mul]
    rw [← setIntegral_finset_sum_fn]
    intro y _
    exact (hp.integrableOn_exp_p hv x y le_rfl).const_mul (ω y)
  rw [hpull]
  have hcongr : (∫ s in Set.Ioi (0 : ℝ), ∑ y, ω y * (Real.exp (-v * s) * p s x y)) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have : (∑ y, ω y * (Real.exp (-v * s) * p s x y)) =
        Real.exp (-v * s) * (∑ y, ω y * p s x y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [this, hp.markov s hs.out.le x, mul_one]
  rw [hcongr, integral_exp_neg_mul_Ioi hv 0]
  simp

/-- Fundamental resolvent equation `((L + v) C_v)(x, y) = δ_ω(x, y)`. -/
theorem freeResolvent_eq (hp : MarkovHeatSemigroup ω L p A₀) {v : ℝ} (hv : 0 < v) (x y : Ω) :
    matAct L (fun u => freeResolvent p v u y) x + v * freeResolvent p v x y =
      if x = y then (ω x)⁻¹ else 0 := by
  let g : ℝ → ℝ := fun t => - Real.exp (-v * t) * p t x y
  let g' : ℝ → ℝ := fun t =>
    Real.exp (-v * t) * matAct L (fun u => p t u y) x + v * (Real.exp (-v * t) * p t x y)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u => - Real.exp (-v * u)) (v * Real.exp (-v * t)) t := by
      have hd : HasDerivAt (fun u => -v * u) (-v) t := by
        simpa using (hasDerivAt_id t).const_mul (-v)
      convert hd.exp.neg using 1; ring
    have h2 := h1.mul (hp.hasDeriv x y t)
    convert h2 using 1
    dsimp [g']; ring
  have hint_g' : IntegrableOn g' (Set.Ioi 0) := by
    dsimp [g', matAct]
    refine Integrable.add ?_ ((hp.integrableOn_exp_p hv x y le_rfl).const_mul v)
    have hrew : (fun t => Real.exp (-v * t) * ∑ u, L x u * p t u y) =
        fun t => ∑ u, L x u * (Real.exp (-v * t) * p t u y) := by
      ext t; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [hrew]
    exact integrableOn_finset_sum_fn _ fun u _ =>
      (hp.integrableOn_exp_p hv u y le_rfl).const_mul (L x u)
  have htend : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by rw [show (0 : ℝ) = (ω y)⁻¹ * 0 by ring]; exact tendsto_const_nhds.mul (tendsto_exp_neg_mul_atTop hv))
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    dsimp [g]
    rw [neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hp.nonneg t ht x y)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hp.le_inv_weight ht x y) (Real.exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_g' htend
  have hg0 : 0 - g 0 = if x = y then (ω x)⁻¹ else 0 := by
    dsimp [g]; rw [← hp.p_zero x y]; simp
  rw [hg0] at hftc
  rw [← hftc]
  dsimp [g']
  have hint1 : IntegrableOn (fun t => Real.exp (-v * t) * matAct L (fun u => p t u y) x)
      (Set.Ioi 0) := by
    have hrew : (fun t => Real.exp (-v * t) * matAct L (fun u => p t u y) x) =
        fun t => ∑ u, L x u * (Real.exp (-v * t) * p t u y) := by
      ext t; unfold matAct; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [hrew]
    exact integrableOn_finset_sum_fn _ fun u _ =>
      (hp.integrableOn_exp_p hv u y le_rfl).const_mul (L x u)
  have hint2 : IntegrableOn (fun t => v * (Real.exp (-v * t) * p t x y)) (Set.Ioi 0) :=
    (hp.integrableOn_exp_p hv x y le_rfl).const_mul v
  rw [integral_add hint1 hint2, integral_const_mul]
  congr 1
  unfold matAct freeResolvent
  dsimp only
  have hrew : (fun t => Real.exp (-v * t) * ∑ u, L x u * p t u y) =
      fun t => ∑ u, L x u * (Real.exp (-v * t) * p t u y) := by
    ext t; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  rw [hrew, setIntegral_finset_sum_fn _ fun u _ =>
    (hp.integrableOn_exp_p hv u y le_rfl).const_mul (L x u)]
  refine Finset.sum_congr rfl fun u _ => (integral_const_mul _ _).symm

/-! ### Tail Resolvent Properties, Row $L^2$ and $L^{8/3}$ Bounds, Cube & Jump Bounds -/

lemma tailResolvent_nonneg (hp : MarkovHeatSemigroup ω L p A₀)
    {v s : ℝ} (hs : 0 ≤ s) (x y : Ω) :
    0 ≤ tailResolvent p v s x y :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.exp_pos _).le (hp.nonneg t (hs.trans ht.out.le) x y)

lemma tailResolvent_eq_sub (hp : MarkovHeatSemigroup ω L p A₀)
    {v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) (x y : Ω) :
    tailResolvent p v s x y =
      freeResolvent p v x y - ∫ t in (0 : ℝ)..s, Real.exp (-v * t) * p t x y := by
  unfold tailResolvent freeResolvent
  rw [intervalIntegral.integral_of_le hs]
  have hunion : Set.Ioc (0 : ℝ) s ∪ Set.Ioi s = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hs
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) s) (Set.Ioi s) := Set.Ioc_disjoint_Ioi_same
  have hint_all := hp.integrableOn_exp_p hv x y le_rfl
  have hint1 : IntegrableOn (fun t => Real.exp (-v * t) * p t x y) (Set.Ioc 0 s) :=
    hint_all.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun t => Real.exp (-v * t) * p t x y) (Set.Ioi s) :=
    hp.integrableOn_exp_p hv x y hs
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  ring

lemma tailResolvent_le_weight (hp : MarkovHeatSemigroup ω L p A₀)
    {v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) (x y : Ω) :
    tailResolvent p v s x y ≤ (ω y)⁻¹ * (Real.exp (-v * s) / v) := by
  unfold tailResolvent
  calc ∫ t in Set.Ioi s, Real.exp (-v * t) * p t x y
      ≤ ∫ t in Set.Ioi s, (ω y)⁻¹ * Real.exp (-v * t) := by
        refine setIntegral_mono_on (hp.integrableOn_exp_p hv x y hs)
          ((integrableOn_exp_neg_mul_Ioi hv s).const_mul (ω y)⁻¹) measurableSet_Ioi fun t ht => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hp.le_inv_weight (hs.trans ht.out.le) x y)
          (Real.exp_pos _).le
    _ = (ω y)⁻¹ * (Real.exp (-v * s) / v) := by
        rw [integral_const_mul, integral_exp_neg_mul_Ioi hv s]

lemma tailResolvent_le_heat (hp : MarkovHeatSemigroup ω L p A₀)
    {v s : ℝ} (hv : 1 ≤ v) (hs : 0 < s) (x y : Ω) :
    tailResolvent p v s x y ≤ A₀ * (1 / v + 2 * (Real.sqrt s)⁻¹) := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  unfold tailResolvent
  have hmaj : IntegrableOn (fun t => A₀ * (Real.exp (-v * t) + t ^ (- (3 : ℝ) / 2)))
      (Set.Ioi s) :=
    ((integrableOn_exp_neg_mul_Ioi hv0 s).add (integrableOn_rpow_neg_three_halves_Ioi hs)).const_mul A₀
  calc ∫ t in Set.Ioi s, Real.exp (-v * t) * p t x y
      ≤ ∫ t in Set.Ioi s, A₀ * (Real.exp (-v * t) + t ^ (- (3 : ℝ) / 2)) := by
        refine setIntegral_mono_on (hp.integrableOn_exp_p hv0 x y hs.le) hmaj
          measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := hs.trans ht.out
        have hb := hp.heat_bound t ht0 x y
        have hexp1 : Real.exp (-v * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hrpow0 : 0 ≤ t ^ (- (3 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
        calc Real.exp (-v * t) * p t x y
            ≤ Real.exp (-v * t) * (A₀ * (1 + t ^ (- (3 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
          _ = A₀ * (Real.exp (-v * t) + Real.exp (-v * t) * t ^ (- (3 : ℝ) / 2)) := by ring
          _ ≤ A₀ * (Real.exp (-v * t) + 1 * t ^ (- (3 : ℝ) / 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ hp.hA₀.le
              linarith [mul_le_mul_of_nonneg_right hexp1 hrpow0]
          _ = A₀ * (Real.exp (-v * t) + t ^ (- (3 : ℝ) / 2)) := by ring
    _ = A₀ * ((∫ t in Set.Ioi s, Real.exp (-v * t)) +
              (∫ t in Set.Ioi s, t ^ (- (3 : ℝ) / 2))) := by
        rw [integral_const_mul, integral_add (integrableOn_exp_neg_mul_Ioi hv0 s)
          (integrableOn_rpow_neg_three_halves_Ioi hs)]
    _ ≤ A₀ * (1 / v + 2 * (Real.sqrt s)⁻¹) := by
        rw [integral_exp_neg_mul_Ioi hv0 s, integral_rpow_neg_three_halves_Ioi hs]
        refine mul_le_mul_of_nonneg_left ?_ hp.hA₀.le
        have hexp1 : Real.exp (-v * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have : Real.exp (-v * s) / v ≤ 1 / v := div_le_div_of_nonneg_right hexp1 hv0.le
        linarith

lemma hasDerivAt_tailResolvent (hp : MarkovHeatSemigroup ω L p A₀)
    {v s : ℝ} (hv : 0 < v) (hs : 0 < s) (x y : Ω) :
    HasDerivAt (fun u => tailResolvent p v u x y) (- (Real.exp (-v * s) * p s x y)) s := by
  let f : ℝ → ℝ := fun t => Real.exp (-v * t) * p t x y
  have hfcont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hp.continuous_p x y)
  have hd : HasDerivAt (fun u => freeResolvent p v x y - ∫ t in (0 : ℝ)..u, f t) (- f s) s := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hfcont.intervalIntegrable 0 s)
      (hfcont.stronglyMeasurableAtFilter volume (𝓝 s)) hfcont.continuousAt
    exact hi.const_sub (freeResolvent p v x y)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with u hu
  exact tailResolvent_eq_sub hp hv hu.out.le x y

lemma continuousWithinAt_tailResolvent_zero (hp : MarkovHeatSemigroup ω L p A₀)
    {v : ℝ} (hv : 0 < v) (x y : Ω) :
    ContinuousWithinAt (fun u => tailResolvent p v u x y) (Set.Ici 0) 0 := by
  let f : ℝ → ℝ := fun t => Real.exp (-v * t) * p t x y
  have hfcont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hp.continuous_p x y)
  have hc : Continuous (fun u => freeResolvent p v x y - ∫ t in (0 : ℝ)..u, f t) :=
    continuous_const.sub (intervalIntegral.continuous_primitive
      (fun a b => hfcont.intervalIntegrable a b) 0)
  refine hc.continuousAt.continuousWithinAt.congr ?_ ?_
  · intro u hu; exact tailResolvent_eq_sub hp hv hu x y
  · exact tailResolvent_eq_sub hp hv le_rfl x y

/-- Row $L^2$ bound AND Dirichlet increment bound via 1D ODE on `Φ(t) = ⟨C_x, e^{-t L} C_x⟩_ω`. -/
theorem freeResolvent_row_L2_and_increment (hp : MarkovHeatSemigroup ω L p A₀)
    {v : ℝ} (hv : 1 ≤ v) (x : Ω) :
    wL2Sq ω (freeResolvent p v x) ≤ 7 * A₀ * (Real.sqrt v)⁻¹ ∧
    ∀ s > 0, wInner ω (freeResolvent p v x)
        (fun y => freeResolvent p v x y - kAct ω (p s) (freeResolvent p v x) y) ≤
      A₀ * (s / v + 4 * Real.sqrt s) := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hω0 : ∀ z, 0 ≤ ω z := fun z => (hp.hω z).le
  let f : Ω → ℝ := freeResolvent p v x
  let h : ℝ → Ω → ℝ := fun t y => kAct ω (p t) f y
  let Φ : ℝ → ℝ := fun t => wInner ω f (h t)
  have hΦ_nonneg : ∀ t ≥ 0, 0 ≤ Φ t := by
    intro t ht
    have ht2 : 0 ≤ t / 2 := div_nonneg ht zero_le_two
    have heq : Φ t = wL2Sq ω (h (t / 2)) := by
      dsimp [Φ, h, wInner, wL2Sq, kAct]
      have h1 : (∑ y, ω y * f y * ∑ z, ω z * p t y z * f z) =
          ∑ y, ∑ z, ω y * ω z * f y * f z * p t y z := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      have h2 : (∑ u, ω u * (∑ y, ω y * p (t / 2) u y * f y) ^ 2) =
          ∑ y, ∑ z, ω y * ω z * f y * f z * (∑ u, ω u * p (t / 2) y u * p (t / 2) u z) := by
        have ha : (∑ u, ω u * (∑ y, ω y * p (t / 2) u y * f y) ^ 2) =
            ∑ u, ∑ y, ∑ z, ω u * (ω y * p (t / 2) u y * f y) * (ω z * p (t / 2) u z * f z) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
        rw [ha, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hp.symm (t / 2) ht2 u y]
        ring
      rw [h1, h2]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hp.semi (t / 2) ht2 (t / 2) ht2 y z]
      have hsum : t / 2 + t / 2 = t := by ring
      rw [hsum]
    rw [heq]; exact wL2Sq_nonneg hω0 _
  have hΦ_deriv : ∀ t, HasDerivAt Φ (- h t x + v * Φ t) t := by
    intro t
    have hd_h : ∀ y, HasDerivAt (fun r => h r y) (- matAct L (h t) y) t := by
      intro y
      dsimp [h, kAct]
      have hd1 := HasDerivAt.sum fun z (_ : z ∈ (Finset.univ : Finset Ω)) =>
        (hp.hasDeriv y z t).const_mul (ω z * f z)
      convert hd1 using 1
      · ext r; simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun z _ => by ring
      · unfold matAct
        simp only [mul_neg, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => by ring
    have hdΦ : HasDerivAt Φ (∑ y, (ω y * f y) * (- matAct L (h t) y)) t := by
      have hd2 := HasDerivAt.sum fun y (_ : y ∈ (Finset.univ : Finset Ω)) =>
        (hd_h y).const_mul (ω y * f y)
      convert hd2 using 1
      ext r; dsimp [Φ, wInner]; simp only [Finset.sum_apply]
    refine hdΦ.congr_deriv ?_
    have hsa : (∑ y, (ω y * f y) * (- matAct L (h t) y)) = - wInner ω (matAct L f) (h t) := by
      have : (∑ y, (ω y * f y) * (- matAct L (h t) y)) = - wInner ω f (matAct L (h t)) := by
        unfold wInner; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [this, hp.hL.self_adjoint f (h t)]
    rw [hsa]
    have hLf : ∀ y, matAct L f y = (if y = x then (ω y)⁻¹ else 0) - v * f y := by
      intro y
      have heq := freeResolvent_eq hp hv0 y x
      have hfsym : ∀ u, freeResolvent p v u x = f u := fun u => freeResolvent_symm hp v u x
      simp_rw [hfsym] at heq
      linarith
    unfold wInner
    calc - ∑ y, ω y * matAct L f y * h t y
        = - ∑ y, ω y * ((if y = x then (ω y)⁻¹ else 0) - v * f y) * h t y := by
          congr 1; refine Finset.sum_congr rfl fun y _ => by rw [hLf y]
      _ = - (∑ y, ω y * (if y = x then (ω y)⁻¹ else 0) * h t y) +
            v * (∑ y, ω y * f y * h t y) := by
          have : (∑ y, ω y * ((if y = x then (ω y)⁻¹ else 0) - v * f y) * h t y) =
              (∑ y, ω y * (if y = x then (ω y)⁻¹ else 0) * h t y) -
              v * (∑ y, ω y * f y * h t y) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [this]; ring
      _ = - h t x + v * Φ t := by
          congr 2
          rw [Finset.sum_eq_single x]
          · simp [mul_inv_cancel₀ (hp.hω x).ne']
          · intro y _ hyx; simp [hyx]
          · intro hx; exact False.elim (hx (Finset.mem_univ x))
  have hh_bound : ∀ t > 0, 0 ≤ h t x ∧ h t x ≤ A₀ * (1 / v + 2 * (Real.sqrt t)⁻¹) := by
    intro t ht
    have hpull : h t x = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-v * u) * p (t + u) x x := by
      dsimp [h, kAct, f, freeResolvent]
      have h1 : (∑ z, ω z * p t x z * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-v * u) * p u x z) =
          ∫ u in Set.Ioi (0 : ℝ), ∑ z, (ω z * p t x z) * (Real.exp (-v * u) * p u x z) := by
        simp_rw [← integral_const_mul]
        rw [← setIntegral_finset_sum_fn]
        intro z _; exact (hp.integrableOn_exp_p hv0 x z le_rfl).const_mul _
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have : (∑ z, (ω z * p t x z) * (Real.exp (-v * u) * p u x z)) =
          Real.exp (-v * u) * (∑ z, ω z * p t x z * p u z x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        rw [hp.symm u hu.out.le x z]; ring
      rw [this, hp.semi t ht.le u hu.out.le x x]
    rw [hpull]
    refine ⟨setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (Real.exp_pos _).le (hp.nonneg _ (add_pos ht hu.out).le x x), ?_⟩
    have hint_tu : IntegrableOn (fun u => (t + u) ^ (- (3 : ℝ) / 2)) (Set.Ioi 0) ∧
        (∫ u in Set.Ioi (0 : ℝ), (t + u) ^ (- (3 : ℝ) / 2)) = 2 * (Real.sqrt t)⁻¹ := by
      let Q : ℝ → ℝ := fun u => - 2 * (Real.sqrt (t + u))⁻¹
      have hQd : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Q ((t + u) ^ (- (3 : ℝ) / 2)) u := by
        intro u hu
        have htu : 0 < t + u := add_pos ht hu
        have hd1 : HasDerivAt (fun r => t + r) 1 u := by
          simpa using (hasDerivAt_id u).const_add t
        have hd2 := (hasDerivAt_neg_two_inv_sqrt htu).comp u hd1
        simpa only [Q, Function.comp_def, mul_one] using hd2
      have hQc : ContinuousWithinAt Q (Set.Ici 0) 0 :=
        (continuousAt_const.mul ((Real.continuous_sqrt.comp
          (continuous_const.add continuous_id)).continuousAt.inv₀
          (by simp [(Real.sqrt_pos.mpr ht).ne']))).continuousWithinAt
      have hQt : Tendsto Q atTop (𝓝 0) := by
        have h1 : Tendsto (fun u => Real.sqrt (t + u)) atTop atTop := by
          refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨(max 0 b) ^ 2 - t, fun u hu => ?_⟩
          rcases le_or_gt b 0 with hb0 | hb0
          · exact hb0.trans (Real.sqrt_nonneg _)
          · rw [max_eq_right hb0.le] at hu
            exact Real.le_sqrt_of_sq_le (by linarith)
        dsimp [Q]
        rw [show (0 : ℝ) = -2 * 0 by ring]
        exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
      refine ⟨integrableOn_Ioi_deriv_of_nonneg hQc hQd
        (fun u hu => Real.rpow_nonneg (add_pos ht hu.out).le _) hQt, ?_⟩
      have hftc := integral_Ioi_of_hasDerivAt_of_nonneg hQc hQd
        (fun u hu => Real.rpow_nonneg (add_pos ht hu.out).le _) hQt
      rw [hftc]; dsimp [Q]; rw [add_zero]; ring
    have hint_lhs : IntegrableOn (fun u => Real.exp (-v * u) * p (t + u) x x) (Set.Ioi 0) := by
      refine Integrable.mono' ((integrableOn_exp_neg_mul_Ioi hv0 0).const_mul (ω x)⁻¹)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((hp.continuous_p x x).comp (continuous_const.add continuous_id))).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have htu : 0 ≤ t + u := add_nonneg ht.le hu.out.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hp.nonneg _ htu x x)),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hp.le_inv_weight htu x x) (Real.exp_pos _).le
    have hmaj : IntegrableOn (fun u => A₀ * (Real.exp (-v * u) + (t + u) ^ (- (3 : ℝ) / 2)))
        (Set.Ioi 0) :=
      ((integrableOn_exp_neg_mul_Ioi hv0 0).add hint_tu.1).const_mul A₀
    calc ∫ u in Set.Ioi (0 : ℝ), Real.exp (-v * u) * p (t + u) x x
        ≤ ∫ u in Set.Ioi (0 : ℝ), A₀ * (Real.exp (-v * u) + (t + u) ^ (- (3 : ℝ) / 2)) := by
          refine setIntegral_mono_on hint_lhs hmaj measurableSet_Ioi fun u hu => ?_
          have htu : 0 < t + u := add_pos ht hu.out
          have hb := hp.heat_bound (t + u) htu x x
          have hexp1 : Real.exp (-v * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.out])
          have hrpow0 : 0 ≤ (t + u) ^ (- (3 : ℝ) / 2) := Real.rpow_nonneg htu.le _
          calc Real.exp (-v * u) * p (t + u) x x
              ≤ Real.exp (-v * u) * (A₀ * (1 + (t + u) ^ (- (3 : ℝ) / 2))) :=
                mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
            _ ≤ A₀ * (Real.exp (-v * u) + (t + u) ^ (- (3 : ℝ) / 2)) := by
                have : Real.exp (-v * u) * (t + u) ^ (- (3 : ℝ) / 2) ≤ (t + u) ^ (- (3 : ℝ) / 2) :=
                  mul_le_of_le_one_left hrpow0 hexp1
                nlinarith [hp.hA₀]
      _ = A₀ * (1 / v + 2 * (Real.sqrt t)⁻¹) := by
          rw [integral_const_mul, integral_add (integrableOn_exp_neg_mul_Ioi hv0 0) hint_tu.1,
            integral_exp_neg_mul_Ioi hv0 0, hint_tu.2]
          simp
  have hΦ0 : Φ 0 = wL2Sq ω f := by
    dsimp [Φ, h, kAct]
    have h0 : ∀ y, (∑ z, ω z * p 0 y z * f z) = f y := by
      intro y
      rw [Finset.sum_eq_single y]
      · rw [hp.p_zero y y]; simp [mul_inv_cancel₀ (hp.hω y).ne']
      · intro z _ hzy; rw [hp.p_zero y z]; simp [Ne.symm hzy]
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    simp_rw [h0]
    exact wInner_self_eq_wL2Sq ω f
  refine ⟨?_, ?_⟩
  · let Ψ : ℝ → ℝ := fun t => - Real.exp (-v * t) * Φ t
    have hΨderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt Ψ (Real.exp (-v * t) * h t x) t := by
      intro t _
      have h1 : HasDerivAt (fun u => - Real.exp (-v * u)) (v * Real.exp (-v * t)) t := by
        have hd : HasDerivAt (fun u => -v * u) (-v) t := by
          simpa using (hasDerivAt_id t).const_mul (-v)
        convert hd.exp.neg using 1; ring
      convert h1.mul (hΦ_deriv t) using 1
      ring
    have hΦ_bdd : ∀ t ≥ 0, |Φ t| ≤ wL2Sq ω f := by
      intro t ht
      rw [abs_of_nonneg (hΦ_nonneg t ht)]
      have hcol_pt : ∀ z, ∑ y, ω y * p t y z ≤ 1 := by
        intro z
        have heq : (∑ y, ω y * p t y z) = ∑ y, ω y * p t z y :=
          Finset.sum_congr rfl fun y _ => by rw [hp.symm t ht y z]
        rw [heq, hp.markov t ht z]
      have hschur := schur_bilinear_le hω0 (hp.nonneg t ht) zero_le_one zero_le_one
        (fun y => (hp.markov t ht y).le) hcol_pt f f
      have h1 : Φ t ≤ |Φ t| := le_abs_self _
      have h2 : Real.sqrt (1 * 1) * wL2 ω f * wL2 ω f = wL2Sq ω f := by
        rw [mul_one, Real.sqrt_one, one_mul, ← sq, sq_wL2 hω0 f]
      rw [h2] at hschur
      exact h1.trans hschur
    have hΨtend : Tendsto Ψ atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by rw [show (0 : ℝ) = wL2Sq ω f * 0 by ring]; exact tendsto_const_nhds.mul (tendsto_exp_neg_mul_atTop hv0))
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      dsimp [Ψ]
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hΦ_bdd t ht) (Real.exp_pos _).le
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hΨderiv
      (fun t ht => mul_nonneg (Real.exp_pos _).le (hh_bound t ht).1) hΨtend
    have hint_Ψ := integrableOn_Ioi_deriv_of_nonneg' hΨderiv
      (fun t ht => mul_nonneg (Real.exp_pos _).le (hh_bound t ht).1) hΨtend
    have hΨ0 : 0 - Ψ 0 = wL2Sq ω f := by
      dsimp [Ψ]; rw [hΦ0]; simp
    rw [hΨ0] at hftc
    rw [← hftc]
    have hexp_sqrt := integral_exp_div_sqrt_Ioi_le hv0
    have hmaj : IntegrableOn
        (fun t => A₀ * ((1 / v) * Real.exp (-v * t) + 2 * (Real.exp (-v * t) * (Real.sqrt t)⁻¹)))
        (Set.Ioi 0) :=
      (((integrableOn_exp_neg_mul_Ioi hv0 0).const_mul (1 / v)).add
        (hexp_sqrt.1.const_mul 2)).const_mul A₀
    calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-v * t) * h t x
        ≤ ∫ t in Set.Ioi (0 : ℝ),
            A₀ * ((1 / v) * Real.exp (-v * t) + 2 * (Real.exp (-v * t) * (Real.sqrt t)⁻¹)) := by
          refine setIntegral_mono_on hint_Ψ hmaj measurableSet_Ioi fun t ht => ?_
          have hb := (hh_bound t ht).2
          calc Real.exp (-v * t) * h t x
              ≤ Real.exp (-v * t) * (A₀ * (1 / v + 2 * (Real.sqrt t)⁻¹)) :=
                mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
            _ = A₀ * ((1 / v) * Real.exp (-v * t) + 2 * (Real.exp (-v * t) * (Real.sqrt t)⁻¹)) := by
                ring
      _ = A₀ * ((1 / v) * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-v * t)) +
                2 * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-v * t) * (Real.sqrt t)⁻¹)) := by
          rw [integral_const_mul,
            integral_add ((integrableOn_exp_neg_mul_Ioi hv0 0).const_mul _)
              (hexp_sqrt.1.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 7 * A₀ * (Real.sqrt v)⁻¹ := by
          rw [integral_exp_neg_mul_Ioi hv0 0]
          simp only [mul_zero, Real.exp_zero]
          have h1v2 : (1 / v) * (1 / v) ≤ (Real.sqrt v)⁻¹ := by
            have hsqv : 1 ≤ Real.sqrt v := Real.one_le_sqrt.mpr hv
            have hinv1 : (Real.sqrt v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqv
            have hv_eq : (1 / v) * (1 / v) = ((Real.sqrt v)⁻¹) ^ 4 := by
              have : (1 / v) = ((Real.sqrt v)⁻¹) ^ 2 := by
                rw [inv_pow, Real.sq_sqrt hv0.le, one_div]
              rw [this]; ring
            rw [hv_eq]
            have h0i : 0 ≤ (Real.sqrt v)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg v)
            have hu3 : ((Real.sqrt v)⁻¹) ^ 3 ≤ 1 := pow_le_one₀ h0i hinv1
            calc ((Real.sqrt v)⁻¹) ^ 4 = (Real.sqrt v)⁻¹ * ((Real.sqrt v)⁻¹) ^ 3 := by ring
              _ ≤ (Real.sqrt v)⁻¹ * 1 := mul_le_mul_of_nonneg_left hu3 h0i
              _ = (Real.sqrt v)⁻¹ := mul_one _
          nlinarith [hp.hA₀, hexp_sqrt.2]
  · intro s hs
    have hlhs : wInner ω f (fun y => f y - kAct ω (p s) f y) = Φ 0 - Φ s := by
      have hΦ0' : Φ 0 = ∑ y, ω y * f y * f y := by
        rw [hΦ0, ← wInner_self_eq_wL2Sq]; rfl
      rw [hΦ0']
      dsimp [Φ, h, wInner]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hlhs]
    let ψ : ℝ → ℝ := fun u => A₀ * ((1 / v) * u + 4 * Real.sqrt u) + (Φ u - Φ 0)
    have hΦcont : Continuous Φ :=
      Differentiable.continuous fun t => (hΦ_deriv t).differentiableAt
    have hψcont : ContinuousOn ψ (Set.Icc 0 s) :=
      ((continuous_const.mul ((continuous_const.mul continuous_id).add
        (continuous_const.mul Real.continuous_sqrt))).add
        (hΦcont.sub continuous_const)).continuousOn
    have hψderiv : ∀ t ∈ Set.Ioo 0 s,
        HasDerivAt ψ (A₀ * (1 / v + 2 * (Real.sqrt t)⁻¹) + (- h t x + v * Φ t)) t := by
      intro t ht
      have hd_sq : HasDerivAt (fun u => 4 * Real.sqrt u) (2 * (Real.sqrt t)⁻¹) t := by
        have hd := (Real.hasDerivAt_sqrt ht.1.ne').const_mul 4
        convert hd using 1
        field_simp [(Real.sqrt_pos.mpr ht.1).ne']; ring
      have hd1 : HasDerivAt (fun u => A₀ * ((1 / v) * u + 4 * Real.sqrt u))
          (A₀ * (1 / v + 2 * (Real.sqrt t)⁻¹)) t := by
        have hlin : HasDerivAt (fun u => (1 / v) * u) (1 / v) t := by
          simpa using (hasDerivAt_id t).const_mul (1 / v)
        exact (hlin.add hd_sq).const_mul A₀
      exact hd1.add ((hΦ_deriv t).sub_const (Φ 0))
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope ψ
      (fun t => A₀ * (1 / v + 2 * (Real.sqrt t)⁻¹) + (- h t x + v * Φ t))
      hs hψcont hψderiv
    have hpos_d : 0 ≤ A₀ * (1 / v + 2 * (Real.sqrt ξ)⁻¹) + (- h ξ x + v * Φ ξ) := by
      have hb := (hh_bound ξ hξ.1).2
      have hΦξ : 0 ≤ v * Φ ξ := mul_nonneg hv0.le (hΦ_nonneg ξ hξ.1.le)
      linarith
    have hslope : 0 ≤ (ψ s - ψ 0) / (s - 0) := hmvt ▸ hpos_d
    have hψ_ge : ψ 0 ≤ ψ s := by
      rw [sub_zero, div_nonneg_iff] at hslope
      rcases hslope with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    dsimp [ψ] at hψ_ge
    simp only [mul_zero, Real.sqrt_zero, add_zero, sub_self] at hψ_ge
    have : Φ 0 - Φ s ≤ A₀ * (1 / v * s + 4 * Real.sqrt s) := by linarith
    convert this using 2; ring

/-- Free resolvent row $L^2$ bound (`∑ y, ω y * C_v(x,y)^2 ≤ 7 A₀ v^{-1/2}`). -/
theorem freeResolvent_row_L2 (hp : MarkovHeatSemigroup ω L p A₀)
    {v : ℝ} (hv : 1 ≤ v) (x : Ω) :
    wL2Sq ω (freeResolvent p v x) ≤ 7 * A₀ * (Real.sqrt v)⁻¹ :=
  (freeResolvent_row_L2_and_increment hp hv x).1

/-- Free resolvent row $L^{8/3}$ uniform bound (`∑ y, ω y * C_v(x,y)^{8/3} ≤ c_{8/3}`). -/
theorem freeResolvent_row_L8_3 (hp : MarkovHeatSemigroup ω L p A₀)
    {v : ℝ} (hv : 1 ≤ v) (x : Ω) :
    ∑ y, ω y * (freeResolvent p v x y) ^ ((8 : ℝ) / 3) ≤
      24 * (3 * A₀) ^ ((5 : ℝ) / 3) := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hrep : ∀ y, (freeResolvent p v x y) ^ ((8 : ℝ) / 3) =
      ∫ s in Set.Ioi (0 : ℝ),
        ((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
          (tailResolvent p v s x y) ^ ((5 : ℝ) / 3) ∧
      IntegrableOn (fun s =>
        ((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
          (tailResolvent p v s x y) ^ ((5 : ℝ) / 3)) (Set.Ioi 0) := by
    intro y
    let G : ℝ → ℝ := fun s => - (tailResolvent p v s x y) ^ ((8 : ℝ) / 3)
    have hGd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt G
        (((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
          (tailResolvent p v s x y) ^ ((5 : ℝ) / 3)) s := by
      intro s hs
      have hd := ((hasDerivAt_tailResolvent hp hv0 hs x y).rpow_const
        (p := (8 : ℝ) / 3) (Or.inr (by norm_num))).neg
      convert hd using 1
      have h85 : (8 : ℝ) / 3 - 1 = (5 : ℝ) / 3 := by norm_num
      rw [h85]; ring
    have hGc : ContinuousWithinAt G (Set.Ici 0) 0 :=
      ((continuousWithinAt_tailResolvent_zero hp hv0 x y).rpow_const
        (Or.inr (by norm_num))).neg
    have hGt : Tendsto G atTop (𝓝 0) := by
      have hrt : Tendsto (fun s => tailResolvent p v s x y) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by rw [show (0 : ℝ) = (ω y)⁻¹ * (0 / v) by ring]; exact tendsto_const_nhds.mul ((tendsto_exp_neg_mul_atTop hv0).div_const v))
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (tailResolvent_nonneg hp (v := v) hs x y)]
        exact tailResolvent_le_weight hp hv0 hs x y
      have h1 := hrt.rpow_const (p := (8 : ℝ) / 3) (Or.inr (by norm_num))
      rw [Real.zero_rpow (by norm_num)] at h1
      simpa [G] using h1.neg
    have hnonneg : ∀ s ∈ Set.Ioi (0 : ℝ),
        0 ≤ ((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
          (tailResolvent p v s x y) ^ ((5 : ℝ) / 3) := fun s hs =>
      mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (Real.exp_pos _).le (hp.nonneg s hs.out.le x y)))
        (Real.rpow_nonneg (tailResolvent_nonneg hp hs.out.le x y) _)
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg hGc hGd hnonneg hGt
    have hint := integrableOn_Ioi_deriv_of_nonneg hGc hGd hnonneg hGt
    have hG0 : 0 - G 0 = (freeResolvent p v x y) ^ ((8 : ℝ) / 3) := by
      dsimp [G, tailResolvent, freeResolvent]; ring
    rw [hG0] at hftc
    exact ⟨hftc.symm, hint⟩
  have hsum_int : (∑ y, ω y * (freeResolvent p v x y) ^ ((8 : ℝ) / 3)) =
      ∫ s in Set.Ioi (0 : ℝ),
        ∑ y, ω y * (((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
          (tailResolvent p v s x y) ^ ((5 : ℝ) / 3)) := by
    calc (∑ y, ω y * (freeResolvent p v x y) ^ ((8 : ℝ) / 3))
        = ∑ y, ∫ s in Set.Ioi (0 : ℝ),
            ω y * (((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
              (tailResolvent p v s x y) ^ ((5 : ℝ) / 3)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [(hrep y).1, ← integral_const_mul]
      _ = _ := (setIntegral_finset_sum_fn _ fun y _ => (hrep y).2.const_mul (ω y)).symm
  rw [hsum_int]
  let C53 : ℝ := (3 * A₀) ^ ((5 : ℝ) / 3)
  have hC53 : 0 < C53 := Real.rpow_pos_of_pos (by linarith [hp.hA₀]) _
  have hpt : ∀ s > 0,
      (∑ y, ω y * (((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
        (tailResolvent p v s x y) ^ ((5 : ℝ) / 3))) ≤
      ((8 : ℝ) / 3) * C53 * (Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6))) := by
    intro s hs
    have htail53 : ∀ y, (tailResolvent p v s x y) ^ ((5 : ℝ) / 3) ≤
        C53 * (1 + s ^ (- (5 : ℝ) / 6)) := by
      intro y
      have htb := tailResolvent_le_heat hp hv hs x y
      have h1v : 1 / v ≤ 1 := div_le_one_of_le₀ hv hv0.le
      have htb' : tailResolvent p v s x y ≤ A₀ * (1 + 2 * (Real.sqrt s)⁻¹) :=
        htb.trans (mul_le_mul_of_nonneg_left (by linarith) hp.hA₀.le)
      have htr0 := tailResolvent_nonneg hp (v := v) hs.le x y
      by_cases hs1 : 1 ≤ s
      · have hsq1 : (Real.sqrt s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hs1)
        have hle3 : tailResolvent p v s x y ≤ 3 * A₀ := by nlinarith [hp.hA₀]
        calc (tailResolvent p v s x y) ^ ((5 : ℝ) / 3)
            ≤ (3 * A₀) ^ ((5 : ℝ) / 3) :=
              Real.rpow_le_rpow htr0 hle3 (by norm_num)
          _ ≤ C53 * (1 + s ^ (- (5 : ℝ) / 6)) := by
              have : 0 ≤ s ^ (- (5 : ℝ) / 6) := Real.rpow_nonneg hs.le _
              dsimp [C53]; nlinarith
      · have hs1' : s < 1 := lt_of_not_ge hs1
        have hsq1 : 1 ≤ (Real.sqrt s)⁻¹ :=
          one_le_inv₀ (Real.sqrt_pos.mpr hs) |>.mpr (Real.sqrt_le_one.mpr hs1'.le)
        have hle3 : tailResolvent p v s x y ≤ (3 * A₀) * (Real.sqrt s)⁻¹ := by
          nlinarith [hp.hA₀]
        calc (tailResolvent p v s x y) ^ ((5 : ℝ) / 3)
            ≤ ((3 * A₀) * (Real.sqrt s)⁻¹) ^ ((5 : ℝ) / 3) :=
              Real.rpow_le_rpow htr0 hle3 (by norm_num)
          _ = C53 * ((Real.sqrt s)⁻¹) ^ ((5 : ℝ) / 3) := by
              rw [Real.mul_rpow (by linarith [hp.hA₀]) (inv_nonneg.mpr (Real.sqrt_nonneg s))]
          _ = C53 * s ^ (- (5 : ℝ) / 6) := by
              congr 1
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, ← Real.rpow_mul hs.le]
              norm_num
          _ ≤ C53 * (1 + s ^ (- (5 : ℝ) / 6)) := by nlinarith [hC53]
    calc (∑ y, ω y * (((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
          (tailResolvent p v s x y) ^ ((5 : ℝ) / 3)))
        ≤ ∑ y, ω y * (((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
            (C53 * (1 + s ^ (- (5 : ℝ) / 6)))) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hp.hω y).le
          exact mul_le_mul_of_nonneg_left (htail53 y)
            (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (hp.nonneg s hs.le x y)))
      _ = ((8 : ℝ) / 3) * C53 * (Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6))) *
            (∑ y, ω y * p s x y) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ = ((8 : ℝ) / 3) * C53 * (Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6))) := by
          rw [hp.markov s hs.le x, mul_one]
  have hint_56 : IntegrableOn (fun s : ℝ => Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6)))
      (Set.Ioi 0) ∧
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6))) ≤ 9 := by
    have hd1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun u => u + 6 * u ^ ((1 : ℝ) / 6)) (1 + s ^ (- (5 : ℝ) / 6)) s := by
      intro s hs
      have hdr := ((hasDerivAt_id s).rpow_const (p := (1 : ℝ) / 6) (Or.inl hs.1.ne')).const_mul 6
      have h1 := (hasDerivAt_id s).add hdr
      convert h1 using 1
      · ext u; simp
      · have h16 : (1 : ℝ) / 6 - 1 = - (5 : ℝ) / 6 := by norm_num
        dsimp; rw [h16]; ring
    have hc1 : ContinuousOn (fun u : ℝ => u + 6 * u ^ ((1 : ℝ) / 6)) (Set.Icc 0 1) :=
      (continuous_id.add (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))).continuousOn
    have hmaj1 : IntegrableOn (fun s : ℝ => 1 + s ^ (- (5 : ℝ) / 6)) (Set.Ioc 0 1) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hc1 hd1
        (fun s hs => add_nonneg zero_le_one (Real.rpow_nonneg hs.1.le _))
    have hval1_maj : ∫ s in Set.Ioc (0 : ℝ) 1, (1 + s ^ (- (5 : ℝ) / 6)) = 7 := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc1 hd1
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hmaj1)]
      norm_num
    have hmeas : ∀ S : Set ℝ, AEStronglyMeasurable
        (fun s : ℝ => Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6))) (volume.restrict S) :=
      fun _ => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        (measurable_const.add (measurable_id.pow_const _))).aestronglyMeasurable
    have hint1 : IntegrableOn
        (fun s : ℝ => Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6))) (Set.Ioc 0 1) := by
      refine Integrable.mono' hmaj1 (hmeas _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hpos : 0 ≤ 1 + s ^ (- (5 : ℝ) / 6) :=
        add_nonneg zero_le_one (Real.rpow_nonneg hs.1.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos)]
      exact mul_le_of_le_one_left hpos (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    have hval1 : ∫ s in Set.Ioc (0 : ℝ) 1, Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6)) ≤ 7 := by
      rw [← hval1_maj]
      refine setIntegral_mono_on hint1 hmaj1 measurableSet_Ioc fun s hs => ?_
      have hpos : 0 ≤ 1 + s ^ (- (5 : ℝ) / 6) :=
        add_nonneg zero_le_one (Real.rpow_nonneg hs.1.le _)
      exact mul_le_of_le_one_left hpos (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    have hmaj2 : IntegrableOn (fun s : ℝ => 2 * Real.exp (-v * s)) (Set.Ioi 1) :=
      (integrableOn_exp_neg_mul_Ioi hv0 1).const_mul 2
    have hint2 : IntegrableOn
        (fun s : ℝ => Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6))) (Set.Ioi 1) := by
      refine Integrable.mono' hmaj2 (hmeas _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := zero_lt_one.trans hs.out
      have hpos : 0 ≤ 1 + s ^ (- (5 : ℝ) / 6) :=
        add_nonneg zero_le_one (Real.rpow_nonneg hs0.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hr1 : s ^ (- (5 : ℝ) / 6) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hs.out.le (by norm_num)
      linarith
    have hval2 : ∫ s in Set.Ioi (1 : ℝ), Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6)) ≤ 2 := by
      have hle : ∫ s in Set.Ioi (1 : ℝ), Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6)) ≤
          ∫ s in Set.Ioi (1 : ℝ), 2 * Real.exp (-v * s) := by
        refine setIntegral_mono_on hint2 hmaj2 measurableSet_Ioi fun s hs => ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hr1 : s ^ (- (5 : ℝ) / 6) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hs.out.le (by norm_num)
        linarith
      refine hle.trans ?_
      rw [integral_const_mul, integral_exp_neg_mul_Ioi hv0 1]
      have hexp1 : Real.exp (-v * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have : Real.exp (-v * 1) / v ≤ 1 := (div_le_one hv0).mpr (hexp1.trans hv)
      linarith
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi_same
    refine ⟨by rw [← hunion]; exact hint1.union hint2, ?_⟩
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    linarith
  have hint_lhs : IntegrableOn (fun s =>
      ∑ y, ω y * (((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
        (tailResolvent p v s x y) ^ ((5 : ℝ) / 3))) (Set.Ioi 0) :=
    integrableOn_finset_sum_fn _ fun y _ => (hrep y).2.const_mul (ω y)
  calc ∫ s in Set.Ioi (0 : ℝ),
        ∑ y, ω y * (((8 : ℝ) / 3) * (Real.exp (-v * s) * p s x y) *
          (tailResolvent p v s x y) ^ ((5 : ℝ) / 3))
      ≤ ∫ s in Set.Ioi (0 : ℝ),
          ((8 : ℝ) / 3) * C53 * (Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6))) :=
        setIntegral_mono_on hint_lhs (hint_56.1.const_mul _) measurableSet_Ioi fun s hs => hpt s hs
    _ = ((8 : ℝ) / 3) * C53 *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * (1 + s ^ (- (5 : ℝ) / 6)) :=
        integral_const_mul _ _
    _ ≤ ((8 : ℝ) / 3) * C53 * 9 :=
        mul_le_mul_of_nonneg_left hint_56.2 (by positivity)
    _ = 24 * C53 := by ring

/-- Off-diagonal cube majorant (`hm:cube`, eq. 5.1): for `y ≠ z` and `v ≥ 1`,
`C_v(y,z)^3 ≤ 27 A₀^2 ∫_{(0, ∞)} e^{-v s} (1 + s⁻¹) p_s(y,z) ds` (and the integral is finite). -/
theorem hm_cube_bound (hp : MarkovHeatSemigroup ω L p A₀)
    {v : ℝ} (hv : 1 ≤ v) {y z : Ω} (hyz : y ≠ z) :
    IntegrableOn (fun s => Real.exp (-v * s) * (1 + s⁻¹) * p s y z) (Set.Ioi 0) ∧
    (freeResolvent p v y z) ^ 3 ≤
      27 * A₀ ^ 2 * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * (1 + s⁻¹) * p s y z := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  let M : ℝ := (∑ u, |L y u|) * (ω z)⁻¹
  have hp_lip : ∀ s > 0, p s y z ≤ M * s := by
    intro s hs
    have hcont : ContinuousOn (fun t => p t y z) (Set.Icc 0 s) := (hp.continuous_p y z).continuousOn
    have hder : ∀ t ∈ Set.Ioo 0 s,
        HasDerivAt (fun r => p r y z) (- matAct L (fun u => p t u z) y) t :=
      fun t _ => hp.hasDeriv y z t
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t => p t y z)
      (fun t => - matAct L (fun u => p t u z) y) hs hcont hder
    have hp0 : p 0 y z = 0 := by rw [hp.p_zero y z]; simp [hyz]
    rw [hp0, sub_zero, sub_zero] at hmvt
    have hbound : - matAct L (fun u => p ξ u z) y ≤ M := by
      refine (le_abs_self _).trans ?_
      rw [abs_neg]
      unfold matAct
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      dsimp [M]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [abs_mul, abs_of_nonneg (hp.nonneg ξ hξ.1.le u z)]
      exact mul_le_mul_of_nonneg_left (hp.le_inv_weight hξ.1.le u z) (abs_nonneg _)
    have : p s y z / s ≤ M := hmvt ▸ hbound
    exact (div_le_iff₀ hs).mp this
  have hint_rhs : IntegrableOn (fun s => Real.exp (-v * s) * (1 + s⁻¹) * p s y z) (Set.Ioi 0) := by
    have hmaj : IntegrableOn (fun s => ((ω z)⁻¹ + M) * Real.exp (-v * s)) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi hv0 0).const_mul ((ω z)⁻¹ + M)
    refine Integrable.mono' hmaj
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        (measurable_const.add measurable_id.inv)).mul
        (hp.continuous_p y z).measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hpos : 0 ≤ Real.exp (-v * s) * (1 + s⁻¹) * p s y z :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (inv_nonneg.mpr hs.out.le)))
        (hp.nonneg s hs.out.le y z)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have hsinv : s⁻¹ * p s y z ≤ M := by
      calc s⁻¹ * p s y z ≤ s⁻¹ * (M * s) :=
            mul_le_mul_of_nonneg_left (hp_lip s hs.out) (inv_nonneg.mpr hs.out.le)
        _ = M := by field_simp [hs.out.ne']
    have hp1 : p s y z ≤ (ω z)⁻¹ := hp.le_inv_weight hs.out.le y z
    calc Real.exp (-v * s) * (1 + s⁻¹) * p s y z
        = (p s y z + s⁻¹ * p s y z) * Real.exp (-v * s) := by ring
      _ ≤ ((ω z)⁻¹ + M) * Real.exp (-v * s) :=
          mul_le_mul_of_nonneg_right (add_le_add hp1 hsinv) (Real.exp_pos _).le
  let G : ℝ → ℝ := fun s => - (tailResolvent p v s y z) ^ 3
  have hGd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt G
      (3 * (Real.exp (-v * s) * p s y z) * (tailResolvent p v s y z) ^ 2) s := by
    intro s hs
    have hd := ((hasDerivAt_tailResolvent hp hv0 hs y z).pow 3).neg
    convert hd using 1; ring
  have hGc : ContinuousWithinAt G (Set.Ici 0) 0 :=
    ((continuousWithinAt_tailResolvent_zero hp hv0 y z).pow 3).neg
  have hGt : Tendsto G atTop (𝓝 0) := by
    have hrt : Tendsto (fun s => tailResolvent p v s y z) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by rw [show (0 : ℝ) = (ω z)⁻¹ * (0 / v) by ring]; exact tendsto_const_nhds.mul ((tendsto_exp_neg_mul_atTop hv0).div_const v))
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (tailResolvent_nonneg hp (v := v) hs y z)]
      exact tailResolvent_le_weight hp hv0 hs y z
    simpa [G] using (hrt.pow 3).neg
  have hnonneg : ∀ s ∈ Set.Ioi (0 : ℝ),
      0 ≤ 3 * (Real.exp (-v * s) * p s y z) * (tailResolvent p v s y z) ^ 2 := fun s hs =>
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (Real.exp_pos _).le (hp.nonneg s hs.out.le y z))) (sq_nonneg _)
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg hGc hGd hnonneg hGt
  have hint_G := integrableOn_Ioi_deriv_of_nonneg hGc hGd hnonneg hGt
  have hG0 : 0 - G 0 = (freeResolvent p v y z) ^ 3 := by
    dsimp [G, tailResolvent, freeResolvent]; ring
  rw [hG0] at hftc
  refine ⟨hint_rhs, ?_⟩
  rw [← hftc, ← integral_const_mul]
  refine setIntegral_mono_on hint_G (hint_rhs.const_mul (27 * A₀ ^ 2)) measurableSet_Ioi fun s hs => ?_
  have htb := tailResolvent_le_heat hp hv hs y z
  have h1v : 1 / v ≤ 1 := div_le_one_of_le₀ hv hv0.le
  have htb' : tailResolvent p v s y z ≤ A₀ * (1 + 2 * (Real.sqrt s)⁻¹) :=
    htb.trans (mul_le_mul_of_nonneg_left (by linarith) hp.hA₀.le)
  have hsq_le : (tailResolvent p v s y z) ^ 2 ≤ 9 * A₀ ^ 2 * (1 + s⁻¹) := by
    have h1 : (1 + 2 * (Real.sqrt s)⁻¹) ^ 2 ≤ 9 * (1 + s⁻¹) := by
      have hsq_inv : ((Real.sqrt s)⁻¹) ^ 2 = s⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hs.out.le]
      have h2ab : 2 * (Real.sqrt s)⁻¹ ≤ 1 + ((Real.sqrt s)⁻¹) ^ 2 := by
        nlinarith [sq_nonneg (1 - (Real.sqrt s)⁻¹)]
      nlinarith [inv_nonneg.mpr hs.out.le]
    calc (tailResolvent p v s y z) ^ 2
        ≤ (A₀ * (1 + 2 * (Real.sqrt s)⁻¹)) ^ 2 :=
          pow_le_pow_left₀ (tailResolvent_nonneg hp (v := v) hs.out.le y z) htb' 2
      _ = A₀ ^ 2 * (1 + 2 * (Real.sqrt s)⁻¹) ^ 2 := by ring
      _ ≤ A₀ ^ 2 * (9 * (1 + s⁻¹)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg A₀)
      _ = 9 * A₀ ^ 2 * (1 + s⁻¹) := by ring
  calc 3 * (Real.exp (-v * s) * p s y z) * (tailResolvent p v s y z) ^ 2
      ≤ 3 * (Real.exp (-v * s) * p s y z) * (9 * A₀ ^ 2 * (1 + s⁻¹)) :=
        mul_le_mul_of_nonneg_left hsq_le
          (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (hp.nonneg s hs.out.le y z)))
    _ = 27 * A₀ ^ 2 * (Real.exp (-v * s) * (1 + s⁻¹) * p s y z) := by ring

/-- Section 5 increment estimate (`hm:jump`, eq. 5.2):
`‖∫ C_v(·, z)^3 |C_v(x, z) - C_v(x, ·)| dz‖₂ ≤ c_jump v^{-1/4}` uniformly for `v ≥ 1`. -/
theorem hm_jump_bound (hp : MarkovHeatSemigroup ω L p A₀)
    {v : ℝ} (hv : 1 ≤ v) (x : Ω) :
    wL2 ω (fun y => ∑ z, ω z * (freeResolvent p v y z) ^ 3 *
        |freeResolvent p v x z - freeResolvent p v x y|) ≤
      (918 * A₀ ^ 2 * Real.sqrt A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hω0 : ∀ u, 0 ≤ ω u := fun u => (hp.hω u).le
  let f : Ω → ℝ := freeResolvent p v x
  let H : ℝ → Ω → ℝ := fun s y =>
    Real.exp (-v * s) * (1 + s⁻¹) * ∑ z, ω z * p s y z * |f z - f y|
  have hH_int : ∀ y, IntegrableOn (fun s => H s y) (Set.Ioi 0) := by
    intro y
    have hrew : (fun s => H s y) = fun s =>
        ∑ z, (ω z * |f z - f y|) * (if y = z then 0 else Real.exp (-v * s) * (1 + s⁻¹) * p s y z) := by
      ext s; dsimp [H]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hyz : y = z
      · subst hyz; simp
      · simp [hyz]; ring
    rw [hrew]
    refine integrableOn_finset_sum_fn _ fun z _ => ?_
    by_cases hyz : y = z
    · subst hyz; simp
    · simp only [hyz, ↓reduceIte]
      exact (hm_cube_bound hp hv hyz).1.const_mul (ω z * |f z - f y|)
  have htarget_le : ∀ y, |∑ z, ω z * (freeResolvent p v y z) ^ 3 * (|f z - f y|)| ≤
      27 * A₀ ^ 2 * ∫ s in Set.Ioi (0 : ℝ), H s y := by
    intro y
    have h0 : 0 ≤ ∑ z, ω z * (freeResolvent p v y z) ^ 3 * |f z - f y| :=
      Finset.sum_nonneg fun z _ => mul_nonneg
        (mul_nonneg (hω0 z) (pow_nonneg (freeResolvent_nonneg hp y z) 3)) (abs_nonneg _)
    rw [abs_of_nonneg h0]
    have hsum : (∫ s in Set.Ioi (0 : ℝ), H s y) =
        ∑ z, (ω z * |f z - f y|) *
          ∫ s in Set.Ioi (0 : ℝ), (if y = z then 0 else Real.exp (-v * s) * (1 + s⁻¹) * p s y z) := by
      have hrew : (fun s => H s y) = fun s =>
          ∑ z, (ω z * |f z - f y|) * (if y = z then 0 else Real.exp (-v * s) * (1 + s⁻¹) * p s y z) := by
        ext s; dsimp [H]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hyz : y = z
        · subst hyz; simp
        · simp [hyz]; ring
      rw [hrew, setIntegral_finset_sum_fn]
      · refine Finset.sum_congr rfl fun z _ => integral_const_mul _ _
      · intro z _
        by_cases hyz : y = z
        · subst hyz; simp
        · simp only [hyz, ↓reduceIte]
          exact (hm_cube_bound hp hv hyz).1.const_mul _
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hyz : y = z
    · subst hyz; simp
    · simp only [hyz, ↓reduceIte]
      have hc := (hm_cube_bound hp hv hyz).2
      calc ω z * (freeResolvent p v y z) ^ 3 * |f z - f y|
          = (ω z * |f z - f y|) * (freeResolvent p v y z) ^ 3 := by ring
        _ ≤ (ω z * |f z - f y|) *
              (27 * A₀ ^ 2 * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * (1 + s⁻¹) * p s y z) :=
            mul_le_mul_of_nonneg_left hc (mul_nonneg (hω0 z) (abs_nonneg _))
        _ = 27 * A₀ ^ 2 *
              ((ω z * |f z - f y|) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * (1 + s⁻¹) * p s y z) := by
            ring
  have hL2_inc : ∀ s > 0,
      wL2 ω (fun y => ∑ z, ω z * p s y z * |f z - f y|) ≤
        Real.sqrt (14 * A₀) * min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s)) := by
    intro s hs
    have hcs_markov : ∀ y, (∑ z, ω z * p s y z * |f z - f y|) ^ 2 ≤
        ∑ z, ω z * p s y z * (f z - f y) ^ 2 := by
      intro y
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun z => Real.sqrt (ω z * p s y z))
        (fun z => Real.sqrt (ω z * p s y z) * |f z - f y|)
      have hl : (∑ z, Real.sqrt (ω z * p s y z) * (Real.sqrt (ω z * p s y z) * |f z - f y|)) =
          ∑ z, ω z * p s y z * |f z - f y| := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have h0 : 0 ≤ ω z * p s y z := mul_nonneg (hω0 z) (hp.nonneg s hs.le y z)
        calc Real.sqrt (ω z * p s y z) * (Real.sqrt (ω z * p s y z) * |f z - f y|)
            = (Real.sqrt (ω z * p s y z) * Real.sqrt (ω z * p s y z)) * |f z - f y| := by ring
          _ = ω z * p s y z * |f z - f y| := by rw [Real.mul_self_sqrt h0]
      have hr1 : (∑ z, (Real.sqrt (ω z * p s y z)) ^ 2) = 1 := by
        calc (∑ z, (Real.sqrt (ω z * p s y z)) ^ 2)
            = ∑ z, ω z * p s y z := Finset.sum_congr rfl fun z _ =>
                Real.sq_sqrt (mul_nonneg (hω0 z) (hp.nonneg s hs.le y z))
          _ = 1 := hp.markov s hs.le y
      have hr2 : (∑ z, (Real.sqrt (ω z * p s y z) * |f z - f y|) ^ 2) =
          ∑ z, ω z * p s y z * (f z - f y) ^ 2 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hω0 z) (hp.nonneg s hs.le y z)), sq_abs]
      rw [hl, hr1, hr2, one_mul] at hcs
      exact hcs
    have hdir : (∑ y, ω y * ∑ z, ω z * p s y z * (f z - f y) ^ 2) =
        2 * wInner ω f (fun y => f y - kAct ω (p s) f y) := by
      have hexp : (∑ y, ω y * ∑ z, ω z * p s y z * (f z - f y) ^ 2) =
          (∑ y, ∑ z, ω y * ω z * p s y z * (f z) ^ 2) +
          (∑ y, ∑ z, ω y * ω z * p s y z * (f y) ^ 2) -
          2 * (∑ y, ∑ z, ω y * ω z * p s y z * f y * f z) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      have hs1 : (∑ y, ∑ z, ω y * ω z * p s y z * (f y) ^ 2) = wL2Sq ω f := by
        unfold wL2Sq
        refine Finset.sum_congr rfl fun y _ => ?_
        have : (∑ z, ω y * ω z * p s y z * (f y) ^ 2) =
            ω y * (f y) ^ 2 * (∑ z, ω z * p s y z) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
        rw [this, hp.markov s hs.le y, mul_one]
      have hs2 : (∑ y, ∑ z, ω y * ω z * p s y z * (f z) ^ 2) = wL2Sq ω f := by
        rw [Finset.sum_comm]; unfold wL2Sq
        refine Finset.sum_congr rfl fun z _ => ?_
        have : (∑ y, ω y * ω z * p s y z * (f z) ^ 2) =
            ω z * (f z) ^ 2 * (∑ y, ω y * p s z y) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [hp.symm s hs.le y z]; ring
        rw [this, hp.markov s hs.le z, mul_one]
      rw [hexp, hs1, hs2]
      unfold wInner wL2Sq kAct
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      have hlhs : (2 * ∑ z, ω y * ω z * p s y z * f y * f z) =
          (2 * ω y * f y) * ∑ z, ω z * p s y z * f z := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hlhs]
      ring
    have hL2Sq_le : wL2Sq ω (fun y => ∑ z, ω z * p s y z * |f z - f y|) ≤
        2 * wInner ω f (fun y => f y - kAct ω (p s) f y) := by
      rw [← hdir]; unfold wL2Sq
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcs_markov y) (hω0 y)
    have hboth := freeResolvent_row_L2_and_increment hp hv x
    have hp_pos : 0 ≤ wInner ω f (kAct ω (p s) f) := by
      have hs2 : 0 ≤ s / 2 := div_nonneg hs.le zero_le_two
      have heq : wInner ω f (kAct ω (p s) f) = wL2Sq ω (kAct ω (p (s / 2)) f) := by
        unfold wInner wL2Sq kAct
        have ha : (∑ u, ω u * (∑ y, ω y * p (s / 2) u y * f y) ^ 2) =
            ∑ y, ∑ z, ω y * f y * (ω z * (∑ u, ω u * p (s / 2) y u * p (s / 2) u z) * f z) := by
          have hb : (∑ u, ω u * (∑ y, ω y * p (s / 2) u y * f y) ^ 2) =
              ∑ u, ∑ y, ∑ z, ω u * (ω y * p (s / 2) u y * f y) * (ω z * p (s / 2) u z * f z) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
          rw [hb, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hp.symm (s / 2) hs2 u y]; ring
        rw [ha]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hp.semi (s / 2) hs2 (s / 2) hs2 y z]
        have : s / 2 + s / 2 = s := by ring
        rw [this]
      rw [heq]; exact wL2Sq_nonneg hω0 _
    have hinc_le_f2 : wInner ω f (fun y => f y - kAct ω (p s) f y) ≤ 7 * A₀ * (Real.sqrt v)⁻¹ := by
      have : wInner ω f (fun y => f y - kAct ω (p s) f y) =
          wL2Sq ω f - wInner ω f (kAct ω (p s) f) := by
        rw [← wInner_self_eq_wL2Sq]; unfold wInner
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      linarith [hboth.1]
    by_cases hsv : s ≤ v⁻¹
    · have hs1 : s ≤ 1 := hsv.trans (inv_le_one_of_one_le₀ hv)
      have hsv_le : s / v ≤ Real.sqrt s := by
        have h1 : s / v ≤ s := div_le_self hs.le hv
        have h2 : s ≤ Real.sqrt s := by
          have hsq : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
          calc s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs.le).symm
            _ ≤ Real.sqrt s * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg s)
            _ = Real.sqrt s := mul_one _
        exact h1.trans h2
      have hb2 : 2 * wInner ω f (fun y => f y - kAct ω (p s) f y) ≤ 14 * A₀ * Real.sqrt s := by
        have hinc : wInner ω f (fun y => f y - kAct ω (p s) f y) ≤ A₀ * (s / v + 4 * Real.sqrt s) :=
          hboth.2 s hs
        nlinarith [hp.hA₀, Real.sqrt_nonneg s]
      have hmin_eq : min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s)) =
          Real.sqrt (Real.sqrt s) := by
        refine min_eq_right (Real.sqrt_le_sqrt ?_)
        rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hsv
      rw [hmin_eq]
      calc wL2 ω (fun y => ∑ z, ω z * p s y z * |f z - f y|)
          ≤ Real.sqrt (14 * A₀ * Real.sqrt s) := Real.sqrt_le_sqrt (hL2Sq_le.trans hb2)
        _ = Real.sqrt (14 * A₀) * Real.sqrt (Real.sqrt s) :=
            Real.sqrt_mul (by linarith [hp.hA₀]) _
    · have hsv' : v⁻¹ ≤ s := (lt_of_not_ge hsv).le
      have hb1 : 2 * wInner ω f (fun y => f y - kAct ω (p s) f y) ≤ 14 * A₀ * (Real.sqrt v)⁻¹ := by
        linarith
      have hmin_eq : min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s)) =
          Real.sqrt ((Real.sqrt v)⁻¹) := by
        refine min_eq_left (Real.sqrt_le_sqrt ?_)
        rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hsv'
      rw [hmin_eq]
      calc wL2 ω (fun y => ∑ z, ω z * p s y z * |f z - f y|)
          ≤ Real.sqrt (14 * A₀ * (Real.sqrt v)⁻¹) := Real.sqrt_le_sqrt (hL2Sq_le.trans hb1)
        _ = Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) :=
            Real.sqrt_mul (by linarith [hp.hA₀]) _
  let M_s : ℝ → ℝ := fun s =>
    Real.sqrt (14 * A₀) * Real.exp (-v * s) * (1 + s⁻¹) *
      min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s))
  have hH_L2_le : ∀ s > 0, wL2 ω (H s) ≤ M_s s := by
    intro s hs
    have hpos : 0 ≤ Real.exp (-v * s) * (1 + s⁻¹) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (inv_nonneg.mpr hs.le))
    have hscale : wL2 ω (H s) =
        (Real.exp (-v * s) * (1 + s⁻¹)) * wL2 ω (fun y => ∑ z, ω z * p s y z * |f z - f y|) := by
      unfold wL2 wL2Sq
      have : (∑ y, ω y * (H s y) ^ 2) =
          (Real.exp (-v * s) * (1 + s⁻¹)) ^ 2 *
            ∑ y, ω y * (∑ z, ω z * p s y z * |f z - f y|) ^ 2 := by
        dsimp [H]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]
    rw [hscale]
    calc (Real.exp (-v * s) * (1 + s⁻¹)) * wL2 ω (fun y => ∑ z, ω z * p s y z * |f z - f y|)
        ≤ (Real.exp (-v * s) * (1 + s⁻¹)) *
            (Real.sqrt (14 * A₀) * min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s))) :=
          mul_le_mul_of_nonneg_left (hL2_inc s hs) hpos
      _ = M_s s := by dsimp [M_s]; ring
  have hinv_pos : 0 < v⁻¹ := inv_pos.mpr hv0
  have hv14_eq : v ^ (- (1 : ℝ) / 4) = Real.sqrt ((Real.sqrt v)⁻¹) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg hv0.le, ← Real.rpow_mul hv0.le]
    norm_num
  have hM_int : IntegrableOn M_s (Set.Ioi 0) ∧
      (∫ s in Set.Ioi (0 : ℝ), M_s s) ≤ 9 * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by
    have hd1 : ∀ s ∈ Set.Ioo (0 : ℝ) v⁻¹,
        HasDerivAt (fun u => (4 : ℝ) / 5 * u ^ ((5 : ℝ) / 4) + 4 * u ^ ((1 : ℝ) / 4))
          (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) s := by
      intro s hs
      have h1 := ((hasDerivAt_id s).rpow_const (p := (5 : ℝ) / 4) (Or.inl hs.1.ne')).const_mul ((4 : ℝ) / 5)
      have h2 := ((hasDerivAt_id s).rpow_const (p := (1 : ℝ) / 4) (Or.inl hs.1.ne')).const_mul 4
      convert h1.add h2 using 1
      · ext u; simp
      · have ha1 : (5 : ℝ) / 4 - 1 = (1 : ℝ) / 4 := by norm_num
        have ha2 : (1 : ℝ) / 4 - 1 = - (3 : ℝ) / 4 := by norm_num
        dsimp; rw [ha1, ha2]; ring
    have hc1 : ContinuousOn (fun u : ℝ => (4 : ℝ) / 5 * u ^ ((5 : ℝ) / 4) + 4 * u ^ ((1 : ℝ) / 4))
        (Set.Icc 0 v⁻¹) :=
      ((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).add
        (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))).continuousOn
    have hmaj1 : IntegrableOn
        (fun s : ℝ => Real.sqrt (14 * A₀) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)))
        (Set.Ioc 0 v⁻¹) :=
      (intervalIntegral.integrableOn_deriv_of_nonneg hc1 hd1
        (fun s hs => add_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg hs.1.le _))).const_mul _
    have hval1_maj : ∫ s in Set.Ioc (0 : ℝ) v⁻¹,
        Real.sqrt (14 * A₀) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) ≤
        5 * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hinv_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hinv_pos.le hc1 hd1
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hinv_pos.le).mpr
            (intervalIntegral.integrableOn_deriv_of_nonneg hc1 hd1
              (fun s hs => add_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg hs.1.le _))))]
      rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
      simp only [mul_zero, add_zero, sub_zero]
      have h54 : (v⁻¹) ^ ((5 : ℝ) / 4) ≤ (v⁻¹) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_ge hinv_pos (inv_le_one_of_one_le₀ hv) (by norm_num)
      have h14 : (v⁻¹) ^ ((1 : ℝ) / 4) = Real.sqrt ((Real.sqrt v)⁻¹) := by
        rw [← hv14_eq, ← Real.rpow_neg_one, ← Real.rpow_mul hv0.le]; norm_num
      rw [h14] at h54 ⊢
      have hc0 : 0 ≤ Real.sqrt (14 * A₀) := Real.sqrt_nonneg _
      have hsq_pos : 0 ≤ Real.sqrt ((Real.sqrt v)⁻¹) := Real.sqrt_nonneg _
      calc Real.sqrt (14 * A₀) * (4 / 5 * (v⁻¹) ^ ((5 : ℝ) / 4) + 4 * Real.sqrt ((Real.sqrt v)⁻¹))
          ≤ Real.sqrt (14 * A₀) * (5 * Real.sqrt ((Real.sqrt v)⁻¹)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc0
        _ = 5 * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by ring
    have hM_meas : ∀ S : Set ℝ, AEStronglyMeasurable M_s (volume.restrict S) := fun _ =>
      ((((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable.mul
        (measurable_const.add measurable_id.inv)).mul
        (measurable_const.min (Real.continuous_sqrt.comp Real.continuous_sqrt).measurable))).aestronglyMeasurable
    have hM_le1 : ∀ s ∈ Set.Ioc (0 : ℝ) v⁻¹,
        M_s s ≤ Real.sqrt (14 * A₀) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) := by
      intro s hs
      dsimp [M_s]
      have hmin : min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s)) ≤
          s ^ ((1 : ℝ) / 4) := by
        refine (min_le_right _ _).trans_eq ?_
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.1.le]; norm_num
      have hexp1 : Real.exp (-v * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hs_split : (1 + s⁻¹) * s ^ ((1 : ℝ) / 4) = s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4) := by
        rw [add_mul, one_mul]; congr 1
        rw [← Real.rpow_neg_one, ← Real.rpow_add hs.1]; norm_num
      have h0a : 0 ≤ Real.sqrt (14 * A₀) := Real.sqrt_nonneg _
      have h0b : 0 ≤ 1 + s⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr hs.1.le)
      have h0m : 0 ≤ min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s)) :=
        le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc Real.sqrt (14 * A₀) * Real.exp (-v * s) * (1 + s⁻¹) *
            min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s))
          ≤ Real.sqrt (14 * A₀) * 1 * (1 + s⁻¹) *
            min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s)) := by
            nlinarith [mul_nonneg h0a (mul_nonneg h0b h0m)]
        _ ≤ Real.sqrt (14 * A₀) * 1 * (1 + s⁻¹) * s ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = Real.sqrt (14 * A₀) * (s ^ ((1 : ℝ) / 4) + s ^ (- (3 : ℝ) / 4)) := by
            rw [mul_one, mul_assoc, hs_split]
    have hint1 : IntegrableOn M_s (Set.Ioc 0 v⁻¹) := by
      refine Integrable.mono' hmaj1 (hM_meas _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hM0 : 0 ≤ M_s s := by
        dsimp [M_s]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
          (add_nonneg zero_le_one (inv_nonneg.mpr hs.1.le)))
          (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hM0]
      exact hM_le1 s hs
    have hval1 : ∫ s in Set.Ioc (0 : ℝ) v⁻¹, M_s s ≤
        5 * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) :=
      (setIntegral_mono_on hint1 hmaj1 measurableSet_Ioc hM_le1).trans hval1_maj
    have hmaj2 : IntegrableOn
        (fun s => (2 * v * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) * Real.exp (-v * s))
        (Set.Ioi v⁻¹) :=
      (integrableOn_exp_neg_mul_Ioi hv0 v⁻¹).const_mul _
    have hM_le2 : ∀ s ∈ Set.Ioi v⁻¹,
        M_s s ≤ (2 * v * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) * Real.exp (-v * s) := by
      intro s hs
      dsimp [M_s]
      have hmin : min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s)) ≤
          Real.sqrt ((Real.sqrt v)⁻¹) := min_le_left _ _
      have hsinv : 1 + s⁻¹ ≤ 2 * v := by
        have : s⁻¹ ≤ v := inv_le_of_inv_le₀ hv0 hs.out.le
        linarith
      have h0m : 0 ≤ min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s)) :=
        le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc Real.sqrt (14 * A₀) * Real.exp (-v * s) * (1 + s⁻¹) *
            min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s))
          = (Real.sqrt (14 * A₀) * Real.exp (-v * s)) *
              ((1 + s⁻¹) * min (Real.sqrt ((Real.sqrt v)⁻¹)) (Real.sqrt (Real.sqrt s))) := by
            ring
        _ ≤ (Real.sqrt (14 * A₀) * Real.exp (-v * s)) * ((2 * v) * Real.sqrt ((Real.sqrt v)⁻¹)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
            exact mul_le_mul hsinv hmin h0m (by linarith)
        _ = (2 * v * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) * Real.exp (-v * s) := by ring
    have hint2 : IntegrableOn M_s (Set.Ioi v⁻¹) := by
      refine Integrable.mono' hmaj2 (hM_meas _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hinv_pos.trans hs.out
      have hM0 : 0 ≤ M_s s := by
        dsimp [M_s]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
          (add_nonneg zero_le_one (inv_nonneg.mpr hs0.le)))
          (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hM0]
      exact hM_le2 s hs
    have hval2 : ∫ s in Set.Ioi v⁻¹, M_s s ≤
        2 * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by
      refine (setIntegral_mono_on hint2 hmaj2 measurableSet_Ioi hM_le2).trans ?_
      rw [integral_const_mul, integral_exp_neg_mul_Ioi hv0 v⁻¹]
      have hexp1 : Real.exp (-v * v⁻¹) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_mul, mul_inv_cancel₀ hv0.ne']; norm_num)
      have hdiv : Real.exp (-v * v⁻¹) / v ≤ 1 / v := div_le_div_of_nonneg_right hexp1 hv0.le
      calc (2 * v * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) * (Real.exp (-v * v⁻¹) / v)
          ≤ (2 * v * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) * (1 / v) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 2 * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by field_simp [hv0.ne']
    have hunion : Set.Ioc (0 : ℝ) v⁻¹ ∪ Set.Ioi v⁻¹ = Set.Ioi 0 :=
      Set.Ioc_union_Ioi_eq_Ioi hinv_pos.le
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) v⁻¹) (Set.Ioi v⁻¹) := Set.Ioc_disjoint_Ioi_same
    refine ⟨by rw [← hunion]; exact hint1.union hint2, ?_⟩
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    have : 0 ≤ Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by positivity
    linarith
  have hint_wL2H : IntegrableOn (fun s => wL2 ω (H s)) (Set.Ioi 0) := by
    refine Integrable.mono' hM_int.1 ?_ ?_
    · unfold wL2 wL2Sq
      refine (Real.continuous_sqrt.measurable.comp ?_).aestronglyMeasurable
      refine Finset.measurable_sum _ fun y _ => measurable_const.mul ?_
      dsimp [H]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
        (measurable_const.add measurable_id.inv)).mul
        (Finset.measurable_sum _ fun z _ =>
          (measurable_const.mul (hp.continuous_p y z).measurable).mul measurable_const)).pow_const 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (wL2_nonneg ω (H s))]
      exact hH_L2_le s hs
  let u : Ω → ℝ := fun y => ∫ s in Set.Ioi (0 : ℝ), H s y
  have hmink : wL2 ω u ≤ ∫ s in Set.Ioi (0 : ℝ), wL2 ω (H s) := by
    by_cases h0 : wL2 ω u = 0
    · rw [h0]; exact setIntegral_nonneg measurableSet_Ioi fun s _ => wL2_nonneg _ _
    · have hpos : 0 < wL2 ω u := lt_of_le_of_ne (wL2_nonneg _ _) (Ne.symm h0)
      have hsq : (wL2 ω u) ^ 2 ≤ wL2 ω u * ∫ s in Set.Ioi (0 : ℝ), wL2 ω (H s) := by
        rw [sq_wL2 hω0 u]
        have heq : wL2Sq ω u = ∫ s in Set.Ioi (0 : ℝ), wInner ω u (H s) := by
          unfold wL2Sq wInner
          have h1 : (∑ y, ω y * (u y) ^ 2) = ∑ y, (ω y * u y) * ∫ s in Set.Ioi (0 : ℝ), H s y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp [u]; ring
          rw [h1]
          simp_rw [← integral_const_mul]
          rw [← setIntegral_finset_sum_fn _ fun y _ => (hH_int y).const_mul (ω y * u y)]
        rw [heq, ← integral_const_mul]
        have hint_inner : IntegrableOn (fun s => wInner ω u (H s)) (Set.Ioi 0) := by
          have : (fun s => wInner ω u (H s)) = fun s => ∑ y, (ω y * u y) * H s y := by
            ext s; unfold wInner; refine Finset.sum_congr rfl fun y _ => by ring
          rw [this]
          exact integrableOn_finset_sum_fn _ fun y _ => (hH_int y).const_mul (ω y * u y)
        refine setIntegral_mono_on hint_inner (hint_wL2H.const_mul (wL2 ω u))
          measurableSet_Ioi fun s _ => ?_
        exact (le_abs_self _).trans (abs_wInner_le hω0 u (H s))
      have hsq' : wL2 ω u * wL2 ω u ≤ wL2 ω u * ∫ s in Set.Ioi (0 : ℝ), wL2 ω (H s) := by
        linarith
      exact le_of_mul_le_mul_left hsq' hpos
  have hsqrt14 : Real.sqrt 14 ≤ (34 : ℝ) / 9 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (34 : ℝ) / 9)]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc wL2 ω (fun y => ∑ z, ω z * (freeResolvent p v y z) ^ 3 * |f z - f y|)
      ≤ wL2 ω (fun y => 27 * A₀ ^ 2 * u y) := wL2_mono hω0 htarget_le
    _ = 27 * A₀ ^ 2 * wL2 ω u := by
        unfold wL2 wL2Sq
        have : (∑ y, ω y * (27 * A₀ ^ 2 * u y) ^ 2) =
            (27 * A₀ ^ 2) ^ 2 * ∑ y, ω y * (u y) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ 27 * A₀ ^ 2 * (∫ s in Set.Ioi (0 : ℝ), wL2 ω (H s)) :=
        mul_le_mul_of_nonneg_left hmink (by positivity)
    _ ≤ 27 * A₀ ^ 2 * (∫ s in Set.Ioi (0 : ℝ), M_s s) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hint_wL2H hM_int.1 measurableSet_Ioi fun s hs => hH_L2_le s hs)
          (by positivity)
    _ ≤ 27 * A₀ ^ 2 * (9 * Real.sqrt (14 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) :=
        mul_le_mul_of_nonneg_left hM_int.2 (by positivity)
    _ ≤ (918 * A₀ ^ 2 * Real.sqrt A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 14)]
        have hv14_0 : 0 ≤ Real.sqrt ((Real.sqrt v)⁻¹) := Real.sqrt_nonneg _
        have hA0s : 0 ≤ A₀ ^ 2 * Real.sqrt A₀ * Real.sqrt ((Real.sqrt v)⁻¹) := by positivity
        nlinarith

end FreeResolvent

/-! ### Skeleton Equation System and Full High-Mass Pair Bootstrap (Section 5) -/

section PairBootstrap

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The symmetric jump operator `J f(y) = 96 λ_y ∫ λ_z G(y,z)^3 (f(z) - f(y)) dz` of Section 5. -/
def skelJumpOp (ω lam : Ω → ℝ) (G : Ω → Ω → ℝ) (f : Ω → ℝ) (y : Ω) : ℝ :=
  96 * lam y * ∑ z, ω z * lam z * (G y z) ^ 3 * (f z - f y)

/-- The effective potential `V_y = r_y + 12 λ_y G(y,y) - 96 λ_y ∫ λ_z G(y,z)^3 dz` of Section 5. -/
def skelPotential (ω r lam : Ω → ℝ) (G : Ω → Ω → ℝ) (y : Ω) : ℝ :=
  r y + 12 * lam y * G y y - 96 * lam y * ∑ z, ω z * lam z * (G y z) ^ 3

/-- The quartic remainder kernel `F(y,z)` of Section 5 (`[J, Lemma 4.2]`). -/
def skelFKernel (ω : Ω → ℝ) (G : Ω → Ω → ℝ) (y z : Ω) : ℝ :=
  G y z * (∑ u, ω u * (G y u) ^ 2 * (G u z) ^ 2) +
  (G y z) ^ 2 * (∑ u, ω u * G y u * (G u z) ^ 2)

/-- Skeleton pair equation system `(L + V - J) G = I - R` from Griffiths I, integration by parts,
and the second skeleton inequality (`[J, Lemma 4.2]`) on a finite weighted graph. -/
structure SkeletonPairEquation (ω : Ω → ℝ) (L_mat : Ω → Ω → ℝ)
    (r lam : Ω → ℝ) (c_skel : ℝ) (G : Ω → Ω → ℝ) : Prop where
  symm : ∀ x y, G x y = G y x
  nonneg : ∀ x y, 0 ≤ G x y
  rem_exists : ∃ R_rem : Ω → Ω → ℝ,
    (∀ y w, 0 ≤ R_rem y w) ∧
    (∀ y w, R_rem y w ≤ c_skel * ∑ z, ω z * skelFKernel ω G y z * G z w) ∧
    (∀ y w, matAct L_mat (fun u => G u w) y +
            skelPotential ω r lam G y * G y w -
            skelJumpOp ω lam G (fun u => G u w) y =
            (if y = w then (ω y)⁻¹ else 0) - R_rem y w)

omit [DecidableEq Ω] in
/-- Symmetry of `skelJumpOp` with respect to the weighted inner product `wInner ω`. -/
theorem skelJumpOp_self_adjoint {ω lam : Ω → ℝ} {G : Ω → Ω → ℝ}
    (hG : ∀ x y, G x y = G y x) (f g : Ω → ℝ) :
    wInner ω g (skelJumpOp ω lam G f) = wInner ω (skelJumpOp ω lam G g) f := by
  unfold wInner skelJumpOp
  have hexp : ∀ a b : Ω → ℝ,
      (∑ y, ω y * a y * (96 * lam y * ∑ z, ω z * lam z * (G y z) ^ 3 * (b z - b y))) =
      (∑ y, ∑ z, 96 * ω y * ω z * lam y * lam z * (G y z) ^ 3 * a y * b z) -
      (∑ y, ∑ z, 96 * ω y * ω z * lam y * lam z * (G y z) ^ 3 * a y * b y) := by
    intro a b
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hrhs_comm :
      (∑ x, ω x * (96 * lam x * ∑ z, ω z * lam z * (G x z) ^ 3 * (g z - g x)) * f x) =
      ∑ x, ω x * f x * (96 * lam x * ∑ z, ω z * lam z * (G x z) ^ 3 * (g z - g x)) :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [hrhs_comm, hexp g f, hexp f g]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hG z y]; ring
  · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

/-- Resolvent inversion identity: if `C = freeResolvent p v`, then for any `φ : Ω → ℝ`,
`∑ y, ω y * C x y * (matAct L φ y + v * φ y) = φ x`. -/
lemma freeResolvent_left_inv {ω : Ω → ℝ} {L : Ω → Ω → ℝ} {p : ℝ → Ω → Ω → ℝ} {A₀ : ℝ}
    (hp : MarkovHeatSemigroup ω L p A₀) {v : ℝ} (hv : 0 < v) (φ : Ω → ℝ) (x : Ω) :
    ∑ y, ω y * freeResolvent p v x y * (matAct L φ y + v * φ y) = φ x := by
  have hsa : (∑ y, ω y * freeResolvent p v x y * matAct L φ y) =
      ∑ y, ω y * matAct L (fun u => freeResolvent p v u x) y * φ y := by
    have : (∑ y, ω y * freeResolvent p v x y * matAct L φ y) =
        wInner ω (freeResolvent p v x) (matAct L φ) := rfl
    rw [this, hp.hL.self_adjoint]
    unfold wInner
    refine Finset.sum_congr rfl fun y _ => ?_
    have hfsym : freeResolvent p v x = fun u => freeResolvent p v u x := by
      ext u; exact freeResolvent_symm hp v x u
    rw [hfsym]
  calc ∑ y, ω y * freeResolvent p v x y * (matAct L φ y + v * φ y)
      = (∑ y, ω y * freeResolvent p v x y * matAct L φ y) +
        (∑ y, ω y * (v * freeResolvent p v y x) * φ y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [freeResolvent_symm hp v x y]; ring
    _ = ∑ y, ω y * (matAct L (fun u => freeResolvent p v u x) y +
          v * freeResolvent p v y x) * φ y := by
        rw [hsa, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ y, ω y * (if y = x then (ω y)⁻¹ else 0) * φ y := by
        refine Finset.sum_congr rfl fun y _ => by rw [freeResolvent_eq hp hv y x]
    _ = φ x := by
        rw [Finset.sum_eq_single x]
        · simp [mul_inv_cancel₀ (hp.hω x).ne']
        · intro y _ hyx; simp [hyx]
        · intro hx; exact False.elim (hx (Finset.mem_univ x))

/-- Explicit bootstrap constant `c_V` bounding `|V_y - v|` in Lemma 5.1. -/
def hmPotConst (A₀ lam_max B₀ : ℝ) : ℝ :=
  B₀ + 12 * lam_max + 288 * lam_max ^ 2 * (14 * A₀ + 4 + 7 * A₀)

/-- Explicit bootstrap constant `c_diff` bounding `√v * |G(x,y) - C_v(x,y)|` in Lemma 5.1. -/
def hmDiffConst (A₀ lam_max B₀ c_skel : ℝ) : ℝ :=
  let cV := hmPotConst A₀ lam_max B₀
  let B83 := 8 * (24 * (3 * A₀) ^ ((5 : ℝ) / 3) + 2)
  let B2 := 14 * A₀ + 6
  let RD := 288 * lam_max ^ 2 * (B2 + 7 * A₀)
  let cJC := 96 * lam_max ^ 2 * (918 * A₀ ^ 2 * Real.sqrt A₀) +
             2 * RD * Real.sqrt (7 * A₀)
  let RF := Real.sqrt B2 * Real.sqrt (B83 ^ 3) + Real.sqrt (B83 ^ 3 * B2)
  cJC * Real.sqrt B2 + cV * Real.sqrt (7 * A₀) * Real.sqrt B2 +
    c_skel * RF * Real.sqrt (7 * A₀) * Real.sqrt B2

/-- Explicit threshold `v_*` above which the Section 5 high-mass bootstrap closes. -/
def hmThreshold (A₀ lam_max B₀ c_skel : ℝ) : ℝ :=
  max 4 (max (2 * hmPotConst A₀ lam_max B₀ + 1)
    ((2 * hmDiffConst A₀ lam_max B₀ c_skel + 1) ^ 2))

/-- **Core A Priori Bootstrap Step of Lemma 5.1 (`hm:pair`)**:
Assuming the provisional inequalities `|G - C_v| ≤ 1` and `∫ G(x,y) dy ≤ 1`,
every solution `G` of `SkeletonPairEquation` at mass `v ≥ hmThreshold` satisfies the strictly
stronger bounds `|G(x,y) - C_v(x,y)| ≤ c_diff / √v`, `∫ G(x,y) dy ≤ 2 / v`,
and `∫ G(x,y)^2 dy ≤ (14 A₀ + 6) / √v`. -/
theorem hm_pair_apriori_step
    {ω : Ω → ℝ} {L : Ω → Ω → ℝ} {p : ℝ → Ω → Ω → ℝ} {A₀ : ℝ}
    (hp : MarkovHeatSemigroup ω L p A₀)
    {lam d : Ω → ℝ} {lam_max B₀ c_skel v : ℝ}
    (hlam0 : ∀ x, 0 ≤ lam x) (hlam_max : ∀ x, lam x ≤ lam_max) (hlam_pos : 0 ≤ lam_max)
    (hd_max : ∀ x, |d x| ≤ B₀) (hB₀ : 0 ≤ B₀) (hc_skel : 0 ≤ c_skel)
    (hv : hmThreshold A₀ lam_max B₀ c_skel ≤ v)
    {G : Ω → Ω → ℝ}
    (hskel : SkeletonPairEquation ω L (refBareMass ω (freeResolvent p v) v lam d) lam c_skel G)
    (hprov_sup : ∀ x y, |G x y - freeResolvent p v x y| ≤ 1)
    (hprov_row : ∀ x, ∑ y, ω y * G x y ≤ 1) :
    (∀ x y, |G x y - freeResolvent p v x y| ≤
      hmDiffConst A₀ lam_max B₀ c_skel * (Real.sqrt v)⁻¹) ∧
    (∀ x, ∑ y, ω y * G x y ≤ 2 / v) ∧
    (∀ x, wL2Sq ω (G x) ≤ (14 * A₀ + 6) * (Real.sqrt v)⁻¹) := by
  have hv4 : 4 ≤ v := (le_max_left _ _).trans hv
  have hv1 : 1 ≤ v := by linarith
  have hv0 : 0 < v := by linarith
  have hω0 : ∀ x, 0 ≤ ω x := fun x => (hp.hω x).le
  let C : Ω → Ω → ℝ := freeResolvent p v
  let r : Ω → ℝ := refBareMass ω C v lam d
  obtain ⟨R_rem, hR_nonneg, hR_le, hEq⟩ := hskel.rem_exists
  have hC_nonneg : ∀ y z, 0 ≤ C y z := fun y z => freeResolvent_nonneg hp (v := v) y z
  have hC_symm : ∀ y z, C y z = C z y := fun y z => freeResolvent_symm hp v y z
  have hcub_diff : ∀ y z, |(G y z) ^ 3 - (C y z) ^ 3| ≤ 3 * ((G y z) ^ 2 + (C y z) ^ 2) := by
    intro y z
    have hfac : (G y z) ^ 3 - (C y z) ^ 3 =
        (G y z - C y z) * ((G y z) ^ 2 + G y z * C y z + (C y z) ^ 2) := by ring
    have hpos2 : 0 ≤ (G y z) ^ 2 + G y z * C y z + (C y z) ^ 2 := by
      nlinarith [hskel.nonneg y z, hC_nonneg y z]
    have hle3 : (G y z) ^ 2 + G y z * C y z + (C y z) ^ 2 ≤
        3 * ((G y z) ^ 2 + (C y z) ^ 2) := by
      nlinarith [sq_nonneg (G y z - C y z), sq_nonneg (G y z), sq_nonneg (C y z)]
    rw [hfac, abs_mul, abs_of_nonneg hpos2]
    calc |G y z - C y z| * ((G y z) ^ 2 + G y z * C y z + (C y z) ^ 2)
        ≤ 1 * (3 * ((G y z) ^ 2 + (C y z) ^ 2)) :=
          mul_le_mul (hprov_sup y z) hle3 hpos2 zero_le_one
      _ = 3 * ((G y z) ^ 2 + (C y z) ^ 2) := one_mul _
  -- Step 1: Preliminary row L¹, L² bounds from provisional assumptions
  have hdiff_L1_pre : ∀ x, ∑ y, ω y * |G x y - C x y| ≤ 2 := by
    intro x
    calc ∑ y, ω y * |G x y - C x y|
        ≤ ∑ y, ω y * (G x y + C x y) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hω0 y)
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (hskel.nonneg x y), abs_of_nonneg (hC_nonneg x y)]
      _ = (∑ y, ω y * G x y) + (∑ y, ω y * C x y) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 1 + 1 / v := add_le_add (hprov_row x) (freeResolvent_row_sum hp hv0 x).le
      _ ≤ 2 := by have : 1 / v ≤ 1 := div_le_one_of_le₀ hv1 hv0.le; linarith
  have hC_L2_unif : ∀ x, wL2Sq ω (C x) ≤ 7 * A₀ := by
    intro x
    refine (freeResolvent_row_L2 hp hv1 x).trans ?_
    have : (Real.sqrt v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hv1)
    nlinarith [hp.hA₀]
  have hG_L2_pre : ∀ x, wL2Sq ω (G x) ≤ 14 * A₀ + 4 := by
    intro x
    calc wL2Sq ω (G x)
        ≤ ∑ y, ω y * (2 * (C x y) ^ 2 + 2 * |G x y - C x y| ^ 2) := by
          unfold wL2Sq
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hω0 y)
          rw [sq_abs]
          nlinarith [sq_nonneg (C x y - (G x y - C x y))]
      _ ≤ 2 * wL2Sq ω (C x) + 2 * ∑ y, ω y * |G x y - C x y| := by
          have : (∑ y, ω y * (2 * (C x y) ^ 2 + 2 * |G x y - C x y| ^ 2)) =
              2 * wL2Sq ω (C x) + 2 * ∑ y, ω y * |G x y - C x y| ^ 2 := by
            unfold wL2Sq; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [this]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hω0 y)
          have hs1 := hprov_sup x y
          nlinarith [abs_nonneg (G x y - C x y)]
      _ ≤ 2 * (7 * A₀) + 2 * 2 := by linarith [hC_L2_unif x, hdiff_L1_pre x]
      _ = 14 * A₀ + 4 := by ring
  -- Step 2: Effective potential bound |V_y - v| ≤ c_V
  let cV := hmPotConst A₀ lam_max B₀
  have hcV_nonneg : 0 ≤ cV := by
    dsimp [cV, hmPotConst]; nlinarith [hp.hA₀]
  have hV_diff : ∀ y, |skelPotential ω r lam G y - v| ≤ cV := by
    intro y
    have hid : skelPotential ω r lam G y - v =
        d y + 12 * lam y * (G y y - C y y) -
        96 * lam y * ∑ z, ω z * lam z * ((G y z) ^ 3 - (C y z) ^ 3) := by
      unfold skelPotential; dsimp [r, refBareMass]
      have hsub_sum : (∑ z, ω z * lam z * (C y z) ^ 3) - (∑ z, ω z * lam z * (G y z) ^ 3) =
          - ∑ z, ω z * lam z * ((G y z) ^ 3 - (C y z) ^ 3) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      linarith [congrArg (fun u => 96 * lam y * u) hsub_sum]
    rw [hid]
    have h1 : |d y| ≤ B₀ := hd_max y
    have h2 : |12 * lam y * (G y y - C y y)| ≤ 12 * lam_max := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hlam0 y)]
      calc 12 * lam y * |G y y - C y y|
          ≤ 12 * lam_max * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max y) (by norm_num))
              (hprov_sup y y) (abs_nonneg _) (by positivity)
        _ = 12 * lam_max := mul_one _
    have h3 : |96 * lam y * ∑ z, ω z * lam z * ((G y z) ^ 3 - (C y z) ^ 3)| ≤
        288 * lam_max ^ 2 * (14 * A₀ + 4 + 7 * A₀) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hlam0 y)]
      have hsum_abs : |∑ z, ω z * lam z * ((G y z) ^ 3 - (C y z) ^ 3)| ≤
          3 * lam_max * (wL2Sq ω (G y) + wL2Sq ω (C y)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ z, |ω z * lam z * ((G y z) ^ 3 - (C y z) ^ 3)|
            ≤ ∑ z, ω z * lam_max * (3 * ((G y z) ^ 2 + (C y z) ^ 2)) := by
              refine Finset.sum_le_sum fun z _ => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (hω0 z), abs_of_nonneg (hlam0 z)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max z) (hω0 z))
                (hcub_diff y z) (abs_nonneg _) (mul_nonneg (hω0 z) hlam_pos)
          _ = 3 * lam_max * (wL2Sq ω (G y) + wL2Sq ω (C y)) := by
              unfold wL2Sq; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => by ring
      calc 96 * lam y * |∑ z, ω z * lam z * ((G y z) ^ 3 - (C y z) ^ 3)|
          ≤ (96 * lam_max) * (3 * lam_max * (wL2Sq ω (G y) + wL2Sq ω (C y))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max y) (by norm_num))
              hsum_abs (abs_nonneg _) (by positivity)
        _ ≤ (96 * lam_max) * (3 * lam_max * (14 * A₀ + 4 + 7 * A₀)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [hG_L2_pre y, hC_L2_unif y]
        _ = 288 * lam_max ^ 2 * (14 * A₀ + 4 + 7 * A₀) := by ring
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    dsimp [cV, hmPotConst]; linarith
  -- Step 3: Maximum-principle upgrade of the row sum: ∀ x, ∑ y, ω y * G x y ≤ 2 / v
  have hv_cV : 2 * cV < v := by
    have : 2 * cV + 1 ≤ v := ((le_max_left _ _).trans (le_max_right _ _)).trans hv
    linarith
  have hrow_improved : ∀ x, ∑ y, ω y * G x y ≤ 2 / v := by
    by_cases hne : Nonempty Ω
    · let g : Ω → ℝ := fun y => ∑ w, ω w * G y w
      obtain ⟨y₀, _, hy₀_max⟩ := Finset.exists_max_image Finset.univ g
        (Finset.univ_nonempty_iff.mpr hne)
      have hmax : ∀ z, g z ≤ g y₀ := fun z => hy₀_max z (Finset.mem_univ z)
      have hg0 : 0 ≤ g y₀ :=
        Finset.sum_nonneg fun w _ => mul_nonneg (hω0 w) (hskel.nonneg y₀ w)
      have hsum_eq : matAct L g y₀ + skelPotential ω r lam G y₀ * g y₀ -
          skelJumpOp ω lam G g y₀ = 1 - ∑ w, ω w * R_rem y₀ w := by
        have h1 : (∑ w, ω w * (matAct L (fun u => G u w) y₀ +
            skelPotential ω r lam G y₀ * G y₀ w -
            skelJumpOp ω lam G (fun u => G u w) y₀)) =
            ∑ w, ω w * ((if y₀ = w then (ω y₀)⁻¹ else 0) - R_rem y₀ w) :=
          Finset.sum_congr rfl fun w _ => by rw [hEq y₀ w]
        have hrhs : (∑ w, ω w * ((if y₀ = w then (ω y₀)⁻¹ else 0) - R_rem y₀ w)) =
            1 - ∑ w, ω w * R_rem y₀ w := by
          have : (∑ w, ω w * ((if y₀ = w then (ω y₀)⁻¹ else 0) - R_rem y₀ w)) =
              (∑ w, ω w * (if y₀ = w then (ω y₀)⁻¹ else 0)) - ∑ w, ω w * R_rem y₀ w := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ => by ring
          rw [this]; congr 1
          rw [Finset.sum_eq_single y₀]
          · simp [mul_inv_cancel₀ (hp.hω y₀).ne']
          · intro w _ hwy; simp [Ne.symm hwy]
          · intro hy; exact False.elim (hy (Finset.mem_univ y₀))
        have hlhs : (∑ w, ω w * (matAct L (fun u => G u w) y₀ +
            skelPotential ω r lam G y₀ * G y₀ w -
            skelJumpOp ω lam G (fun u => G u w) y₀)) =
            matAct L g y₀ + skelPotential ω r lam G y₀ * g y₀ - skelJumpOp ω lam G g y₀ := by
          have ha : (∑ w, ω w * matAct L (fun u => G u w) y₀) = matAct L g y₀ := by
            unfold matAct; dsimp [g]; simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
          have hb : (∑ w, ω w * (skelPotential ω r lam G y₀ * G y₀ w)) =
              skelPotential ω r lam G y₀ * g y₀ := by
            dsimp [g]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => by ring
          have hc : (∑ w, ω w * skelJumpOp ω lam G (fun u => G u w) y₀) =
              skelJumpOp ω lam G g y₀ := by
            unfold skelJumpOp; dsimp [g]
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => by ring
          have hsplit : (∑ w, ω w * (matAct L (fun u => G u w) y₀ +
              skelPotential ω r lam G y₀ * G y₀ w -
              skelJumpOp ω lam G (fun u => G u w) y₀)) =
              (∑ w, ω w * matAct L (fun u => G u w) y₀) +
              (∑ w, ω w * (skelPotential ω r lam G y₀ * G y₀ w)) -
              (∑ w, ω w * skelJumpOp ω lam G (fun u => G u w) y₀) := by
            simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun w _ => by ring
          rw [hsplit, ha, hb, hc]
        rw [← hlhs, h1, hrhs]
      have hLg_pos : 0 ≤ matAct L g y₀ := hp.hL.nonneg_at_max g hmax
      have hJg_nonpos : skelJumpOp ω lam G g y₀ ≤ 0 := by
        unfold skelJumpOp
        refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hlam0 y₀)) ?_
        refine Finset.sum_nonpos fun z _ => ?_
        refine mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (hω0 z) (hlam0 z)) (pow_nonneg (hskel.nonneg y₀ z) 3)) ?_
        linarith [hmax z]
      have hR_sum_pos : 0 ≤ ∑ w, ω w * R_rem y₀ w :=
        Finset.sum_nonneg fun w _ => mul_nonneg (hω0 w) (hR_nonneg y₀ w)
      have hV_lb : v - cV ≤ skelPotential ω r lam G y₀ := by
        have := (abs_le.mp (hV_diff y₀)).1; linarith
      have hineq : (v - cV) * g y₀ ≤ 1 := by
        have h1 : skelPotential ω r lam G y₀ * g y₀ ≤ 1 := by linarith
        nlinarith
      have hgy0 : g y₀ ≤ 2 / v := by
        have : (v / 2) * g y₀ ≤ 1 := by nlinarith
        rw [le_div_iff₀' hv0]
        linarith
      exact fun x => (hmax x).trans hgy0
    · intro x; exact False.elim (hne ⟨x⟩)
  -- Step 4: Sharp L² row bound wL2Sq ω (G x) ≤ (14 A₀ + 6) / √v
  let B2 := 14 * A₀ + 6
  have hB2_pos : 0 < B2 := by dsimp [B2]; linarith [hp.hA₀]
  have hG_C_L2 : ∀ x, wL2Sq ω (fun y => G x y - C x y) ≤ 3 / v := by
    intro x
    calc wL2Sq ω (fun y => G x y - C x y)
        = ∑ y, ω y * |G x y - C x y| ^ 2 := by
          unfold wL2Sq; refine Finset.sum_congr rfl fun y _ => by dsimp; rw [sq_abs]
      _ ≤ ∑ y, ω y * |G x y - C x y| := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hω0 y)
          have hs := hprov_sup x y
          nlinarith [abs_nonneg (G x y - C x y)]
      _ ≤ ∑ y, ω y * (G x y + C x y) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hω0 y)
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (hskel.nonneg x y), abs_of_nonneg (hC_nonneg x y)]
      _ = (∑ y, ω y * G x y) + (∑ y, ω y * C x y) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 2 / v + 1 / v := add_le_add (hrow_improved x) (freeResolvent_row_sum hp hv0 x).le
      _ = 3 / v := by ring
  have hG_L2_sharp : ∀ x, wL2Sq ω (G x) ≤ B2 * (Real.sqrt v)⁻¹ := by
    intro x
    have h1v : 1 / v ≤ (Real.sqrt v)⁻¹ := by
      have hv_eq : v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv0.le).symm
      have hsq1 : 1 ≤ Real.sqrt v := Real.one_le_sqrt.mpr hv1
      calc 1 / v = (Real.sqrt v)⁻¹ * (Real.sqrt v)⁻¹ := by
            nth_rw 1 [hv_eq]; rw [one_div, mul_inv]
        _ ≤ 1 * (Real.sqrt v)⁻¹ :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hsq1)
              (inv_nonneg.mpr (Real.sqrt_nonneg v))
        _ = (Real.sqrt v)⁻¹ := one_mul _
    calc wL2Sq ω (G x)
        ≤ ∑ y, ω y * (2 * (C x y) ^ 2 + 2 * (G x y - C x y) ^ 2) := by
          unfold wL2Sq
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hω0 y)
          nlinarith [sq_nonneg (C x y - (G x y - C x y))]
      _ = 2 * wL2Sq ω (C x) + 2 * wL2Sq ω (fun y => G x y - C x y) := by
          unfold wL2Sq; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 2 * (7 * A₀ * (Real.sqrt v)⁻¹) + 2 * (3 * (1 / v)) := by
          have h1 := hG_C_L2 x
          have h2 : wL2Sq ω (C x) ≤ 7 * A₀ * (Real.sqrt v)⁻¹ := freeResolvent_row_L2 hp hv1 x
          have h3 : 2 * (3 * (1 / v)) = 2 * (3 / v) := by ring
          rw [h3]; linarith
      _ ≤ 2 * (7 * A₀ * (Real.sqrt v)⁻¹) + 6 * (Real.sqrt v)⁻¹ := by linarith
      _ = B2 * (Real.sqrt v)⁻¹ := by dsimp [B2]; ring
  have hG_L2_unif : ∀ x, wL2Sq ω (G x) ≤ B2 := by
    intro x
    refine (hG_L2_sharp x).trans ?_
    have : (Real.sqrt v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hv1)
    nlinarith
  have hwL2_C : ∀ x, wL2 ω (C x) ≤ Real.sqrt (7 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by
    intro x
    unfold wL2
    calc Real.sqrt (wL2Sq ω (C x))
        ≤ Real.sqrt (7 * A₀ * (Real.sqrt v)⁻¹) :=
          Real.sqrt_le_sqrt (freeResolvent_row_L2 hp hv1 x)
      _ = Real.sqrt (7 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) :=
          Real.sqrt_mul (by linarith [hp.hA₀]) _
  have hwL2_G : ∀ x, wL2 ω (G x) ≤ Real.sqrt B2 * Real.sqrt ((Real.sqrt v)⁻¹) := by
    intro x
    unfold wL2
    calc Real.sqrt (wL2Sq ω (G x))
        ≤ Real.sqrt (B2 * (Real.sqrt v)⁻¹) := Real.sqrt_le_sqrt (hG_L2_sharp x)
      _ = Real.sqrt B2 * Real.sqrt ((Real.sqrt v)⁻¹) := Real.sqrt_mul hB2_pos.le _
  -- Step 5: Row & column bounds for skelFKernel ω G via Young + Hölder + Schur
  let B83 := 8 * (24 * (3 * A₀) ^ ((5 : ℝ) / 3) + 2)
  have hB83_pos : 0 < B83 := by
    dsimp [B83]
    have : 0 < (3 * A₀) ^ ((5 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith [hp.hA₀]) _
    linarith
  let H : Ω → Ω → ℝ := fun y z => (G y z) ^ 2
  have hH_nonneg : ∀ y z, 0 ≤ H y z := fun y z => sq_nonneg _
  have hH_symm : ∀ y z, H y z = H z y := fun y z => by dsimp [H]; rw [hskel.symm y z]
  have hH_row : ∀ y, ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3) ≤ B83 := by
    intro y
    have hpt : ∀ z, (H y z) ^ ((4 : ℝ) / 3) ≤
        8 * ((C y z) ^ ((8 : ℝ) / 3) + |G y z - C y z|) := by
      intro z
      have hH43 : (H y z) ^ ((4 : ℝ) / 3) = (G y z) ^ ((8 : ℝ) / 3) := by
        dsimp [H]
        rw [← Real.rpow_natCast (G y z) 2, ← Real.rpow_mul (hskel.nonneg y z)]
        norm_num
      rw [hH43]
      have hle_sum : G y z ≤ C y z + |G y z - C y z| := by
        have := le_abs_self (G y z - C y z); linarith
      have h2_83 : (2 : ℝ) ^ ((8 : ℝ) / 3) ≤ 8 := by
        have h3 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [h3]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      have hb_pow : |G y z - C y z| ^ ((8 : ℝ) / 3) ≤ |G y z - C y z| := by
        rcases eq_or_lt_of_le (abs_nonneg (G y z - C y z)) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by norm_num)]
        · calc |G y z - C y z| ^ ((8 : ℝ) / 3)
              ≤ |G y z - C y z| ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hpos (hprov_sup y z) (by norm_num)
            _ = |G y z - C y z| := Real.rpow_one _
      by_cases hab : C y z ≤ |G y z - C y z|
      · have hG2 : G y z ≤ 2 * |G y z - C y z| := by linarith
        calc (G y z) ^ ((8 : ℝ) / 3)
            ≤ (2 * |G y z - C y z|) ^ ((8 : ℝ) / 3) :=
              Real.rpow_le_rpow (hskel.nonneg y z) hG2 (by norm_num)
          _ = (2 : ℝ) ^ ((8 : ℝ) / 3) * |G y z - C y z| ^ ((8 : ℝ) / 3) :=
              Real.mul_rpow zero_le_two (abs_nonneg _)
          _ ≤ 8 * |G y z - C y z| :=
              mul_le_mul h2_83 hb_pow (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)
          _ ≤ 8 * ((C y z) ^ ((8 : ℝ) / 3) + |G y z - C y z|) := by
              have : 0 ≤ (C y z) ^ ((8 : ℝ) / 3) :=
                Real.rpow_nonneg (hC_nonneg y z) _
              linarith
      · have hab' : |G y z - C y z| ≤ C y z := (lt_of_not_ge hab).le
        have hG2 : G y z ≤ 2 * C y z := by linarith
        calc (G y z) ^ ((8 : ℝ) / 3)
            ≤ (2 * C y z) ^ ((8 : ℝ) / 3) :=
              Real.rpow_le_rpow (hskel.nonneg y z) hG2 (by norm_num)
          _ = (2 : ℝ) ^ ((8 : ℝ) / 3) * (C y z) ^ ((8 : ℝ) / 3) :=
              Real.mul_rpow zero_le_two (hC_nonneg y z)
          _ ≤ 8 * (C y z) ^ ((8 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right h2_83
                (Real.rpow_nonneg (hC_nonneg y z) _)
          _ ≤ 8 * ((C y z) ^ ((8 : ℝ) / 3) + |G y z - C y z|) := by
              nlinarith [abs_nonneg (G y z - C y z)]
    calc ∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3)
        ≤ ∑ z, ω z * (8 * ((C y z) ^ ((8 : ℝ) / 3) + |G y z - C y z|)) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hω0 z)
      _ = 8 * ((∑ z, ω z * (C y z) ^ ((8 : ℝ) / 3)) + (∑ z, ω z * |G y z - C y z|)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
      _ ≤ 8 * (24 * (3 * A₀) ^ ((5 : ℝ) / 3) + 2) := by
          linarith [freeResolvent_row_L8_3 hp hv1 y, hdiff_L1_pre y]
  have hH_col : ∀ z, ∑ y, ω y * (H y z) ^ ((4 : ℝ) / 3) ≤ B83 := by
    intro z
    calc ∑ y, ω y * (H y z) ^ ((4 : ℝ) / 3)
        = ∑ y, ω y * (H z y) ^ ((4 : ℝ) / 3) :=
          Finset.sum_congr rfl fun y _ => by rw [hH_symm y z]
      _ ≤ B83 := hH_row z
  have hG_col2 : ∀ z, ∑ y, ω y * (G y z) ^ 2 ≤ B2 := by
    intro z
    calc ∑ y, ω y * (G y z) ^ 2
        = wL2Sq ω (G z) := Finset.sum_congr rfl fun y _ => by rw [hskel.symm y z]
      _ ≤ B2 := hG_L2_unif z
  let RF := Real.sqrt B2 * Real.sqrt (B83 ^ 3) + Real.sqrt (B83 ^ 3 * B2)
  have hRF_nonneg : 0 ≤ RF := by positivity
  have hF_nonneg : ∀ y z, 0 ≤ skelFKernel ω G y z := by
    intro y z; unfold skelFKernel
    refine add_nonneg (mul_nonneg (hskel.nonneg y z) ?_) (mul_nonneg (sq_nonneg _) ?_)
    · exact Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hω0 u) (sq_nonneg _)) (sq_nonneg _)
    · exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (mul_nonneg (hω0 u) (hskel.nonneg y u)) (sq_nonneg _)
  have hF1_bound : ∀ y, (∑ z, ω z * (G y z * ∑ u, ω u * (G y u) ^ 2 * (G u z) ^ 2)) ≤
      Real.sqrt B2 * Real.sqrt (B83 ^ 3) := by
    intro y
    have heq : (∑ z, ω z * (G y z * ∑ u, ω u * (G y u) ^ 2 * (G u z) ^ 2)) =
        wInner ω (G y) (kAct ω H (H y)) := by
      unfold wInner kAct
      refine Finset.sum_congr rfl fun z _ => ?_
      have : (∑ u, ω u * (G y u) ^ 2 * (G u z) ^ 2) = ∑ u, ω u * H z u * H y u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp [H]; rw [hskel.symm u z]; ring
      rw [this]; ring
    rw [heq]
    have hcs : wInner ω (G y) (kAct ω H (H y)) ≤ wL2 ω (G y) * wL2 ω (kAct ω H (H y)) :=
      (le_abs_self _).trans (abs_wInner_le hω0 _ _)
    have hyoung := young_L43_to_L2 hω0 hH_nonneg hB83_pos.le hH_row hH_col (hH_nonneg y)
    have hL2_HH : wL2 ω (kAct ω H (H y)) ≤ Real.sqrt (B83 ^ 3) := by
      have h1 : (wL2Sq ω (kAct ω H (H y))) ^ 2 ≤ (B83 ^ 3) ^ 2 := by
        calc (wL2Sq ω (kAct ω H (H y))) ^ 2
            ≤ B83 ^ 3 * (∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3)) ^ 3 := hyoung
          _ ≤ B83 ^ 3 * B83 ^ 3 := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB83_pos.le 3)
              exact pow_le_pow_left₀
                (Finset.sum_nonneg fun z _ =>
                  mul_nonneg (hω0 z) (Real.rpow_nonneg (hH_nonneg y z) _))
                (hH_row y) 3
          _ = (B83 ^ 3) ^ 2 := by ring
      have h2 : wL2Sq ω (kAct ω H (H y)) ≤ B83 ^ 3 := by
        rw [← Real.sqrt_sq (wL2Sq_nonneg hω0 _), ← Real.sqrt_sq (pow_nonneg hB83_pos.le 3)]
        exact Real.sqrt_le_sqrt h1
      exact Real.sqrt_le_sqrt h2
    calc wInner ω (G y) (kAct ω H (H y))
        ≤ wL2 ω (G y) * wL2 ω (kAct ω H (H y)) := hcs
      _ ≤ Real.sqrt B2 * Real.sqrt (B83 ^ 3) :=
          mul_le_mul (Real.sqrt_le_sqrt (hG_L2_unif y)) hL2_HH
            (wL2_nonneg _ _) (Real.sqrt_nonneg _)
  have hF_row : ∀ y, ∑ z, ω z * skelFKernel ω G y z ≤ RF := by
    intro y
    have hsplit : (∑ z, ω z * skelFKernel ω G y z) =
        (∑ z, ω z * (G y z * ∑ u, ω u * (G y u) ^ 2 * (G u z) ^ 2)) +
        (∑ z, ω z * H y z * kAct ω H (G y) z) := by
      unfold skelFKernel kAct
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have : (∑ u, ω u * G y u * (G u z) ^ 2) = ∑ u, ω u * H z u * G y u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp [H]; rw [hskel.symm u z]; ring
      rw [this]; dsimp [H]; ring
    rw [hsplit]
    refine add_le_add (hF1_bound y) ?_
    have hhold := wHolder_43_4 hω0 (hH_nonneg y) (b := kAct ω H (G y))
    have hyoung := young_L2_to_L4 hω0 hH_nonneg hB83_pos.le hH_row hH_col (G y)
    have h4 : (∑ z, ω z * H y z * kAct ω H (G y) z) ^ 4 ≤ (B83 ^ 3 * B2) ^ 2 := by
      calc (∑ z, ω z * H y z * kAct ω H (G y) z) ^ 4
          ≤ (∑ z, ω z * (H y z) ^ ((4 : ℝ) / 3)) ^ 3 * (∑ z, ω z * (kAct ω H (G y) z) ^ 4) := hhold
        _ ≤ B83 ^ 3 * (B83 ^ 3 * (wL2Sq ω (G y)) ^ 2) := by
            refine mul_le_mul ?_ hyoung (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (hω0 _) (by positivity)) (pow_nonneg hB83_pos.le 3)
            exact pow_le_pow_left₀
              (Finset.sum_nonneg fun z _ =>
                mul_nonneg (hω0 z) (Real.rpow_nonneg (hH_nonneg y z) _))
              (hH_row y) 3
        _ ≤ B83 ^ 3 * (B83 ^ 3 * B2 ^ 2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB83_pos.le 3))
              (pow_nonneg hB83_pos.le 3)
            exact pow_le_pow_left₀ (wL2Sq_nonneg hω0 _) (hG_L2_unif y) 2
        _ = (B83 ^ 3 * B2) ^ 2 := by ring
    have hS0 : 0 ≤ ∑ z, ω z * H y z * kAct ω H (G y) z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hω0 z) (hH_nonneg y z))
        (Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hω0 u) (hH_nonneg z u)) (hskel.nonneg y u))
    have h2 : (∑ z, ω z * H y z * kAct ω H (G y) z) ^ 2 ≤ B83 ^ 3 * B2 := by
      rw [← Real.sqrt_sq (sq_nonneg _), ← Real.sqrt_sq (mul_nonneg (pow_nonneg hB83_pos.le 3) hB2_pos.le)]
      exact Real.sqrt_le_sqrt (by convert h4 using 1; ring)
    rw [← Real.sqrt_sq hS0]
    exact Real.sqrt_le_sqrt h2
  have hF_col : ∀ z, ∑ y, ω y * skelFKernel ω G y z ≤ RF := by
    intro z
    have hsplit : (∑ y, ω y * skelFKernel ω G y z) =
        (∑ y, ω y * (G z y * ∑ u, ω u * (G z u) ^ 2 * (G u y) ^ 2)) +
        (∑ y, ω y * H z y * kAct ω G (H z) y) := by
      unfold skelFKernel kAct
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : G y z * (∑ u, ω u * (G y u) ^ 2 * (G u z) ^ 2) =
          G z y * (∑ u, ω u * (G z u) ^ 2 * (G u y) ^ 2) := by
        rw [hskel.symm y z]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        rw [hskel.symm u z, hskel.symm y u]; ring
      have h2 : (G y z) ^ 2 * (∑ u, ω u * G y u * (G u z) ^ 2) =
          H z y * (∑ u, ω u * G y u * H z u) := by
        dsimp [H]; rw [hskel.symm y z]
        congr 1; refine Finset.sum_congr rfl fun u _ => by rw [hskel.symm u z]
      rw [h1, h2]; ring
    rw [hsplit]
    refine add_le_add (hF1_bound z) ?_
    have hhold := wHolder_43_4 hω0 (hH_nonneg z) (b := kAct ω G (H z))
    have hyoung := young_L43_to_L4 hω0 hB2_pos.le hG_L2_unif hG_col2 (hH_nonneg z)
    have h4 : (∑ y, ω y * H z y * kAct ω G (H z) y) ^ 4 ≤ (B83 ^ 3 * B2) ^ 2 := by
      calc (∑ y, ω y * H z y * kAct ω G (H z) y) ^ 4
          ≤ (∑ y, ω y * (H z y) ^ ((4 : ℝ) / 3)) ^ 3 * (∑ y, ω y * (kAct ω G (H z) y) ^ 4) := hhold
        _ ≤ B83 ^ 3 * (B2 ^ 2 * (∑ u, ω u * (H z u) ^ ((4 : ℝ) / 3)) ^ 3) := by
            refine mul_le_mul ?_ hyoung (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (hω0 _) (by positivity)) (pow_nonneg hB83_pos.le 3)
            exact pow_le_pow_left₀
              (Finset.sum_nonneg fun y _ =>
                mul_nonneg (hω0 y) (Real.rpow_nonneg (hH_nonneg z y) _))
              (hH_row z) 3
        _ ≤ B83 ^ 3 * (B2 ^ 2 * B83 ^ 3) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg B2))
              (pow_nonneg hB83_pos.le 3)
            exact pow_le_pow_left₀
              (Finset.sum_nonneg fun u _ =>
                mul_nonneg (hω0 u) (Real.rpow_nonneg (hH_nonneg z u) _))
              (hH_row z) 3
        _ = (B83 ^ 3 * B2) ^ 2 := by ring
    have hS0 : 0 ≤ ∑ y, ω y * H z y * kAct ω G (H z) y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hω0 y) (hH_nonneg z y))
        (Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg (hω0 u) (hskel.nonneg y u)) (hH_nonneg z u))
    have h2 : (∑ y, ω y * H z y * kAct ω G (H z) y) ^ 2 ≤ B83 ^ 3 * B2 := by
      rw [← Real.sqrt_sq (sq_nonneg _), ← Real.sqrt_sq (mul_nonneg (pow_nonneg hB83_pos.le 3) hB2_pos.le)]
      exact Real.sqrt_le_sqrt (by convert h4 using 1; ring)
    rw [← Real.sqrt_sq hS0]
    exact Real.sqrt_le_sqrt h2
  -- Step 6: Bound ‖J C_x‖₂ ≤ cJC * √((√v)⁻¹)
  let RD := 288 * lam_max ^ 2 * (B2 + 7 * A₀)
  have hRD_nonneg : 0 ≤ RD := by
    have hA0 : 0 < A₀ := hp.hA₀
    dsimp [RD, B2]; positivity
  let cJC := 96 * lam_max ^ 2 * (918 * A₀ ^ 2 * Real.sqrt A₀) + 2 * RD * Real.sqrt (7 * A₀)
  have hJC_L2 : ∀ x, wL2 ω (skelJumpOp ω lam G (C x)) ≤ cJC * Real.sqrt ((Real.sqrt v)⁻¹) := by
    intro x
    let J0 : Ω → ℝ := fun y => 96 * lam y * ∑ z, ω z * lam z * (C y z) ^ 3 * (C x z - C x y)
    let J1 : Ω → ℝ := fun y =>
      96 * lam y * ∑ z, ω z * lam z * ((G y z) ^ 3 - (C y z) ^ 3) * (C x z - C x y)
    have hJ_split : skelJumpOp ω lam G (C x) = fun y => J0 y + J1 y := by
      ext y; dsimp [skelJumpOp, J0, J1]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun z _ => by ring
    rw [hJ_split]
    -- Bound wL2 ω J0 via hm_jump_bound
    have hJ0_le : wL2 ω J0 ≤
        96 * lam_max ^ 2 * (918 * A₀ ^ 2 * Real.sqrt A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by
      have hpt : ∀ y, |J0 y| ≤
          96 * lam_max ^ 2 * ∑ z, ω z * (C y z) ^ 3 * |C x z - C x y| := by
        intro y
        dsimp [J0]
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hlam0 y)]
        calc 96 * lam y * |∑ z, ω z * lam z * (C y z) ^ 3 * (C x z - C x y)|
            ≤ 96 * lam_max * ∑ z, |ω z * lam z * (C y z) ^ 3 * (C x z - C x y)| :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hlam_max y) (by norm_num))
                (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
          _ ≤ 96 * lam_max * ∑ z, ω z * lam_max * (C y z) ^ 3 * |C x z - C x y| := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hω0 z), abs_of_nonneg (hlam0 z),
                abs_of_nonneg (pow_nonneg (hC_nonneg y z) 3)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlam_max z) (hω0 z))
                  (pow_nonneg (hC_nonneg y z) 3)) (abs_nonneg _)
          _ = 96 * lam_max ^ 2 * ∑ z, ω z * (C y z) ^ 3 * |C x z - C x y| := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by ring
      calc wL2 ω J0
          ≤ wL2 ω (fun y => 96 * lam_max ^ 2 * ∑ z, ω z * (C y z) ^ 3 * |C x z - C x y|) :=
            wL2_mono hω0 hpt
        _ = 96 * lam_max ^ 2 * wL2 ω (fun y => ∑ z, ω z * (C y z) ^ 3 * |C x z - C x y|) := by
            unfold wL2 wL2Sq
            have : (∑ y, ω y * (96 * lam_max ^ 2 * ∑ z, ω z * (C y z) ^ 3 * |C x z - C x y|) ^ 2) =
                (96 * lam_max ^ 2) ^ 2 *
                  ∑ y, ω y * (∑ z, ω z * (C y z) ^ 3 * |C x z - C x y|) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
            rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ ≤ 96 * lam_max ^ 2 * ((918 * A₀ ^ 2 * Real.sqrt A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) :=
            mul_le_mul_of_nonneg_left (hm_jump_bound hp hv1 x) (by positivity)
        _ = 96 * lam_max ^ 2 * (918 * A₀ ^ 2 * Real.sqrt A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by
            ring
    -- Bound wL2 ω J1 via Schur on D_ker
    let D_ker : Ω → Ω → ℝ := fun y z => 96 * lam y * lam z * |(G y z) ^ 3 - (C y z) ^ 3|
    have hD_nonneg : ∀ y z, 0 ≤ D_ker y z := fun y z =>
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hlam0 y)) (hlam0 z)) (abs_nonneg _)
    have hD_symm : ∀ y z, D_ker y z = D_ker z y := fun y z => by
      dsimp [D_ker]; rw [hskel.symm y z, hC_symm y z]; ring
    have hD_row : ∀ y, ∑ z, ω z * D_ker y z ≤ RD := by
      intro y
      calc ∑ z, ω z * D_ker y z
          ≤ ∑ z, ω z * (96 * lam_max ^ 2 * (3 * ((G y z) ^ 2 + (C y z) ^ 2))) := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hω0 z)
            dsimp [D_ker]
            have hll : 96 * lam y * lam z ≤ 96 * lam_max ^ 2 := by
              have : lam y * lam z ≤ lam_max * lam_max :=
                mul_le_mul (hlam_max y) (hlam_max z) (hlam0 z) hlam_pos
              nlinarith
            exact mul_le_mul hll (hcub_diff y z) (abs_nonneg _) (by positivity)
        _ = 288 * lam_max ^ 2 * (wL2Sq ω (G y) + wL2Sq ω (C y)) := by
            unfold wL2Sq; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => by ring
        _ ≤ RD := by
            dsimp [RD]
            exact mul_le_mul_of_nonneg_left (add_le_add (hG_L2_unif y) (hC_L2_unif y))
              (by positivity)
    have hD_col : ∀ z, ∑ y, ω y * D_ker y z ≤ RD := by
      intro z
      calc ∑ y, ω y * D_ker y z = ∑ y, ω y * D_ker z y :=
            Finset.sum_congr rfl fun y _ => by rw [hD_symm y z]
        _ ≤ RD := hD_row z
    have hJ1_pt : ∀ y, |J1 y| ≤ kAct ω D_ker (C x) y + RD * C x y := by
      intro y
      dsimp [J1, kAct]
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hlam0 y)]
      calc 96 * lam y * |∑ z, ω z * lam z * ((G y z) ^ 3 - (C y z) ^ 3) * (C x z - C x y)|
          ≤ 96 * lam y * ∑ z, |ω z * lam z * ((G y z) ^ 3 - (C y z) ^ 3) * (C x z - C x y)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (mul_nonneg (by norm_num) (hlam0 y))
        _ ≤ ∑ z, ω z * D_ker y z * (C x z + C x y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun z _ => ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hω0 z), abs_of_nonneg (hlam0 z)]
            have hsub : |C x z - C x y| ≤ C x z + C x y := by
              refine (abs_sub _ _).trans ?_
              rw [abs_of_nonneg (hC_nonneg x z), abs_of_nonneg (hC_nonneg x y)]
            have hposD : 0 ≤ 96 * lam y * (ω z * lam z * |(G y z) ^ 3 - (C y z) ^ 3|) :=
              mul_nonneg (mul_nonneg (by norm_num) (hlam0 y))
                (mul_nonneg (mul_nonneg (hω0 z) (hlam0 z)) (abs_nonneg _))
            calc 96 * lam y * (ω z * lam z * |(G y z) ^ 3 - (C y z) ^ 3| * |C x z - C x y|)
                = (96 * lam y * (ω z * lam z * |(G y z) ^ 3 - (C y z) ^ 3|)) * |C x z - C x y| := by
                  ring
              _ ≤ (96 * lam y * (ω z * lam z * |(G y z) ^ 3 - (C y z) ^ 3|)) * (C x z + C x y) :=
                  mul_le_mul_of_nonneg_left hsub hposD
              _ = ω z * D_ker y z * (C x z + C x y) := by dsimp [D_ker]; ring
        _ = (∑ z, ω z * D_ker y z * C x z) + (∑ z, ω z * D_ker y z) * C x y := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun z _ => by ring
        _ ≤ (∑ z, ω z * D_ker y z * C x z) + RD * C x y :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (hD_row y) (hC_nonneg x y))
    have hJ1_le : wL2 ω J1 ≤ 2 * RD * Real.sqrt (7 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by
      have hsch := schur_L2_le hω0 hD_nonneg hRD_nonneg hRD_nonneg hD_row hD_col (C x)
      rw [Real.sqrt_mul_self hRD_nonneg] at hsch
      have hscale : wL2 ω (fun y => RD * C x y) = RD * wL2 ω (C x) := by
        unfold wL2 wL2Sq
        have : (∑ y, ω y * (RD * C x y) ^ 2) = RD ^ 2 * ∑ y, ω y * (C x y) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hRD_nonneg]
      calc wL2 ω J1
          ≤ wL2 ω (fun y => kAct ω D_ker (C x) y + RD * C x y) := wL2_mono hω0 hJ1_pt
        _ ≤ wL2 ω (kAct ω D_ker (C x)) + wL2 ω (fun y => RD * C x y) := wL2_add_le hω0 _ _
        _ ≤ RD * wL2 ω (C x) + RD * wL2 ω (C x) := by rw [hscale]; linarith
        _ = 2 * RD * wL2 ω (C x) := by ring
        _ ≤ 2 * RD * (Real.sqrt (7 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) :=
            mul_le_mul_of_nonneg_left (hwL2_C x) (by positivity)
        _ = 2 * RD * Real.sqrt (7 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹) := by ring
    calc wL2 ω (fun y => J0 y + J1 y)
        ≤ wL2 ω J0 + wL2 ω J1 := wL2_add_le hω0 J0 J1
      _ ≤ cJC * Real.sqrt ((Real.sqrt v)⁻¹) := by dsimp [cJC]; linarith
  -- Step 7: Pointwise upgrade |G(x,w) - C_v(x,w)| ≤ hmDiffConst / √v
  have hpointwise : ∀ x w, |G x w - C x w| ≤
      hmDiffConst A₀ lam_max B₀ c_skel * (Real.sqrt v)⁻¹ := by
    intro x w
    have hinv_id := freeResolvent_left_inv hp hv0 (fun u => G u w) x
    have hrep : G x w - C x w =
        wInner ω (C x) (skelJumpOp ω lam G (fun u => G u w)) -
        (∑ y, ω y * C x y * ((skelPotential ω r lam G y - v) * G y w)) -
        (∑ y, ω y * C x y * R_rem y w) := by
      have hsub : ∀ y, matAct L (fun u => G u w) y + v * G y w =
          (if y = w then (ω y)⁻¹ else 0) +
          skelJumpOp ω lam G (fun u => G u w) y -
          (skelPotential ω r lam G y - v) * G y w -
          R_rem y w := by
        intro y; have := hEq y w; linarith
      have h1 : G x w = ∑ y, ω y * C x y *
          ((if y = w then (ω y)⁻¹ else 0) +
            skelJumpOp ω lam G (fun u => G u w) y -
            (skelPotential ω r lam G y - v) * G y w -
            R_rem y w) := by
        rw [← hinv_id]
        refine Finset.sum_congr rfl fun y _ => by rw [hsub y]
      have hdelta : (∑ y, ω y * C x y * (if y = w then (ω y)⁻¹ else 0)) = C x w := by
        rw [Finset.sum_eq_single w]
        · simp only [↓reduceIte]; field_simp [(hp.hω w).ne']
        · intro y _ hyw; simp [hyw]
        · intro hw; exact False.elim (hw (Finset.mem_univ w))
      rw [h1]
      have hsplit : (∑ y, ω y * C x y *
          ((if y = w then (ω y)⁻¹ else 0) +
            skelJumpOp ω lam G (fun u => G u w) y -
            (skelPotential ω r lam G y - v) * G y w -
            R_rem y w)) =
          (∑ y, ω y * C x y * (if y = w then (ω y)⁻¹ else 0)) +
          wInner ω (C x) (skelJumpOp ω lam G (fun u => G u w)) -
          (∑ y, ω y * C x y * ((skelPotential ω r lam G y - v) * G y w)) -
          (∑ y, ω y * C x y * R_rem y w) := by
        unfold wInner
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsplit, hdelta]; ring
    rw [hrep]
    have hmul_sq : Real.sqrt ((Real.sqrt v)⁻¹) * Real.sqrt ((Real.sqrt v)⁻¹) = (Real.sqrt v)⁻¹ :=
      Real.mul_self_sqrt (inv_nonneg.mpr (Real.sqrt_nonneg v))
    -- Term 1: |⟨C_x, J G_w⟩| = |⟨J C_x, G_w⟩|
    have hT1 : |wInner ω (C x) (skelJumpOp ω lam G (fun u => G u w))| ≤
        cJC * Real.sqrt B2 * (Real.sqrt v)⁻¹ := by
      have hGw : (fun u => G u w) = G w := by ext u; exact hskel.symm u w
      rw [hGw, skelJumpOp_self_adjoint hskel.symm (G w) (C x)]
      calc |wInner ω (skelJumpOp ω lam G (C x)) (G w)|
          ≤ wL2 ω (skelJumpOp ω lam G (C x)) * wL2 ω (G w) := abs_wInner_le hω0 _ _
        _ ≤ (cJC * Real.sqrt ((Real.sqrt v)⁻¹)) * (Real.sqrt B2 * Real.sqrt ((Real.sqrt v)⁻¹)) :=
            mul_le_mul (hJC_L2 x) (hwL2_G w) (wL2_nonneg _ _) (by positivity)
        _ = cJC * Real.sqrt B2 *
              (Real.sqrt ((Real.sqrt v)⁻¹) * Real.sqrt ((Real.sqrt v)⁻¹)) := by ring
        _ = cJC * Real.sqrt B2 * (Real.sqrt v)⁻¹ := by rw [hmul_sq]
    -- Term 2: |∑ ω_y C(x,y) (V_y - v) G(y,w)|
    have hT2 : |∑ y, ω y * C x y * ((skelPotential ω r lam G y - v) * G y w)| ≤
        cV * Real.sqrt (7 * A₀) * Real.sqrt B2 * (Real.sqrt v)⁻¹ := by
      calc |∑ y, ω y * C x y * ((skelPotential ω r lam G y - v) * G y w)|
          ≤ ∑ y, |ω y * C x y * ((skelPotential ω r lam G y - v) * G y w)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, ω y * C x y * (cV * G w y) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hω0 y),
              abs_of_nonneg (hC_nonneg x y),
              abs_of_nonneg (hskel.nonneg y w), hskel.symm y w]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hV_diff y) (hskel.nonneg w y))
              (mul_nonneg (hω0 y) (hC_nonneg x y))
        _ = cV * wInner ω (C x) (G w) := by
            unfold wInner; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ cV * (wL2 ω (C x) * wL2 ω (G w)) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_wInner_le hω0 _ _)) hcV_nonneg
        _ ≤ cV * ((Real.sqrt (7 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) *
              (Real.sqrt B2 * Real.sqrt ((Real.sqrt v)⁻¹))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hwL2_C x) (hwL2_G w) (wL2_nonneg _ _) (by positivity)) hcV_nonneg
        _ = cV * Real.sqrt (7 * A₀) * Real.sqrt B2 *
              (Real.sqrt ((Real.sqrt v)⁻¹) * Real.sqrt ((Real.sqrt v)⁻¹)) := by ring
        _ = cV * Real.sqrt (7 * A₀) * Real.sqrt B2 * (Real.sqrt v)⁻¹ := by rw [hmul_sq]
    -- Term 3: |∑ ω_y C(x,y) R_rem(y,w)|
    have hT3 : |∑ y, ω y * C x y * R_rem y w| ≤
        c_skel * RF * Real.sqrt (7 * A₀) * Real.sqrt B2 * (Real.sqrt v)⁻¹ := by
      have h0 : 0 ≤ ∑ y, ω y * C x y * R_rem y w :=
        Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hω0 y) (hC_nonneg x y)) (hR_nonneg y w)
      rw [abs_of_nonneg h0]
      have hsch := schur_bilinear_le hω0 hF_nonneg hRF_nonneg hRF_nonneg hF_row hF_col (C x) (G w)
      rw [Real.sqrt_mul_self hRF_nonneg] at hsch
      calc ∑ y, ω y * C x y * R_rem y w
          ≤ ∑ y, ω y * C x y * (c_skel * ∑ z, ω z * skelFKernel ω G y z * G w z) := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (hω0 y) (hC_nonneg x y))
            have := hR_le y w
            convert this using 3 with z
            rw [hskel.symm w z]
        _ = c_skel * wInner ω (C x) (kAct ω (skelFKernel ω G) (G w)) := by
            unfold wInner kAct; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ c_skel * (RF * wL2 ω (C x) * wL2 ω (G w)) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsch) hc_skel
        _ ≤ c_skel * (RF * (Real.sqrt (7 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) *
              (Real.sqrt B2 * Real.sqrt ((Real.sqrt v)⁻¹))) := by
            refine mul_le_mul_of_nonneg_left ?_ hc_skel
            calc RF * wL2 ω (C x) * wL2 ω (G w)
                = RF * (wL2 ω (C x) * wL2 ω (G w)) := by ring
              _ ≤ RF * ((Real.sqrt (7 * A₀) * Real.sqrt ((Real.sqrt v)⁻¹)) *
                    (Real.sqrt B2 * Real.sqrt ((Real.sqrt v)⁻¹))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (hwL2_C x) (hwL2_G w) (wL2_nonneg _ _) (by positivity)) hRF_nonneg
              _ = _ := by ring
        _ = c_skel * RF * Real.sqrt (7 * A₀) * Real.sqrt B2 *
              (Real.sqrt ((Real.sqrt v)⁻¹) * Real.sqrt ((Real.sqrt v)⁻¹)) := by ring
        _ = c_skel * RF * Real.sqrt (7 * A₀) * Real.sqrt B2 * (Real.sqrt v)⁻¹ := by rw [hmul_sq]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    have : hmDiffConst A₀ lam_max B₀ c_skel * (Real.sqrt v)⁻¹ =
        cJC * Real.sqrt B2 * (Real.sqrt v)⁻¹ +
        cV * Real.sqrt (7 * A₀) * Real.sqrt B2 * (Real.sqrt v)⁻¹ +
        c_skel * RF * Real.sqrt (7 * A₀) * Real.sqrt B2 * (Real.sqrt v)⁻¹ := by
      dsimp [hmDiffConst, cJC, RD, B2, B83, cV, RF]
      ring
    rw [this]; linarith
  exact ⟨hpointwise, hrow_improved, hG_L2_sharp⟩

/-- **Full Lemma 5.1 (`hm:pair`) High-Mass Pair Bootstrap Theorem**:
Turning on `λ_x, d_x` continuously along `t ∈ [0, 1]` from `G_0 = C_v` while satisfying
`SkeletonPairEquation` at every `t ∈ [0, 1]`, for all `v ≥ hmThreshold A₀ lam_max B₀ c_skel`
(uniformly in the graph `Ω` and weights `ω`), the interacting pair `G = G_1` satisfies:
- `sup_{x,y} |G(x,y) - C_v(x,y)| ≤ c_diff v^{-1/2}` (in particular `≤ 1/2 ≤ 1`),
- `sup_x ∫ G(x,y) dy ≤ 2 / v`,
- `sup_x ∫ G(x,y)^2 dy ≤ (14 A₀ + 6) v^{-1/2}`. -/
theorem hm_pair_bootstrap
    {ω : Ω → ℝ} {L : Ω → Ω → ℝ} {p : ℝ → Ω → Ω → ℝ} {A₀ : ℝ}
    (hp : MarkovHeatSemigroup ω L p A₀)
    {lam_fam d_fam : ℝ → Ω → ℝ} {lam_max B₀ c_skel v : ℝ}
    (hlam_fam : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ lam_fam t x ∧ lam_fam t x ≤ lam_max)
    (hlam_pos : 0 ≤ lam_max)
    (hd_fam : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |d_fam t x| ≤ B₀)
    (hB₀ : 0 ≤ B₀) (hc_skel : 0 ≤ c_skel)
    (hv : hmThreshold A₀ lam_max B₀ c_skel ≤ v)
    {G_fam : ℝ → Ω → Ω → ℝ}
    (hG0 : ∀ x y, G_fam 0 x y = freeResolvent p v x y)
    (hG_cont : ∀ x y, ContinuousOn (fun t => G_fam t x y) (Set.Icc 0 1))
    (hskel_fam : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      SkeletonPairEquation ω L
        (refBareMass ω (freeResolvent p v) v (lam_fam t) (d_fam t))
        (lam_fam t) c_skel (G_fam t)) :
    (∀ x y, |G_fam 1 x y - freeResolvent p v x y| ≤
      hmDiffConst A₀ lam_max B₀ c_skel * (Real.sqrt v)⁻¹) ∧
    (∀ x y, |G_fam 1 x y - freeResolvent p v x y| ≤ 1) ∧
    (∀ x, ∑ y, ω y * G_fam 1 x y ≤ 2 / v) ∧
    (∀ x, wL2Sq ω (G_fam 1 x) ≤ (14 * A₀ + 6) * (Real.sqrt v)⁻¹) := by
  by_cases hne : Nonempty Ω
  · have hv4 : 4 ≤ v := (le_max_left _ _).trans hv
    have hv0 : 0 < v := by linarith
    have hcdiff_nonneg : 0 ≤ hmDiffConst A₀ lam_max B₀ c_skel := by
      have hA : 0 < A₀ := hp.hA₀
      have hcV0 : 0 ≤ hmPotConst A₀ lam_max B₀ := by unfold hmPotConst; positivity
      unfold hmDiffConst
      dsimp only
      positivity
    have hdiff_half : hmDiffConst A₀ lam_max B₀ c_skel * (Real.sqrt v)⁻¹ ≤ (1 : ℝ) / 2 := by
      have hsq_v : 2 * hmDiffConst A₀ lam_max B₀ c_skel + 1 ≤ Real.sqrt v := by
        have h1 : (2 * hmDiffConst A₀ lam_max B₀ c_skel + 1) ^ 2 ≤ v :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hv
        have h0lhs : 0 ≤ 2 * hmDiffConst A₀ lam_max B₀ c_skel + 1 := by linarith
        rw [← Real.sqrt_sq h0lhs]
        exact Real.sqrt_le_sqrt h1
      have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
      rw [mul_inv_le_iff₀ hsq_pos]
      linarith
    have h2v_half : 2 / v ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ hv0 zero_lt_two]; linarith
    have hU2 : (Finset.univ : Finset (Ω × Ω)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (by obtain ⟨x₀⟩ := hne; exact ⟨(x₀, x₀)⟩)
    have hU1 : (Finset.univ : Finset Ω).Nonempty := Finset.univ_nonempty_iff.mpr hne
    let φ : ℝ → ℝ := fun t =>
      max (Finset.univ.sup' hU2 (fun q => |G_fam t q.1 q.2 - freeResolvent p v q.1 q.2|))
          (Finset.univ.sup' hU1 (fun x => ∑ y, ω y * G_fam t x y))
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
      refine ContinuousOn.sup ?_ ?_
      · exact continuousOn_finset_sup'_fn Finset.univ hU2 fun q _ =>
          ((hG_cont q.1 q.2).sub continuousOn_const).abs
      · exact continuousOn_finset_sup'_fn Finset.univ hU1 fun x _ =>
          continuousOn_finset_sum_fn Finset.univ fun y _ =>
            continuousOn_const.mul (hG_cont x y)
    have hφ0 : φ 0 ≤ (1 : ℝ) / 4 := by
      dsimp [φ]
      refine max_le ?_ ?_
      · refine Finset.sup'_le hU2 _ fun q _ => ?_
        rw [hG0 q.1 q.2, sub_self, abs_zero]; norm_num
      · refine Finset.sup'_le hU1 _ fun x _ => ?_
        simp_rw [hG0 x]
        rw [freeResolvent_row_sum hp hv0 x]
        rw [div_le_div_iff₀ hv0 (by norm_num)]; linarith
    -- Gap property: for any t ∈ [0, 1], φ(t) ≤ 1 implies φ(t) ≤ 1/2
    have hgap : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ 1 → φ t ≤ (1 : ℝ) / 2 := by
      intro t ht hle1
      have hsup1 : ∀ x y, |G_fam t x y - freeResolvent p v x y| ≤ 1 := fun x y =>
        (Finset.le_sup' (fun q : Ω × Ω => |G_fam t q.1 q.2 - freeResolvent p v q.1 q.2|)
          (Finset.mem_univ (x, y))).trans ((le_max_left _ _).trans hle1)
      have hrow1 : ∀ x, ∑ y, ω y * G_fam t x y ≤ 1 := fun x =>
        (Finset.le_sup' (fun z : Ω => ∑ y, ω y * G_fam t z y)
          (Finset.mem_univ x)).trans ((le_max_right _ _).trans hle1)
      have hstep := hm_pair_apriori_step hp
        (fun x => (hlam_fam t ht x).1) (fun x => (hlam_fam t ht x).2) hlam_pos
        (hd_fam t ht) hB₀ hc_skel hv (hskel_fam t ht) hsup1 hrow1
      refine max_le ?_ ?_
      · exact Finset.sup'_le hU2 _ fun q _ => (hstep.1 q.1 q.2).trans hdiff_half
      · exact Finset.sup'_le hU1 _ fun x _ => (hstep.2.1 x).trans h2v_half
    -- By IVT on [0, 1], φ(1) ≤ 3/4 (otherwise φ hits 3/4 ∈ [φ(0), φ(1)], contradicting hgap)
    have hφ1_le : φ 1 ≤ 1 := by
      by_contra hgt
      have hgt' : (3 : ℝ) / 4 ≤ φ 1 := by linarith
      have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont
      have hmem : (3 : ℝ) / 4 ∈ Set.Icc (φ 0) (φ 1) := ⟨by linarith, hgt'⟩
      obtain ⟨t_star, ht_star, hval⟩ := hivt hmem
      have hhalf := hgap t_star ht_star (by linarith)
      linarith
    have ht1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hsup1 : ∀ x y, |G_fam 1 x y - freeResolvent p v x y| ≤ 1 := fun x y =>
      (Finset.le_sup' (fun q : Ω × Ω => |G_fam 1 q.1 q.2 - freeResolvent p v q.1 q.2|)
        (Finset.mem_univ (x, y))).trans ((le_max_left _ _).trans hφ1_le)
    have hrow1 : ∀ x, ∑ y, ω y * G_fam 1 x y ≤ 1 := fun x =>
      (Finset.le_sup' (fun z : Ω => ∑ y, ω y * G_fam 1 z y)
        (Finset.mem_univ x)).trans ((le_max_right _ _).trans hφ1_le)
    have hfinal := hm_pair_apriori_step hp
      (fun x => (hlam_fam 1 ht1 x).1) (fun x => (hlam_fam 1 ht1 x).2) hlam_pos
      (hd_fam 1 ht1) hB₀ hc_skel hv (hskel_fam 1 ht1) hsup1 hrow1
    exact ⟨hfinal.1, fun x y => (hfinal.1 x y).trans (by linarith), hfinal.2.1, hfinal.2.2⟩
  · have he : IsEmpty Ω := not_nonempty_iff.mp hne
    exact ⟨fun x => he.elim x, fun x => he.elim x, fun x => he.elim x, fun x => he.elim x⟩

end PairBootstrap

end Ordered.Thermal
end
end
