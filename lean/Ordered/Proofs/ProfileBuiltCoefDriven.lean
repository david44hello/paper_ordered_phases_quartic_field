-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCoefMean

/-! The averages along a driven process as functionals on the test algebra, continued to all times. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace Ordered.Profile.Built.Coef
open ScaleEvolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
  {Ω : Type} [MeasurableSpace Ω]

/-- A process with diffusion (t+L)⁻¹ and drift given by the mode coordinates γ of a force. -/
structure Driven (M : Modes E I) (P : Measure Ω) (Z : ℝ → Ω → E) (γ : ℝ → Ω → I → ℝ) : Prop where
  meas : ∀ t ≥ 1, AEStronglyMeasurable (Z t) P
  measForce : ∀ t ≥ 1, ∀ i, AEStronglyMeasurable (fun x => γ t x i) P
  moments : ∀ n : ℕ, ∃ m : ℝ, ∀ t ≥ 1, Integrable (fun x => ‖Z t x‖^n) P ∧ ∫ x, ‖Z t x‖^n ∂P ≤ m
  forces : ∃ m : ℝ, ∀ t ≥ 1, ∀ i, Integrable (fun x => (γ t x i)^2) P ∧ ∫ x, (γ t x i)^2 ∂P ≤ m
  ito : ∀ f : E → ℝ, Test f → ∀ t ≥ 1, HasDerivWithinAt (fun s => ∫ x, f (Z s x) ∂P)
    (∫ x, ∑ i, ((1/2:ℝ) * (M.amp (t-1) i^4 * D (M.b i) (D (M.b i) f) (Z t x)) -
      M.amp (t-1) i^4 * (γ t x i * D (M.b i) f (Z t x))) ∂P) (Ici 1) t

namespace Driven
variable {M : Modes E I} {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ → Ω → E}
  {γ : ℝ → Ω → I → ℝ} (h : Driven M P Z γ)

def pt (M : Modes E I) (Z : ℝ → Ω → E) (t : ℝ) (x : Ω) : Params E I := (Z t x,M.amp (t-1))

omit [IsProbabilityMeasure P] in
include h in
theorem meas_pt {f : Params E I → ℝ} (hf : Test f) {t : ℝ} (ht : 1 ≤ t) :
    AEStronglyMeasurable (fun x => f (pt M Z t x)) P :=
  hf.smooth.continuous.comp_aestronglyMeasurable
    ((h.meas t ht).prodMk aestronglyMeasurable_const)

include h in
theorem uniform {f : Params E I → ℝ} (hf : Test f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ t ≥ 1,
    Integrable (fun x => f (pt M Z t x)) P ∧ ∫ x, |f (pt M Z t x)| ∂P ≤ c := by
  obtain ⟨c,n,hc,hb⟩ := growth hf
  obtain ⟨B,hB,ha⟩ := amp_bound M
  obtain ⟨m,hm⟩ := h.moments n
  have hle (t : ℝ) (ht : 1 ≤ t) (x : Ω) : |f (pt M Z t x)| ≤
      c * (1+B)^n * (2^(n-1) * (1 + ‖Z t x‖^n)) := by
    have h₁ : ‖pt M Z t x‖ ≤ ‖Z t x‖ + B := by
      refine (norm_prod_le_iff.mpr ⟨?_,?_⟩)
      · exact le_add_of_nonneg_right hB
      · refine ((pi_norm_le_iff_of_nonneg hB).mpr fun i => ?_).trans
          (le_add_of_nonneg_left (norm_nonneg _))
        change ‖M.amp (t-1) i‖ ≤ B
        rw [Real.norm_of_nonneg (ha t ht i).1]
        exact (ha t ht i).2.1
    have h₂ : 1 + ‖pt M Z t x‖ ≤ (1+B) * (1+‖Z t x‖) := by
      nlinarith [mul_nonneg hB (norm_nonneg (Z t x))]
    refine (hb _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine (pow_le_pow_left₀ (by positivity) h₂ n).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using add_pow_le zero_le_one (norm_nonneg (Z t x)) n
  refine ⟨c * (1+B)^n * (2^(n-1) * (1 + |m|)),by positivity,fun t ht => ?_⟩
  have hi : Integrable (fun x => c * (1+B)^n * (2^(n-1) * (1 + ‖Z t x‖^n))) P :=
    (((integrable_const 1).add (hm t ht).1).const_mul _).const_mul _
  have hj : Integrable (fun x => f (pt M Z t x)) P :=
    hi.mono' (h.meas_pt hf ht) (Eventually.of_forall fun x => hle t ht x)
  refine ⟨hj,(integral_mono hj.abs hi (hle t ht)).trans ?_⟩
  rw [integral_const_mul,integral_const_mul,integral_add (integrable_const _) (hm t ht).1]
  simp only [integral_const,probReal_univ,one_smul]
  have := (hm t ht).2.trans (le_abs_self m)
  gcongr

include h in
theorem uniform_force {f : Params E I → ℝ} (hf : Test f) : ∃ c : ℝ, 0 ≤ c ∧ ∀ t ≥ 1, ∀ i,
    Integrable (fun x => γ t x i * f (pt M Z t x)) P ∧
      ∫ x, |γ t x i * f (pt M Z t x)| ∂P ≤ c := by
  obtain ⟨m,hm⟩ := h.forces
  obtain ⟨c,hc,hb⟩ := h.uniform (hf.mul hf)
  refine ⟨|m|+c,by positivity,fun t ht i => ?_⟩
  have hi := (hm t ht i).1.add (hb t ht).1
  have hle (x : Ω) : |γ t x i * f (pt M Z t x)| ≤
      (γ t x i)^2 + f (pt M Z t x) * f (pt M Z t x) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (γ t x i + f (pt M Z t x)),
      sq_nonneg (γ t x i - f (pt M Z t x)),sq_nonneg (γ t x i),sq_nonneg (f (pt M Z t x))]
  have hj : Integrable (fun x => γ t x i * f (pt M Z t x)) P :=
    hi.mono' ((h.measForce t ht i).mul (h.meas_pt hf ht)) (Eventually.of_forall hle)
  refine ⟨hj,(integral_mono hj.abs hi hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hm t ht i).1 (hb t ht).1]
  refine add_le_add ((hm t ht i).2.trans (le_abs_self m)) ((le_abs_self _).trans ?_)
  exact (abs_integral_le_integral_abs).trans (hb t ht).2

def mean₀ (M : Modes E I) (P : Measure Ω) (Z : ℝ → Ω → E) (t : ℝ) (f : Params E I → ℝ) : ℝ :=
  ∫ x, f (pt M Z t x) ∂P

def forceTerm (M : Modes E I) (Z : ℝ → Ω → E) (γ : ℝ → Ω → I → ℝ) (t : ℝ)
    (f : Params E I → ℝ) (x : Ω) (i : I) : ℝ :=
  M.amp (t-1) i^4 * (γ t x i * D (M.v i) f (pt M Z t x))

def force₀ (M : Modes E I) (P : Measure Ω) (Z : ℝ → Ω → E) (γ : ℝ → Ω → I → ℝ) (t : ℝ)
    (f : Params E I → ℝ) : ℝ := ∫ x, ∑ i, forceTerm M Z γ t f x i ∂P

/-- The derivative of the average of f. -/
def slope (M : Modes E I) (P : Measure Ω) (Z : ℝ → Ω → E) (γ : ℝ → Ω → I → ℝ) (t : ℝ)
    (f : Params E I → ℝ) : ℝ :=
  mean₀ M P Z t (fun a => ∑ i, driveTerm M f a i) - force₀ M P Z γ t f

include h in
theorem force_int {f : Params E I → ℝ} (hf : Test f) {t : ℝ} (ht : 1 ≤ t) (i : I) :
    Integrable (fun x => forceTerm M Z γ t f x i) P := by
  obtain ⟨c,hc,hb⟩ := h.uniform_force (hf.dir (M.v i))
  exact (hb t ht i).1.const_mul _

include h in
theorem mean_int {f : Params E I → ℝ} (hf : Test f) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun x => f (pt M Z t x)) P := by
  obtain ⟨c,hc,hb⟩ := h.uniform hf
  exact (hb t ht).1

include h in
theorem mean_add {f g : Params E I → ℝ} (hf : Test f) (hg : Test g) {t : ℝ} (ht : 1 ≤ t) :
    mean₀ M P Z t (fun a => f a + g a) = mean₀ M P Z t f + mean₀ M P Z t g :=
  integral_add (h.mean_int hf ht) (h.mean_int hg ht)

include h in
theorem force_add {f g : Params E I → ℝ} (hf : Test f) (hg : Test g) {t : ℝ} (ht : 1 ≤ t) :
    force₀ M P Z γ t (fun a => f a + g a) = force₀ M P Z γ t f + force₀ M P Z γ t g := by
  unfold force₀
  rw [← integral_add (integrable_finsetSum _ fun i _ => h.force_int hf ht i)
    (integrable_finsetSum _ fun i _ => h.force_int hg ht i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold forceTerm
  rw [hf.D_add hg]
  ring

omit [IsProbabilityMeasure P] in
theorem mean_smul (c : ℝ) (f : Params E I → ℝ) (t : ℝ) :
    mean₀ M P Z t (fun a => c * f a) = c * mean₀ M P Z t f := integral_const_mul _ _

omit [IsProbabilityMeasure P] in
theorem force_smul (c : ℝ) {f : Params E I → ℝ} (hf : Test f) (t : ℝ) :
    force₀ M P Z γ t (fun a => c * f a) = c * force₀ M P Z γ t f := by
  unfold force₀
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold forceTerm
  rw [D_smul hf]
  ring

include h in
theorem slope_add {f g : Params E I → ℝ} (hf : Test f) (hg : Test g) {t : ℝ} (ht : 1 ≤ t) :
    slope M P Z γ t (fun a => f a + g a) = slope M P Z γ t f + slope M P Z γ t g := by
  unfold slope
  have he : (fun a => ∑ i, driveTerm M (fun a => f a + g a) a i) =
      fun a => (∑ i, driveTerm M f a i) + ∑ i, driveTerm M g a i := by
    funext a
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => driveTerm_add M hf hg a i
  rw [he,h.force_add hf hg ht,h.mean_add (Test.sum fun i => driveTerm_test M hf i)
    (Test.sum fun i => driveTerm_test M hg i) ht]
  ring

omit [IsProbabilityMeasure P] in
theorem mean_pure (p : E → ℝ) (q : (I → ℝ) → ℝ) (t : ℝ) :
    mean₀ M P Z t (fun a => p a.1 * q a.2) = (∫ x, p (Z t x) ∂P) * q (M.amp (t-1)) := by
  change ∫ x, p (Z t x) * q (M.amp (t-1)) ∂P = _
  exact integral_mul_const _ _

include h in
/-- Itô for one product of a field polynomial and a polynomial of the amplitudes. -/
theorem slope_pure {p : E → ℝ} {q : (I → ℝ) → ℝ} (hp : Test p) (hq : Test q) {t : ℝ}
    (ht : 1 ≤ t) : HasDerivWithinAt (fun s => mean₀ M P Z s (fun a => p a.1 * q a.2))
      (slope M P Z γ t (fun a => p a.1 * q a.2)) (Ici 1) t := by
  simp only [mean_pure]
  have hd := (h.ito p hp t ht).mul (amp_test_deriv M hq ht).hasDerivWithinAt
  refine hd.congr_deriv ?_
  have hj := h.mean_int (left_test (I := I) hp) ht
  have ho (i : I) : Integrable (fun x => (1/2:ℝ) * (M.amp (t-1) i^4 *
      D (M.b i) (D (M.b i) p) (Z t x))) P :=
    ((h.mean_int (left_test (I := I) ((hp.dir (M.b i)).dir (M.b i))) ht).const_mul _).const_mul _
  have hk (i : I) : Integrable (fun x => M.amp (t-1) i^4 *
      (γ t x i * D (M.b i) p (Z t x))) P := by
    obtain ⟨c,hc,hb⟩ := h.uniform_force (left_test (I := I) (hp.dir (M.b i)))
    exact (hb t ht i).1.const_mul _
  have hA : Integrable (fun x => (∑ i, ((1/2:ℝ) * (M.amp (t-1) i^4 *
      D (M.b i) (D (M.b i) p) (Z t x)) - M.amp (t-1) i^4 * (γ t x i * D (M.b i) p (Z t x)))) *
      q (M.amp (t-1))) P :=
    (integrable_finsetSum _ fun i _ => (ho i).sub (hk i)).mul_const _
  have hB : Integrable (fun x => p (Z t x) *
      ∑ i, (-1/2:ℝ) * (M.amp (t-1) i^3 * D (e i) q (M.amp (t-1)))) P := hj.mul_const _
  unfold slope force₀ mean₀
  rw [← integral_sub (h.mean_int (Test.sum fun i =>
      driveTerm_test M ((left_test hp).mul (right_test hq)) i) ht)
    (integrable_finsetSum _ fun i _ => h.force_int ((left_test hp).mul (right_test hq)) ht i),
    ← integral_mul_const,← integral_mul_const,
    ← integral_add hA hB]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term_pure M hp hq]
  unfold forceTerm
  rw [grad_pure M hp hq]
  simp only [pt]
  ring

include h in
theorem slope_split {F : E → (I → ℝ) → ℝ} (hF : Split F) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivWithinAt (fun s => mean₀ M P Z s (fun a => F a.1 a.2))
      (slope M P Z γ t (fun a => F a.1 a.2)) (Ici 1) t := by
  induction hF with
  | pure hp hq => exact h.slope_pure hp hq ht
  | add hf hg ih ik =>
    rw [h.slope_add (join hf) (join hg) ht]
    exact (ih.add ik).congr (fun s hs => h.mean_add (join hf) (join hg) hs)
      (h.mean_add (join hf) (join hg) ht)

include h in
theorem slope_deriv {f : Params E I → ℝ} (hf : Test f) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivWithinAt (fun s => mean₀ M P Z s f) (slope M P Z γ t f) (Ici 1) t :=
  h.slope_split (split_params hf) ht

include h in
/-- Removing the amplitudes costs nothing at infinite time. -/
theorem last_split {F : E → (I → ℝ) → ℝ} (hF : Split F) :
    Tendsto (fun t => mean₀ M P Z t (fun a => F a.1 a.2) - mean₀ M P Z t (fun a => F a.1 0))
      atTop (𝓝 0) := by
  induction hF with
  | @pure p q hp hq =>
    obtain ⟨c,hc,hb⟩ := h.uniform (left_test (I := I) hp)
    have hl : Tendsto (fun t => q (M.amp (t-1)) - q 0) atTop (𝓝 0) := by
      have hz : Tendsto (fun t : ℝ => M.amp (t-1)) atTop (𝓝 0) :=
        M.amp_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
      have := ((hq.smooth.continuous.tendsto 0).comp hz).sub_const (q 0)
      simpa [Function.comp_def] using this
    have he (t : ℝ) : mean₀ M P Z t (fun a => p a.1 * q a.2) -
        mean₀ M P Z t (fun a => p a.1 * q 0) =
        (∫ x, p (Z t x) ∂P) * (q (M.amp (t-1)) - q 0) := by
      have h₂ : mean₀ M P Z t (fun a => p a.1 * q 0) = (∫ x, p (Z t x) ∂P) * q 0 := by
        change ∫ x, p (Z t x) * q 0 ∂P = _
        exact integral_mul_const _ _
      rw [mean_pure,h₂]
      ring
    simp only [he]
    refine squeeze_zero_norm' ?_ (by simpa using hl.norm.const_mul c)
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_integral_le_integral_abs).trans (hb t ht).2) (norm_nonneg _)
  | @add f g hf hg ih ik =>
    have hs := ih.add ik
    rw [add_zero] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [h.mean_add (join hf) (join hg) ht,
      h.mean_add (left_test (hf.left 0)) (left_test (hg.left 0)) ht]
    ring

include h in
theorem slope_bound {f : Params E I → ℝ} (hf : Test f) :
    ∃ c : ℝ, ∀ t ≥ 1, |slope M P Z γ t f| ≤ c * t^(-3/2:ℝ) := by
  obtain ⟨B,hB,ha⟩ := amp_bound M
  choose c₁ hc₁ h₁ using fun i => h.uniform (hf.dir ((0,e i) : Params E I))
  choose c₂ hc₂ h₂ using fun i => h.uniform ((hf.dir (M.v i)).dir (M.v i))
  choose c₃ hc₃ h₃ using fun i => h.uniform_force (hf.dir (M.v i))
  refine ⟨∑ i, B * (c₁ i + c₂ i + c₃ i),fun t ht => ?_⟩
  have hab (f : Ω → ℝ) : |∫ x, f x ∂P| ≤ ∫ x, |f x| ∂P := abs_integral_le_integral_abs
  have e₁ (i : I) := (hab _).trans (h₁ i t ht).2
  have e₂ (i : I) := (hab _).trans (h₂ i t ht).2
  have e₃ (i : I) := (hab _).trans (h₃ i t ht i).2
  have hv : slope M P Z γ t f = ∑ i, (((-1/2:ℝ) * (M.amp (t-1) i^3 *
      ∫ x, D (0,e i) f (pt M Z t x) ∂P) + (1/2:ℝ) * (M.amp (t-1) i^4 *
      ∫ x, D (M.v i) (D (M.v i) f) (pt M Z t x) ∂P)) -
      M.amp (t-1) i^4 * ∫ x, γ t x i * D (M.v i) f (pt M Z t x) ∂P) := by
    unfold slope mean₀ force₀
    rw [integral_finsetSum _ (fun i _ => h.mean_int (driveTerm_test M hf i) ht),
      integral_finsetSum _ (fun i _ => h.force_int hf ht i),← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold driveTerm forceTerm
    rw [integral_const_mul]
    congr 1
    have hx (x : Ω) : (pt M Z t x).2 = M.amp (t-1) := rfl
    simp only [hx]
    rw [integral_add (((h₁ i t ht).1.const_mul _).const_mul _)
      (((h₂ i t ht).1.const_mul _).const_mul _)]
    simp only [integral_const_mul]
  rw [hv,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨a₀,_,a₁,a₂⟩ := ha t ht i
  have hp : 0 ≤ t^(-3/2:ℝ) := Real.rpow_nonneg (by linarith) _
  have bd {a u c : ℝ} (ha : 0 ≤ a) (hu : a ≤ B * t^(-3/2:ℝ)) {z : ℝ} (hz : |z| ≤ c) :
      |a * z| ≤ B * t^(-3/2:ℝ) * c := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul hu hz (abs_nonneg _) (mul_nonneg hB hp)
  have b₁ := bd (u := 0) (pow_nonneg a₀ 3) a₁ (e₁ i)
  have b₂ := bd (u := 0) (pow_nonneg a₀ 4) a₂ (e₂ i)
  have b₃ := bd (u := 0) (pow_nonneg a₀ 4) a₂ (e₃ i)
  have b₄ := abs_le.mp b₁
  have b₅ := abs_le.mp b₂
  have b₆ := abs_le.mp b₃
  rw [abs_le]
  constructor <;> linarith [b₄.1,b₄.2,b₅.1,b₅.2,b₆.1,b₆.2]

end Driven
end Ordered.Profile.Built.Coef
end
