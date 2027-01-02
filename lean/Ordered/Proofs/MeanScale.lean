-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeanPartition

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace Ordered.Mean

open QuarticField
open scoped Classical

variable {P : State}

/-- The dyadic side length. -/
def R (n : ℕ) : ℝ := 2 ^ n

theorem one_le_R (n : ℕ) : 1 ≤ R n := one_le_pow₀ (by norm_num)

theorem R_pos (n : ℕ) : 0 < R n := one_pos.trans_le (one_le_R n)

theorem R_inv_le (n : ℕ) : (R n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_R n)

theorem R_inv_zero : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).inv_tendsto_atTop

/-- The profile is the first test (side one). No separate derivative
assumption is necessary since tests are smooth with compact support. -/
def Rescaled (w : Blocks) : Prop :=
  ∀ n x, w.f n x = (R n ^ 3)⁻¹ * w.f 0 ((R n)⁻¹ • x)

def raw (w : Blocks) (n : ℕ) : Test := (R n ^ 3) • w.f n

theorem raw_apply {w : Blocks} (hw : Rescaled w) (n : ℕ) (x : Space) :
    raw w n x = w.f 0 ((R n)⁻¹ • x) := by
  change R n ^ 3 * w.f n x = _
  rw [hw, mul_inv_cancel_left₀ (pow_ne_zero _ (R_pos n).ne')]

/-- A fixed unit-mass test can be made from the given profile. -/
def unitTest (w : Blocks) : Test := w.b⁻¹ • w.f 0

theorem unit_mass (w : Blocks) : (∫ x, unitTest w x) = 1 := by
  change (∫ x, w.b⁻¹ * w.f 0 x) = _
  rw [integral_const_mul, w.mass, inv_mul_cancel₀ w.pos.ne']

theorem lipschitz_test (f : Test) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * ‖x-y‖ := by
  have hc := f.contDiff.continuous_fderiv (by simp)
  obtain ⟨L,hL⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hc
  have hL' := (norm_nonneg _).trans (hL 0)
  have hl := lipschitzWith_of_nnNorm_fderiv_le (C := ⟨L,hL'⟩)
    (f.contDiff.differentiable (by simp)) (fun x => hL x)
  refine ⟨L,hL',fun x y => ?_⟩
  have hxy := hl.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at hxy
  exact hxy

theorem support_radius (g : Test) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x, g x ≠ 0 → ‖x‖ ≤ r := by
  have hc : IsCompact (tsupport g) := g.hasCompactSupport
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall 0
  refine ⟨max r 0,le_max_right _ _,fun x hx => le_trans ?_ (le_max_left _ _)⟩
  simpa [Metric.mem_closedBall] using hr (subset_tsupport g hx)

/-- After rescaling the integration variable to y, the partition is
indexed on a bounded set independent of n. The test itself may also be
translated by a fixed vector t. -/
def piece (hP : FieldLaw P) (h : CompactMoments P) (w : Blocks) (g : Test)
    (t : Space) (n : ℕ) (y : Space) : H P :=
  smear hP h (patch (translateTest t (raw w n)) g (R n • y))

theorem continuous_piece (hP : FieldLaw P) (h : CompactMoments P)
    (w : Blocks) (g : Test) (t : Space) (n : ℕ) :
    Continuous (piece hP h w g t n) :=
  (continuous_patch hP h (translateTest t (raw w n)) g).comp
    (show Continuous (fun y : Space => R n • y) by fun_prop)

theorem integral_piece (hP : FieldLaw P) (h : CompactMoments P)
    (hi : Invariant P) (w : Blocks) (g : Test) (hg : (∫ x, g x) = 1)
    (t : Space) (n : ℕ) :
    (∫ y, piece hP h w g t n y) = shift hi t (smear hP h (w.f n)) := by
  let F := fun z => smear hP h (patch (translateTest t (raw w n)) g z)
  change (∫ y, F (R n • y)) = _
  rw [Measure.integral_comp_smul_of_nonneg volume F (R n) (hR := (R_pos n).le)]
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  unfold F
  rw [dim, partition, hg, one_smul, ← smear_shift hP h hi, raw, map_smul, map_smul,
    inv_smul_smul₀ (pow_ne_zero _ (R_pos n).ne')]

def localTest (w : Blocks) (g : Test) (t : Space) (n : ℕ) (y : Space) : Test :=
  patch g (translateTest t (raw w n)) (-(R n • y))

theorem piece_eq_shift (hP : FieldLaw P) (h : CompactMoments P)
    (hi : Invariant P) (w : Blocks) (g : Test) (t : Space) (n : ℕ) (y : Space) :
    piece hP h w g t n y = shift hi (R n • y) (smear hP h (localTest w g t n y)) := by
  rw [smear_shift]
  unfold piece
  congr 1
  apply TestFunction.ext
  intro x
  let f := translateTest t (raw w n)
  change f x * g (x - R n • y) = g (x - R n • y) * f (x - R n • y - -(R n • y))
  rw [sub_neg_eq_add, sub_add_cancel, mul_comm]

theorem localTest_apply {w : Blocks} (hw : Rescaled w) (g : Test) (t : Space)
    (n : ℕ) (y u : Space) :
    localTest w g t n y u = g u * w.f 0 (y + (R n)⁻¹ • (u-t)) := by
  change g u * raw w n (u - -(R n • y) + -t) = _
  rw [raw_apply hw, show u - -(R n • y) + -t = R n • y + (u-t) by abel,
    smul_add, inv_smul_smul₀ (R_pos n).ne']

theorem perturbation_bound (r : ℝ) (t : Space) (n : ℕ) {u : Space} (hu : ‖u‖ ≤ r) :
    ‖(R n)⁻¹ • (u-t)‖ ≤ (R n)⁻¹ * (r + ‖t‖) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (R_pos n))]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left hu _))
    (inv_pos.mpr (R_pos n)).le

/-- Uniform O(1/R) error on each bounded-size patch. -/
theorem piece_error (hP : FieldLaw P) (h : CompactMoments P) (hi : Invariant P)
    {w : Blocks} (hw : Rescaled w) (g : Test) (t : Space) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n y, ‖piece hP h w g t n y -
      shift hi (R n • y) (w.f 0 y • smear hP h g)‖ ≤ A * (R n)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := smear_bound hP h _ g.hasCompactSupport
  obtain ⟨L,hL,hl⟩ := lipschitz_test (w.f 0)
  obtain ⟨D,hD,hd⟩ := bounded_test g
  obtain ⟨r,hr,hs⟩ := support_radius g
  refine ⟨C * (D * (L * (r + ‖t‖))), by positivity, ?_⟩
  intro n y
  rw [piece_eq_shift hP h hi, ← map_sub, LinearIsometry.norm_map, ← map_smul, ← map_sub]
  have hsupp : localTest w g t n y - w.f 0 y • g ∈ supported (tsupport g) :=
    (supported _).sub_mem (patch_supported _ _ _) ((supported _).smul_mem _ (subset_tsupport _))
  have hR := (R_pos n)
  rw [show C * (D * (L * (r + ‖t‖))) * (R n)⁻¹ =
      C * (D * (L * ((R n)⁻¹ * (r + ‖t‖)))) by ring]
  refine hb _ hsupp _ (by positivity) fun u => ?_
  change |localTest w g t n y u - w.f 0 y * g u| ≤ _
  rw [localTest_apply hw, mul_comm (w.f 0 y), ← mul_sub, abs_mul]
  by_cases hu : g u = 0
  · rw [hu, abs_zero, zero_mul]
    positivity
  refine mul_le_mul (hd u) ((hl _ _).trans ?_) (abs_nonneg _) hD
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (perturbation_bound r t n (hs u hu)) hL

/-- The y-support stays in one fixed compact set even when t is nonzero. -/
theorem piece_support (hP : FieldLaw P) (h : CompactMoments P)
    (hi : Invariant P) {w : Blocks} (hw : Rescaled w) (g : Test) (t : Space) :
    ∃ K : Set Space, IsCompact K ∧ ∀ n, Function.support (piece hP h w g t n) ⊆ K := by
  obtain ⟨r,hr,hs⟩ := support_radius g
  obtain ⟨a,_,ha⟩ := support_radius (w.f 0)
  refine ⟨Metric.closedBall 0 (a+(r+‖t‖)), isCompact_closedBall _ _, ?_⟩
  intro n y hy
  by_contra hbad
  have hz : localTest w g t n y = 0 := by
    apply TestFunction.ext
    intro u
    rw [localTest_apply hw]
    by_cases hu : g u = 0
    · simp [hu]
    suffices w.f 0 (y + (R n)⁻¹ • (u-t)) = 0 by simp [this]
    by_contra hne
    apply hbad
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpert := (perturbation_bound r t n (hs u hu)).trans
      (mul_le_of_le_one_left (by positivity) (R_inv_le n))
    have := (norm_sub_le (y + (R n)⁻¹ • (u-t)) ((R n)⁻¹ • (u-t))).trans
      (add_le_add (ha _ hne) hpert)
    rwa [add_sub_cancel_right] at this
  exact hy (by rw [piece_eq_shift hP h hi, hz, map_zero, map_zero])

theorem piece_domination (hP : FieldLaw P) (h : CompactMoments P)
    (hi : Invariant P) {w : Blocks} (hw : Rescaled w) (g : Test) (t : Space) :
    ∃ d : Space → ℝ, Integrable d volume ∧
      ∀ n y, ‖piece hP h w g t n y‖ ≤ d y := by
  obtain ⟨C,hC,hb⟩ := smear_bound hP h _ g.hasCompactSupport
  obtain ⟨B,hB,hf⟩ := bounded_test (w.f 0)
  obtain ⟨D,hD,hd⟩ := bounded_test g
  obtain ⟨K,hK,hk⟩ := piece_support hP h hi hw g t
  refine ⟨K.indicator (fun _ => C * (D*B)),
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet,?_⟩
  intro n y
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy, piece_eq_shift hP h hi, LinearIsometry.norm_map]
    refine hb (localTest w g t n y) (patch_supported _ _ _) _ (by positivity) fun u => ?_
    rw [localTest_apply hw, abs_mul]
    exact mul_le_mul (hd u) (hf _) (abs_nonneg _) hD
  · rw [indicator_of_notMem hy, Function.notMem_support.mp (mt (@hk n y) hy), norm_zero]

theorem integrable_piece (hP : FieldLaw P) (h : CompactMoments P)
    (hi : Invariant P) {w : Blocks} (hw : Rescaled w) (g : Test) (t : Space) (n : ℕ) :
    Integrable (piece hP h w g t n) volume := by
  obtain ⟨d,hd,hb⟩ := piece_domination hP h hi hw g t
  exact hd.mono' (continuous_piece hP h w g t n).aestronglyMeasurable (.of_forall (hb n))

/-- Explicit estimate for each fixed shift. Both translated and original
partitions are compared with the same vector at each y. -/
theorem shift_bound (hP : FieldLaw P) (h : CompactMoments P) (hi : Invariant P)
    {w : Blocks} (hw : Rescaled w) (t : Space) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n,
      ‖shift hi t (smear hP h (w.f n)) - smear hP h (w.f n)‖ ≤ A * (R n)⁻¹ := by
  let g := unitTest w
  obtain ⟨C,hC,h₁⟩ := piece_error hP h hi hw g t
  obtain ⟨D,hD,h₂⟩ := piece_error hP h hi hw g 0
  obtain ⟨K,hK,hk⟩ := piece_support hP h hi hw g t
  obtain ⟨J,hJ,hj⟩ := piece_support hP h hi hw g 0
  have hc := hK.union hJ
  refine ⟨volume.real (K ∪ J) * (C+D), mul_nonneg measureReal_nonneg (by positivity), ?_⟩
  intro n
  let d := (K ∪ J).indicator (fun _ => (C+D) * (R n)⁻¹)
  have hd : Integrable d volume :=
    (integrableOn_const hc.measure_lt_top.ne).integrable_indicator hc.measurableSet
  have hb (y : Space) :
      ‖piece hP h w g t n y - piece hP h w g 0 n y‖ ≤ d y := by
    unfold d
    by_cases hy : y ∈ K ∪ J
    · rw [indicator_of_mem hy, add_mul]
      have hl := (norm_sub_le _ _).trans (add_le_add (h₁ n y) (h₂ n y))
      rwa [sub_sub_sub_cancel_right] at hl
    · have hky : y ∉ K := fun a => hy (.inl a)
      have hjy : y ∉ J := fun a => hy (.inr a)
      rw [indicator_of_notMem hy,
        Function.notMem_support.mp (mt (@hk n y) hky),
        Function.notMem_support.mp (mt (@hj n y) hjy), sub_zero, norm_zero]
  have hl := norm_integral_le_of_norm_le hd (.of_forall hb)
  rw [integral_sub (integrable_piece hP h hi hw g t n) (integrable_piece hP h hi hw g 0 n),
    integral_piece hP h hi w g (unit_mass w), integral_piece hP h hi w g (unit_mass w),
    shift_zero] at hl
  unfold d at hl
  rwa [integral_indicator_const _ hc.measurableSet, smul_eq_mul, ← mul_assoc] at hl

theorem piece_approx (hP : FieldLaw P) (h : CompactMoments P) (hi : Invariant P)
    {w : Blocks} (hw : Rescaled w) (g : Test) (t y : Space) :
    Tendsto (fun n => piece hP h w g t n y -
      shift hi (R n • y) (w.f 0 y • smear hP h g)) atTop (𝓝 0) := by
  obtain ⟨A,_,ha⟩ := piece_error hP h hi hw g t
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => ha n y)
    (by simpa using R_inv_zero.const_mul A)

/-- The normalized test at side R, including the factor R⁻³. -/
def dyadicTest (f : Test) (n : ℕ) : Test :=
  (R n ^ 3)⁻¹ • (⟨fun x => f ((R n)⁻¹ • x),
    f.contDiff.comp (show ContDiff ℝ _ (fun x : Space => (R n)⁻¹ • x) by fun_prop),
    f.hasCompactSupport.comp_smul (inv_ne_zero (R_pos n).ne'),
    fun _ _ => trivial⟩ : Test)

theorem dyadicTest_apply (f : Test) (n : ℕ) (x : Space) :
    dyadicTest f n x = (R n ^ 3)⁻¹ * f ((R n)⁻¹ • x) := rfl

theorem dyadicTest_mass (f : Test) (n : ℕ) :
    (∫ x, dyadicTest f n x) = ∫ x, f x := by
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  simp_rw [dyadicTest_apply]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f (R_pos n).le,
    dim, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ (R_pos n).ne')]

def dyadicBlocks (f : Test) (hf : 0 < ∫ x, f x) : Blocks :=
  ⟨dyadicTest f, ∫ x, f x, hf, dyadicTest_mass f⟩

theorem rescaled_dyadicBlocks (f : Test) (hf : 0 < ∫ x, f x) :
    Rescaled (dyadicBlocks f hf) := by
  intro n x
  change dyadicTest f n x = _ * dyadicTest f 0 _
  rw [dyadicTest_apply, dyadicTest_apply]
  simp [R]

end Ordered.Mean
end
