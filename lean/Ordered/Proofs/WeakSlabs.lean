-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Ordered.Proofs.Approximation
public import Ordered.Proofs.ComparisonCylinders
public import Ordered.Proofs.SlabGeometry

/-! Section 24, weak convergence on the observation annulus.

The main entry point is `WeakLists.approximations`. The two inputs for a
fixed placement are convergence of finite vectors of bulk smears and
`Transfer` for bounded continuous cylinder tilts and slab observables.
The three successive limits take place in the closure of pairs of real
statistics, keeping the same mass and entropy budgets throughout.
-/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology ENNReal
namespace Ordered.WeakSlabs

variable {U V : Set Space} {f h : Field → ℝ} {P Q : State}
  {c : E} {R A b t : ℝ} {n j : ℕ} {g : ℝ → O}

private theorem log_endpoint (hR : 0 < R) (n j : ℕ) (s : ℝ) :
    Real.log (sphereRadius R n j * Real.exp s) =
      Real.log (2*R) + (j : ℝ) * angle n + s := by
  unfold sphereRadius
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_exp]

/-- The slabs in Slabs.lean leave 15/16 of the step for transfer.
Physical time is log radius multiplied by R. -/
theorem slab_gap (hR : 0 < R) (n j : ℕ) :
    Real.log (sphereRadius R n (j+1) * Real.exp (-(angle n/32))) -
      Real.log (sphereRadius R n j * Real.exp (angle n/32)) = 15/16 * angle n := by
  rw [log_endpoint hR, log_endpoint hR, Nat.cast_add, Nat.cast_one]
  ring

theorem physical_gap (hR : 0 < R) (n j : ℕ) :
    R * angle n / 2 ≤ R * (Real.log (sphereRadius R n (j+1) * Real.exp (-(angle n/32))) -
      Real.log (sphereRadius R n j * Real.exp (angle n/32))) := by
  rw [slab_gap hR]
  nlinarith [mul_nonneg hR.le (angle_nonneg n)]

theorem disjoint_slabs (hR : 0 < R) {i j : ℕ} (hij : i < j) :
    Disjoint (slab c R n i) (slab c R n j) := by
  apply Set.disjoint_left.mpr
  intro x h₁ h₂
  have hlt := lt_trans h₂.1 h₁.2
  have hle := mul_le_mul_of_nonneg_right (radius_mono hR n (show i+1 ≤ j from hij))
    (Real.exp_pos (-(angle n/32))).le
  have hlog := Real.log_lt_log (by unfold sphereRadius; positivity) (hle.trans_lt hlt)
  linarith [slab_gap hR n i, angle_nonneg n]

/-- Continuous in a finite family of smears in the given region.
Bounds on the values will be specified separately. -/
def Cyl (U : Set Space) (f : Field → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → ↥(regionTests U)) (u : (ι → ℝ) → ℝ),
    Continuous u ∧ f = fun X => u (fun i => X (s i).val)

theorem Cyl.localMeasurable (hf : Cyl U f) : Measurable[regionSigma U] f := by
  obtain ⟨ι, _, s, u, hu, rfl⟩ := hf
  have ho : Measurable[regionSigma U] (observe U) := Measurable.of_comap_le le_rfl
  have hp : Measurable (fun y : ↥(regionTests U) → ℝ => fun i => y (s i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (s i)
  exact (hu.measurable.comp hp).comp ho

theorem Cyl.measurable (hf : Cyl U f) : Measurable f :=
  hf.localMeasurable.mono (regionSigma_le _) le_rfl

theorem Cyl.mono (hf : Cyl U f) (hs : U ⊆ V) : Cyl V f := by
  obtain ⟨ι, m, s, u, hu, rfl⟩ := hf
  exact ⟨ι, m, fun i => ⟨(s i).val, (s i).property.trans hs⟩, u, hu, rfl⟩

theorem Cyl.rotateSlab (hf : Cyl (slab c R n j) f) (a : O) :
    Cyl (slab c R n j) (f ∘ rotate c a) := by
  obtain ⟨ι, m, s, u, hu, rfl⟩ := hf
  refine ⟨ι, m, fun i => ⟨pull a (c-a c) (s i).val, ?_⟩, u, hu, rfl⟩
  simpa only [preimage_slab] using Transport.pull_mem a (c-a c) (s i).property

theorem Cyl.const (U : Set Space) (r : ℝ) : Cyl U (fun _ => r) :=
  ⟨Empty, inferInstance, Empty.elim, fun _ => r, continuous_const, rfl⟩

theorem Cyl.map (hf : Cyl U f) {v : ℝ → ℝ} (hv : Continuous v) :
    Cyl U (fun X => v (f X)) := by
  obtain ⟨ι, m, s, u, hu, rfl⟩ := hf
  exact ⟨ι, m, s, v ∘ u, hv.comp hu, rfl⟩

theorem Cyl.combine (hf : Cyl U f) (hh : Cyl U h) {v : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) : Cyl U (fun X => v (f X) (h X)) := by
  obtain ⟨ι, m, s, u, hu, rfl⟩ := hf
  obtain ⟨κ, m', s', u', hu', rfl⟩ := hh
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim s s',
    fun x => v (u (fun i => x (.inl i))) (u' (fun i => x (.inr i))), ?_, rfl⟩
  have h₁ : Continuous (fun x : ι ⊕ κ → ℝ => fun i : ι => x (.inl i)) :=
    continuous_pi fun _ => continuous_apply _
  have h₂ : Continuous (fun x : ι ⊕ κ → ℝ => fun i : κ => x (.inr i)) :=
    continuous_pi fun _ => continuous_apply _
  exact hv.comp ((hu.comp h₁).prodMk (hu'.comp h₂))

theorem Cyl.mul (hf : Cyl U f) (hh : Cyl U h) : Cyl U (fun X => f X * h X) :=
  hf.combine (v := (· * ·)) hh (continuous_fst.mul continuous_snd)

theorem of_unit (hf : Comparison.Cylinder U f) : Cyl U f := by
  obtain ⟨s, u, _, rfl⟩ := hf
  exact ⟨↥s, inferInstance, Subtype.val, u, u.continuous, rfl⟩


private theorem simple_approx {β : Type} [MeasurableSpace β] (T : State)
    {π : Field → β} (hπ : Measurable[regionSigma U] π)
    (u : SimpleFunc β ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F, Cyl U F ∧ T.toMeasure {X | F X ≠ u (π X)} ≤ δ := by
  classical
  induction u using SimpleFunc.induction generalizing δ with
  | @const a s hs =>
    obtain ⟨F, hF, he⟩ := Comparison.cylinder_approx T (hπ hs) hδ
    refine ⟨fun X => a * F X, (Cyl.const U a).mul (of_unit hF), ?_⟩
    refine le_trans (measure_mono ?_) he
    intro X hX h
    apply hX
    change F X = (π ⁻¹' s).indicator (1 : Field → ℝ) X at h
    by_cases hx : π X ∈ s <;> simp [h, SimpleFunc.piecewise_apply, hx]
  | @add u v _ ihu ihv =>
    obtain ⟨F, hF, he⟩ := ihu (ENNReal.half_pos hδ.ne')
    obtain ⟨G, hG, he'⟩ := ihv (ENNReal.half_pos hδ.ne')
    refine ⟨fun X => F X + G X,
      hF.combine (v := (· + ·)) hG (continuous_fst.add continuous_snd), ?_⟩
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      ((add_le_add he he').trans_eq (ENNReal.add_halves _)))
    exact fun X hX => or_iff_not_imp_left.mpr fun h₁ h₂ =>
      hX (congrArg₂ (· + ·) (not_not.mp h₁) h₂)

/-- Clipped approximation on the full generated sigma field. The exceptional
sets come from finite simple functions and have summable measures. -/
theorem clipped (T : State) (hf : Measurable[regionSigma U] f)
    {a b : ℝ} (hab : a ≤ b) (hb : ∀ᵐ X ∂T.toMeasure, f X ∈ Icc a b) :
    ∃ F : ℕ → Field → ℝ, (∀ k, Cyl U (F k)) ∧ (∀ k X, F k X ∈ Icc a b) ∧
      ∀ᵐ X ∂T.toMeasure, Tendsto (fun k => F k X) atTop (𝓝 (f X)) := by
  let u := SimpleFunc.approxOn id (measurable_id : Measurable (id : ℝ → ℝ))
    univ 0 (mem_univ _)
  choose G hG he using fun k : ℕ => simple_approx T hf (u k)
    (show 0 < (2⁻¹ : ℝ≥0∞)^k from pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
  have ht := (tsum_le_tsum (f := fun k => T.toMeasure {X | G k X ≠ u k (f X)})
      (g := fun k => (2⁻¹ : ℝ≥0∞)^k) he).trans_eq ENNReal.tsum_geometric_two
  let v := fun x : ℝ => max a (min b x)
  have hv : Continuous v := continuous_const.max (continuous_const.min continuous_id)
  refine ⟨fun k X => v (G k X), fun k => (hG k).map hv,
    fun k X => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ?_⟩
  filter_upwards [hb, ae_eventually_notMem (ne_top_of_le_ne_top (by norm_num) ht)] with X hX heX
  have hu : Tendsto (fun k => u k (f X)) atTop (𝓝 (f X)) :=
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ (0 : ℝ))
      (subset_closure (mem_univ (f X)))
  have h := (hv.tendsto _).comp (hu.congr' (heX.mono fun _ he' => (not_not.mp he').symm))
  have eq : v (f X) = f X := by simp [v, min_eq_right hX.2, max_eq_right hX.1]
  rw [eq] at h
  exact h


/-- Same bound and convergence in both evaluations of a slab test. -/
structure SlabLimit (P : State) (r : Field → Field) (U : Set Space)
    (f : Field → ℝ) (F : ℕ → Field → ℝ) : Prop where
  cyl : ∀ k, Cyl U (F k)
  bound : ∃ B : ℝ, (∀ X, |f X| ≤ B) ∧ ∀ k X, |F k X| ≤ B
  original : ∀ᵐ X ∂P.toMeasure, Tendsto (fun k => F k X) atTop (𝓝 (f X))
  rotated : ∀ᵐ X ∂P.toMeasure, Tendsto (fun k => F k (r X)) atTop (𝓝 (f (r X)))

theorem slabApprox (P : State) {r : Field → Field} (hr : Measurable r)
    (hf : Measurable[regionSigma U] f) {B : ℝ} (hb : ∀ X, |f X| ≤ B) :
    ∃ F : ℕ → Field → ℝ, SlabLimit P r U f F ∧ (∀ k X, |F k X| ≤ B) := by
  let T : State := ⟨(2 : ℝ≥0∞)⁻¹ • (P.toMeasure + P.toMeasure.map r), by
    constructor
    rw [smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hB := (abs_nonneg _).trans (hb 0)
  obtain ⟨F, hF, hbF, hlim⟩ := clipped T hf (neg_le_self hB)
    (ae_of_all _ fun X => abs_le.mp (hb X))
  have hlim' : ∀ᵐ X ∂P.toMeasure + P.toMeasure.map r,
      Tendsto (fun k => F k X) atTop (𝓝 (f X)) :=
    (Measure.ae_ennreal_smul_measure_iff (c := (2 : ℝ≥0∞)⁻¹) (by norm_num)).mp hlim
  obtain ⟨ho, hr'⟩ := ae_add_measure_iff.mp hlim'
  have hb' := fun k X => abs_le.mpr (hbF k X)
  exact ⟨F, ⟨hF, ⟨B, hb, hb'⟩, ho, ae_of_ae_map hr.aemeasurable hr'⟩, hb'⟩

private theorem bounded_mean {F : ℕ → Field → ℝ} {B : ℝ}
    (hm : ∀ k, Measurable (F k)) (hb : ∀ k X, |F k X| ≤ B)
    (hl : ∀ᵐ X ∂P.toMeasure, Tendsto (fun k => F k X) atTop (𝓝 (f X))) :
    Tendsto (fun k => mean P (F k)) atTop (𝓝 (mean P f)) :=
  tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun k => (hm k).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hb k X)) hl

private theorem square_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |(x - y)^2| ≤ (a + b)^2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hx hy)) _

/-- Mean square convergence under the original and rotated laws, stated
with the rotated law pulled back to the original probability space. -/
theorem SlabLimit.l2 {F : ℕ → Field → ℝ} {r : Field → Field}
    (hF : SlabLimit P r U f F) (hr : Measurable r) (hf : Measurable f) :
    Tendsto (fun k => mean P (fun X => (F k X - f X)^2)) atTop (𝓝 0) ∧
    Tendsto (fun k => mean P (fun X => (F k (r X) - f (r X))^2)) atTop (𝓝 0) := by
  obtain ⟨B, hb, hb'⟩ := hF.bound
  have zero : mean P (fun _ => 0) = 0 := by simp [mean]
  rw [← zero]
  constructor
  · refine bounded_mean (B := (B+B)^2) (fun k => (((hF.cyl k).measurable.sub hf).pow_const 2))
      (fun k X => square_bound (hb' k X) (hb X)) ?_
    filter_upwards [hF.original] with X hX
    simpa using (hX.sub_const (f X)).pow 2
  · refine bounded_mean (B := (B+B)^2)
      (fun k => ((((hF.cyl k).measurable.comp hr).sub (hf.comp hr)).pow_const 2))
      (fun k X => square_bound (hb' k (r X)) (hb (r X))) ?_
    filter_upwards [hF.rotated] with X hX
    simpa using (hX.sub_const (f (r X))).pow 2


/-- The same convergence in Mathlib's L² seminorm for the sum of the two
laws. The sum is taken before selecting the approximating cylinders. -/
theorem SlabLimit.l2_sum {F : ℕ → Field → ℝ} {r : Field → Field}
    (hF : SlabLimit P r U f F) (hr : Measurable r) (hf : Measurable f) :
    Tendsto (fun k => eLpNorm (F k - f) 2 (P.toMeasure + P.toMeasure.map r)) atTop (𝓝 0) := by
  obtain ⟨B, hb, hb'⟩ := hF.bound
  have hmem (k : ℕ) (μ : Measure Field) [IsFiniteMeasure μ] : MemLp (F k - f) 2 μ := by
    refine MemLp.of_bound ((hF.cyl k).measurable.sub hf).aestronglyMeasurable
      (B+B) (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hb' k X) (hb X))
  obtain ⟨ho, hu⟩ := hF.l2 hr hf
  have h := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto _).comp (ho.add hu))
  rw [add_zero, Real.sqrt_zero, ENNReal.ofReal_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [(hmem k _).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    integral_add_measure (hmem k P.toMeasure).integrable_sq
      (hmem k (P.toMeasure.map r)).integrable_sq]
  rw [integral_map hr.aemeasurable (hmem k (P.toMeasure.map r)).integrable_sq.aestronglyMeasurable]
  simp only [Function.comp_apply, Real.sqrt_eq_rpow, one_div, mean, Pi.sub_apply]

/-- Pull back the derivative of the joint marginal. No absolute continuity
on observations outside the annulus is needed. -/
def density (P Q : State) (U : Set Space) (X : Field) : ℝ :=
  ((marginal P U).rnDeriv (marginal Q U) (observe U X)).toReal

theorem measurable_density (P Q : State) (U : Set Space) :
    Measurable[regionSigma U] (density P Q U) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp
    (show Measurable[regionSigma U] (observe U) from Measurable.of_comap_le le_rfl)

theorem density_bound (hd : Dominated P Q c R A) :
    ∀ᵐ X ∂Q.toMeasure, density P Q (annulus c R) X ∈ Icc 0 (Real.exp (A * R^2)) := by
  let W := annulus c R
  have : IsProbabilityMeasure (marginal Q W) := by unfold marginal; infer_instance
  have hle : (marginal P W).rnDeriv (marginal Q W) ≤ᵐ[marginal Q W]
      fun _ => ENNReal.ofReal (Real.exp (A * R^2)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s _ _ => ?_
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le _).trans (hd s)
  filter_upwards [ae_of_ae_map (measurable_observe W).aemeasurable hle] with X hX
  exact ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.ofReal_ne_top hX).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)⟩

theorem mean_density (hd : Dominated P Q c R A)
    (hf : Measurable[regionSigma (annulus c R)] f) :
    mean Q (fun X => density P Q (annulus c R) X * f X) = mean P f := by
  let W := annulus c R
  have : IsProbabilityMeasure (marginal Q W) := by unfold marginal; infer_instance
  have : IsProbabilityMeasure (marginal P W) := by unfold marginal; infer_instance
  have ha : marginal P W ≪ marginal Q W :=
    (Measure.absolutelyContinuous_of_le hd).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  obtain ⟨v, hv, rfl⟩ := hf.exists_eq_measurable_comp
  have he := integral_toReal_rnDeriv_mul (f := v) ha
  refine Eq.trans ?_ (he.trans ?_)
  · exact (integral_map (μ := Q.toMeasure) (measurable_observe W).aemeasurable
      (((Measure.measurable_rnDeriv (marginal P W) (marginal Q W)).ennreal_toReal.mul
        hv).aestronglyMeasurable)).symm
  · exact integral_map (measurable_observe W).aemeasurable hv.aestronglyMeasurable

/-- An admissible nonnegative bounded continuous annular tilt. -/
structure Weight (U : Set Space) (H : ℝ) (w : Field → ℝ) : Prop where
  cyl : Cyl U w
  range : ∀ X, w X ∈ Icc 0 (Real.exp H)

theorem Weight.abs_le {H : ℝ} (hw : Weight U H f) (X : Field) : |f X| ≤ Real.exp H := by
  rw [abs_of_nonneg (hw.range X).1]
  exact (hw.range X).2

/-- L¹ approximation of the joint density and convergence of every bounded
local weighted mean. The same approximating sequence works for all tests. -/
theorem densityApprox (hd : Dominated P Q c R A) :
    ∃ w : ℕ → Field → ℝ, (∀ k, Weight (annulus c R) (A * R^2) (w k)) ∧
      Tendsto (fun k => mean Q (fun X => |w k X - density P Q (annulus c R) X|)) atTop (𝓝 0) ∧
      Tendsto (fun k => mean Q (w k)) atTop (𝓝 1) ∧
      ∀ f, Measurable[regionSigma (annulus c R)] f → (∃ a, ∀ X, |f X| ≤ a) →
        Tendsto (fun k => mean Q (fun X => w k X * f X)) atTop (𝓝 (mean P f)) := by
  let W := annulus c R
  let H := A * R^2
  obtain ⟨w, hw, hb, hl⟩ := clipped Q (measurable_density P Q W) (Real.exp_pos _).le
    (density_bound hd)
  have hw' : ∀ k, Weight W H (w k) := fun k => ⟨hw k, hb k⟩
  have htest : ∀ f, Measurable[regionSigma W] f → (∃ a, ∀ X, |f X| ≤ a) →
      Tendsto (fun k => mean Q (fun X => w k X * f X)) atTop (𝓝 (mean P f)) := by
    rintro f hf ⟨a, ha⟩
    rw [← mean_density hd hf]
    refine bounded_mean (B := Real.exp H * a)
      (fun k => (hw k).measurable.mul (hf.mono (regionSigma_le _) le_rfl))
      (fun k X => ?_) ?_
    · rw [abs_mul]
      exact mul_le_mul ((hw' k).abs_le X) (ha X) (abs_nonneg _) (Real.exp_pos _).le
    filter_upwards [hl] with X hX
    exact hX.mul_const _
  refine ⟨w, hw', ?_, ?_, htest⟩
  · have hm := (measurable_density P Q W).mono (regionSigma_le W) le_rfl
    have hz : mean Q (fun _ => 0) = 0 := by simp [mean]
    rw [← hz]
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp H + Real.exp H)
      (fun k => ((hw k).measurable.sub hm).abs.aestronglyMeasurable) (integrable_const _)
      (fun k => ?_) ?_
    · filter_upwards [density_bound hd] with X hX
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add ((hw' k).abs_le X)
        ((abs_of_nonneg hX.1).trans_le hX.2))
    filter_upwards [hl] with X hX
    simpa using (hX.sub_const (density P Q W X)).abs
  · simpa [mean] using htest (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩


/-- Each ring count has its own normalized reference law Λ/z. The lift
records physical first-copy smears. Its coordinates off the observation
annulus are arbitrary, for instance zero. -/
structure RingLaw where
  Ω : Type
  [space : MeasurableSpace Ω]
  law : ProbabilityMeasure Ω
  lift : Ω → Field
  measurable : Measurable lift

attribute [instance] RingLaw.space

open scoped Classical in
/-- Padding is just a convenient coordinate convention. The normalized
ring law need only supply smears supported in the specified region. -/
def pad (U : Set Space) (Y : Inside U) (s : Test) : ℝ :=
  if hs : s ∈ regionTests U then Y ⟨s, hs⟩ else 0

theorem measurable_pad (U : Set Space) : Measurable (pad U) := by
  apply Measurable.of_eval
  intro s
  by_cases hs : s ∈ regionTests U
  · simp only [pad, dite_eq_left hs]
    exact measurable_pi_apply (⟨s, hs⟩ : ↥(regionTests U))
  · simp only [pad, dite_eq_right hs]
    exact measurable_const

@[simp] theorem observe_pad (U : Set Space) (Y : Inside U) : observe U (pad U Y) = Y := by
  funext s
  simp [observe, pad, s.property]

def RingLaw.ofBulk {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {Y : Ω → Inside U} (hY : Measurable Y) : RingLaw where
  Ω := Ω
  law := μ
  lift := pad U ∘ Y
  measurable := (measurable_pad U).comp hY

@[simp] theorem RingLaw.ofBulk_smear {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {Y : Ω → Inside U} (hY : Measurable Y) (ω : Ω) (s : ↥(regionTests U)) :
    (RingLaw.ofBulk μ hY).lift ω s.val = Y ω s :=
  congrFun (observe_pad U (Y ω)) s

theorem preimage_annulus (c : E) (a : O) (R : ℝ) :
    move a (c - a c) ⁻¹' annulus c R = annulus c R := by
  ext x
  simp only [annulus, mem_preimage, mem_ofPred_eq, rotated_dist]

/-- A rotated smear is still one of the physical annular smears, so
the arbitrary coordinates introduced by padding never enter the test. -/
def rotatedSmear (c : E) (a : O) (R : ℝ) (s : ↥(regionTests (annulus c R))) :
    ↥(regionTests (annulus c R)) :=
  ⟨pull a (c - a c) s.val, by
    simpa only [preimage_annulus] using Transport.pull_mem a (c - a c) s.property⟩

theorem RingLaw.ofBulk_rotated {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {Y : Ω → Inside (annulus c R)} (hY : Measurable Y) (a : O) (ω : Ω)
    (s : ↥(regionTests (annulus c R))) :
    rotate c a ((RingLaw.ofBulk μ hY).lift ω) s.val = Y ω (rotatedSmear c a R s) :=
  RingLaw.ofBulk_smear μ hY ω (rotatedSmear c a R s)

def RingLaw.eval (r : RingLaw) (f : Field → ℝ) :=
  ∫ ω, f (r.lift ω) ∂r.law.toMeasure

/-- Ordinary weak convergence of the finite observation vectors, tested
by arbitrary bounded continuous functions. A finite index allows repeats. -/
def WeakOn (r : ℕ → RingLaw) (Q : State) (U : Set Space) : Prop :=
  ∀ (ι : Type) (_ : Fintype ι) (s : ι → ↥(regionTests U)) (u : (ι → ℝ) → ℝ),
    Continuous u → (∃ B, ∀ x, |u x| ≤ B) →
    Tendsto (fun m => (r m).eval (fun X => u (fun i => X (s i).val))) atTop
      (𝓝 (mean Q (fun X => u (fun i => X (s i).val))))

variable {r : ℕ → RingLaw} {H : ℝ} {w : Field → ℝ}

theorem WeakOn.test (hr : WeakOn r Q U) (hf : Cyl U f)
    {B : ℝ} (hb : ∀ X, |f X| ≤ B) :
    Tendsto (fun m => (r m).eval f) atTop (𝓝 (mean Q f)) := by
  obtain ⟨ι, m, s, u, hu, rfl⟩ := hf
  let v := fun x => max (-B) (min B (u x))
  have hB := (abs_nonneg _).trans (hb 0)
  have he : (fun X : Field => v (fun i => X (s i).val)) =
      fun X => u (fun i => X (s i).val) := by
    funext X
    exact (congrArg (max (-B)) (min_eq_right (abs_le.mp (hb X)).2)).trans
      (max_eq_right (abs_le.mp (hb X)).1)
  have hlim := hr ι m s v (continuous_const.max (continuous_const.min hu))
    ⟨B, fun _ => abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_left _ _)⟩⟩
  rw [he] at hlim
  exact hlim

namespace RingLaw

variable (L : RingLaw)

def ratio (w : Field → ℝ) (ω : L.Ω) := w (L.lift ω) / L.eval w

theorem measurable_ratio (hw : Weight U H w) : Measurable (L.ratio w) :=
  (hw.cyl.measurable.comp L.measurable).div_const _

theorem ratio_nonneg (hw : Weight U H w) (hp : 0 < L.eval w) (ω : L.Ω) :
    0 ≤ L.ratio w ω := div_nonneg (hw.range _).1 hp.le

/-- The normalized tilt on the very same path space. -/
def tilt (hw : Weight U H w) (hp : 0 < L.eval w) : ProbabilityMeasure L.Ω :=
  ⟨L.law.toMeasure.withDensity (fun ω => ENNReal.ofReal (L.ratio w ω)), by
    have hi : Integrable (fun ω => w (L.lift ω)) L.law.toMeasure :=
      Integrable.of_bound (hw.cyl.measurable.comp L.measurable).aestronglyMeasurable
        (Real.exp H) (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hw.abs_le _))
    have hi' : Integrable (L.ratio w) L.law.toMeasure := hi.div_const _
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ (L.ratio_nonneg hw hp))]
    unfold ratio
    rw [integral_div, show (∫ ω, w (L.lift ω) ∂L.law.toMeasure) = L.eval w from rfl,
      div_self hp.ne', ENNReal.ofReal_one]⟩

theorem tilt_eval (hw : Weight U H w) (hp : 0 < L.eval w) (f : Field → ℝ) :
    (∫ ω, f (L.lift ω) ∂(L.tilt hw hp).toMeasure) =
      L.eval (fun X => w X * f X) / L.eval w := by
  change (∫ ω, f (L.lift ω) ∂L.law.toMeasure.withDensity
    (fun ω => ENNReal.ofReal (L.ratio w ω))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (L.measurable_ratio hw).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold eval
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    dsimp only
    rw [ENNReal.toReal_ofReal (L.ratio_nonneg hw hp ω), smul_eq_mul, ratio, div_mul_eq_mul_div]
    rfl

open InformationTheory

/-- The log likelihood is integrable even if the tilt vanishes. Only
continuity of x log x at zero is used to control the negative part. -/
theorem tilt_entropy (hw : Weight U H w) (hp : 0 < L.eval w)
    (hM : 1/2 ≤ L.eval w) :
    klDiv (L.tilt hw hp).toMeasure L.law.toMeasure ≠ ∞ ∧
    (klDiv (L.tilt hw hp).toMeasure L.law.toMeasure).toReal ≤ H + Real.log 2 := by
  let μ := (L.tilt hw hp).toMeasure
  let ν := L.law.toMeasure
  have ha : μ ≪ ν := withDensity_absolutelyContinuous _ _
  have hratio : ∀ᵐ ω ∂ν, (μ.rnDeriv ν ω).toReal ∈ Icc 0 (Real.exp (H + Real.log 2)) := by
    have he : μ.rnDeriv ν =ᵐ[ν] fun ω => ENNReal.ofReal (L.ratio w ω) :=
      Measure.rnDeriv_withDensity ν (L.measurable_ratio hw).ennreal_ofReal
    filter_upwards [he] with ω hω
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [hω, ENNReal.toReal_ofReal (L.ratio_nonneg hw hp ω), Real.exp_add,
      Real.exp_log (by norm_num : (0:ℝ) < 2), ratio, div_le_iff₀ hp]
    exact (hw.range _).2.trans (by nlinarith [Real.exp_pos H])
  have hi : Integrable (llr μ ν) μ := by
    rw [← integrable_rnDeriv_mul_log_iff ha]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.exp (H + Real.log 2))).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    refine Integrable.of_bound ?_ C (hratio.mono fun ω hω => hC _ hω)
    exact (Real.continuous_mul_log.measurable.comp
      (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable
  refine ⟨klDiv_ne_top ha hi, ?_⟩
  rw [toReal_klDiv_of_measure_eq ha (by simp [μ, ν])]
  calc
    _ ≤ ∫ _ : L.Ω, H + Real.log 2 ∂μ := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [exp_llr_of_ac μ ν ha, ha.ae_le hratio] with ω he hω
      exact Real.exp_le_exp.mp (he.trans_le hω.2)
    _ = _ := by simp [μ]

end RingLaw


/-- A finite list of bounded continuous cylinder tests on the open slabs.
Only the indices 0 through n matter. -/
def CylinderSlabs (c : E) (R : ℝ) (n : ℕ) (F : ℕ → Field → ℝ) : Prop :=
  ∀ j ≤ n, Cyl (slab c R n j) (F j) ∧ ∃ B, ∀ X, |F j X| ≤ B

def sineTest (c : E) (a : O) (t : ℝ) (F : ℕ → Field → ℝ) (j : ℕ) (X : Field) :=
  Real.sin (t * (F j (rotate c a X) - F j X))

def stepTest (F : ℕ → Field → ℝ) (j : ℕ) (X : Field) := (F (j+1) X - F j X)^2

/-- Sum after taking each signed expectation. -/
def totals (n : ℕ) (c : E) (a : O) (t : ℝ) (F : ℕ → Field → ℝ)
    (e : (Field → ℝ) → ℝ) : ℝ × ℝ :=
  (∑ j ∈ Finset.range n, |e (sineTest c a t F j)|,
   ∑ j ∈ Finset.range n, e (stepTest F j))

variable {F : ℕ → Field → ℝ} {a : O}

theorem CylinderSlabs.sine (hF : CylinderSlabs c R n F) (hR : 0 < R)
    (hn : 0 < n) (hj : j < n) (a : O) (t : ℝ) :
    Cyl (annulus c R) (sineTest c a t F j) ∧ ∃ B, ∀ X, |sineTest c a t F j X| ≤ B := by
  have h := (hF j hj.le).1
  refine ⟨?_, 1, fun _ => Real.abs_sin_le_one _⟩
  exact ((h.rotateSlab a).combine (v := fun x y => Real.sin (t * (x-y))) h
    (Real.continuous_sin.comp (continuous_const.mul (continuous_fst.sub continuous_snd)))).mono
    (slab_subset hR hn hj.le)

theorem CylinderSlabs.step (hF : CylinderSlabs c R n F) (hR : 0 < R)
    (hn : 0 < n) (hj : j < n) :
    Cyl (annulus c R) (stepTest F j) ∧ ∃ B, ∀ X, |stepTest F j X| ≤ B := by
  obtain ⟨h₁, B₁, hb₁⟩ := hF (j+1) hj
  obtain ⟨h₂, B₂, hb₂⟩ := hF j hj.le
  refine ⟨?_, (B₁+B₂)^2, fun X => square_bound (hb₁ X) (hb₂ X)⟩
  exact (h₁.mono (slab_subset hR hn hj)).combine (v := fun x y => (x-y)^2)
    (h₂.mono (slab_subset hR hn hj.le)) ((continuous_fst.sub continuous_snd).pow 2)

theorem CylinderSlabs.totals_limit (hF : CylinderSlabs c R n F) (hR : 0 < R)
    (hn : 0 < n) {e : ℕ → (Field → ℝ) → ℝ} {e' : (Field → ℝ) → ℝ}
    (he : ∀ h, Cyl (annulus c R) h → (∃ B, ∀ X, |h X| ≤ B) →
      Tendsto (fun k => e k h) atTop (𝓝 (e' h))) :
    Tendsto (fun k => totals n c a t F (e k)) atTop (𝓝 (totals n c a t F e')) := by
  unfold totals
  refine Tendsto.prodMk_nhds (tendsto_finsetSum _ fun j hj => ?_)
    (tendsto_finsetSum _ fun j hj => ?_)
  · have hs := hF.sine hR hn (Finset.mem_range.mp hj) a t
    exact (he _ hs.1 hs.2).abs
  · have hs := hF.step hR hn (Finset.mem_range.mp hj)
    exact he _ hs.1 hs.2

/-- Approximate all slabs simultaneously. Almost sure convergence under
the two laws gives both the L² statement above and convergence of the
signed-sine and squared-increment statistics by bounded convergence. -/
theorem testsApprox (P : State) (a : O) (t : ℝ) (hF : OnSlabs c R n F) :
    ∃ G : ℕ → ℕ → Field → ℝ, (∀ k, CylinderSlabs c R n (G k)) ∧
      (∀ j ≤ n, SlabLimit P (rotate c a) (slab c R n j) (F j) (fun k => G k j)) ∧
      Tendsto (fun k => totals n c a t (G k) (mean P)) atTop
        (𝓝 (totals n c a t F (mean P))) := by
  have hr : Measurable (rotate c a) := measurable_act _ _
  have hs : ∀ j, ∃ T, j ≤ n → SlabLimit P (rotate c a) (slab c R n j) (F j) T := by
    intro j
    by_cases hj : j ≤ n
    · obtain ⟨hm, B, hb⟩ := hF j hj
      obtain ⟨T, hT, _⟩ := slabApprox P hr hm hb
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose T hT using hs
  refine ⟨fun k j => T j k, ?_, hT, ?_⟩
  · intro k j hj
    obtain ⟨B, _, hb⟩ := (hT j hj).bound
    exact ⟨(hT j hj).cyl k, B, hb k⟩
  unfold totals
  refine Tendsto.prodMk_nhds (tendsto_finsetSum _ fun j hj => ?_)
    (tendsto_finsetSum _ fun j hj => ?_)
  · have hs := hT j (Finset.mem_range.mp hj).le
    apply Tendsto.abs
    refine bounded_mean (B := 1) (fun k => ?_) (fun _ _ => Real.abs_sin_le_one _) ?_
    · have hm := (hs.cyl k).measurable
      exact (measurable_const.mul ((hm.comp hr).sub hm)).sin
    filter_upwards [hs.original, hs.rotated] with X ho hu
    exact (Real.continuous_sin.tendsto _).comp ((hu.sub ho).const_mul t)
  · have hj' := Finset.mem_range.mp hj
    have h₁ := hT (j+1) hj'
    have h₂ := hT j hj'.le
    obtain ⟨B₁, _, hb₁⟩ := h₁.bound
    obtain ⟨B₂, _, hb₂⟩ := h₂.bound
    refine bounded_mean (B := (B₁+B₂)^2)
      (fun k => (((h₁.cyl k).measurable.sub (h₂.cyl k).measurable).pow_const 2))
      (fun k X => square_bound (hb₁ k X) (hb₂ k X)) ?_
    filter_upwards [h₁.original, h₂.original] with X hX hY
    exact (hX.sub hY).pow 2


/-- Finite transfer input. For each fixed cylinder tilt and fixed list
of cylinder tests the threshold may depend on the tests, n, t and w.
The signed sine evaluates the rotated physical field, encoding the
intertwining of the lift and first-copy rotation. -/
def Transfer (r : ℕ → RingLaw) (c : E) (g : ℝ → O) (R b : ℝ) : Prop :=
  ∀ n, 0 < n → ∀ t : ℝ, 0 < t → ∀ F, CylinderSlabs c R n F →
    ∀ (H : ℝ) (w : Field → ℝ) (hw : Weight (annulus c R) H w),
      ∀ᶠ m in atTop, ∀ hp : 0 < (r m).eval w,
        let L := r m
        let ν := (L.tilt hw hp).toMeasure
        ∃ (z : ℝ) (d : Chain.Data ν n (angle n) t z),
          -Real.log z ≤ b * R^2 ∧
          d.entropy = (InformationTheory.klDiv ν L.law.toMeasure).toReal ∧
          (∀ i : Fin n, d.s i =
            ∫ ω, sineTest c (g (angle n)) t F i.val (L.lift ω) ∂ν) ∧
          ∀ i : Fin (n+1), d.F i =ᵐ[ν] F i.val ∘ L.lift

/-- Pairs realized by one actual finite chain within the two budgets. -/
def records (n : ℕ) (t H K : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : ProbabilityMeasure Ω)
      (z : ℝ) (d : Chain.Data ν.toMeasure n (angle n) t z),
    -Real.log z ≤ K ∧ d.entropy ≤ H + Real.log 2 ∧ p = (d.sine, d.increments)}

/-- Ratio of expectations, used only at positive normalizers. -/
def normalized (e : (Field → ℝ) → ℝ) (w h : Field → ℝ) :=
  e (fun X => w X * h X) / e w

theorem Transfer.eventually_records (hT : Transfer r c g R b) (hn : 0 < n) (ht : 0 < t)
    (hF : CylinderSlabs c R n F) (hw : Weight (annulus c R) H w) :
    ∀ᶠ m in atTop, 1/2 ≤ (r m).eval w →
      totals n c (g (angle n)) t F (normalized (r m).eval w) ∈ records n t H (b * R^2) := by
  filter_upwards [hT n hn t ht F hF H w hw] with m hm
  intro hM
  have hp : 0 < (r m).eval w := lt_of_lt_of_le (by norm_num) hM
  obtain ⟨z, d, hz, hd, hs, hi⟩ := hm hp
  refine ⟨(r m).Ω, (r m).space, (r m).tilt hw hp, z, d, hz,
    hd.trans_le ((r m).tilt_entropy hw hp hM).2, ?_⟩
  refine Prod.ext ?_ ?_
  · change (∑ j ∈ Finset.range n, |normalized (r m).eval w
      (sineTest c (g (angle n)) t F j)|) = d.sine
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs i, (r m).tilt_eval hw hp]
    rfl
  · change (∑ j ∈ Finset.range n, normalized (r m).eval w (stepTest F j)) = d.increments
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    unfold normalized
    rw [← (r m).tilt_eval hw hp]
    apply integral_congr_ae
    filter_upwards [hi i.succ, hi i.castSucc] with ω h₁ h₂
    rw [h₁, h₂, sq_abs]
    rfl

theorem WeakOn.normalizer (hr : WeakOn r Q U) (hw : Weight U H w)
    (hm : 1/2 < mean Q w) : ∀ᶠ m in atTop, 1/2 ≤ (r m).eval w :=
  (hr.test hw.cyl hw.abs_le).eventually (le_mem_nhds hm)

theorem WeakOn.normalized_limit (hr : WeakOn r Q U) (hw : Weight U H w)
    (hm : 0 < mean Q w) (hf : Cyl U f) (hb : ∃ B, ∀ X, |f X| ≤ B) :
    Tendsto (fun m => normalized (r m).eval w f) atTop (𝓝 (normalized (mean Q) w f)) := by
  obtain ⟨B, hb⟩ := hb
  have hprod (X : Field) : |w X * f X| ≤ Real.exp H * B := by
    rw [abs_mul]
    exact mul_le_mul (hw.abs_le X) (hb X) (abs_nonneg _) (Real.exp_pos _).le
  exact (hr.test (hw.cyl.mul hf) hprod).div (hr.test hw.cyl hw.abs_le) hm.ne'

/-- First limit, for a fixed continuous density approximation and fixed
slab cylinders. Only finite lists of smears enter this limit. -/
theorem closure_tilt (hR : 0 < R) (hr : WeakOn r Q (annulus c R))
    (hT : Transfer r c g R b) (hn : 0 < n) (ht : 0 < t)
    (hF : CylinderSlabs c R n F) (hw : Weight (annulus c R) H w) (hm : 1/2 < mean Q w) :
    totals n c (g (angle n)) t F (normalized (mean Q) w) ∈ closure (records n t H (b * R^2)) := by
  have h0 : 0 < mean Q w := lt_trans (by norm_num) hm
  refine mem_closure_of_tendsto
    (hF.totals_limit (e := fun m => normalized (r m).eval w) hR hn
      (fun _ hf hb => hr.normalized_limit hw h0 hf hb)) ?_
  filter_upwards [hT.eventually_records hn ht hF hw, hr.normalizer hw hm] with m h₁ h₂
  exact h₁ h₂


/-- Second limit, removing the density approximation under Q. -/
theorem closure_cylinders (hR : 0 < R) (hr : WeakOn r Q (annulus c R))
    (hT : Transfer r c g R b) (hd : Dominated P Q c R A)
    (hn : 0 < n) (ht : 0 < t) (hF : CylinderSlabs c R n F) :
    totals n c (g (angle n)) t F (mean P) ∈ closure (records n t (A * R^2) (b * R^2)) := by
  obtain ⟨w, hw, _, hnorm, hlim⟩ := densityApprox hd
  have htest (h : Field → ℝ) (hh : Cyl (annulus c R) h) (hb : ∃ B, ∀ X, |h X| ≤ B) :
      Tendsto (fun k => normalized (mean Q) (w k) h) atTop (𝓝 (mean P h)) := by
    have hv := (hlim h hh.localMeasurable hb).div hnorm one_ne_zero
    rw [div_one] at hv
    exact hv
  refine isClosed_closure.mem_of_tendsto
    (hF.totals_limit (e := fun k => normalized (mean Q) (w k)) hR hn htest) ?_
  filter_upwards [hnorm.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with k hk
  exact closure_tilt hR hr hT hn ht hF (hw k) hk

/-- Third limit, removing the slab approximations under P. The two errors
are obtained from the same chain by taking a ball in the product metric. -/
theorem approx (hR : 0 < R) (hr : WeakOn r Q (annulus c R))
    (hT : Transfer r c g R b) (hd : Dominated P Q c R A)
    (hn : 0 < n) (ht : 0 < t) (hF : OnSlabs c R n F) :
    Chain.Approx P c g R A b n F t := by
  obtain ⟨G, hG, _, hlim⟩ := testsApprox P (g (angle n)) t hF
  have h : totals n c (g (angle n)) t F (mean P) ∈
      closure (records n t (A * R^2) (b * R^2)) :=
    isClosed_closure.mem_of_tendsto hlim
      (Eventually.of_forall fun k => closure_cylinders hR hr hT hd hn ht (hG k))
  intro ε hε
  obtain ⟨p, ⟨Ω, m, ν, z, d, hz, he, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp h ε hε
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  refine ⟨Ω, m, ν, z, d, hz, he, hdist.1.le, ?_⟩
  rw [abs_sub_comm]
  exact hdist.2.le

/-- Section 24, weak-limit passage. No uniformity in the number of slabs,
the phase parameter, the tests or the tilts is required. -/
theorem approximations (hR : 0 < R) (hr : WeakOn r Q (annulus c R))
    (hT : Transfer r c g R b) : Chain.Approximations Q c g R b := by
  intro P A _ hd n hn F hF t ht
  exact approx hR hr hT hd hn ht hF


/-- The same weak convergence hypothesis in the topology of probability
measures, with a literal finite list of supported tests. -/
def WeakLists (r : ℕ → RingLaw) (Q : State) (U : Set Space) : Prop :=
  ∀ (d : ℕ) (s : Fin d → ↥(regionTests U)),
    Tendsto (fun m => (r m).law.map (fun ω i => (r m).lift ω (s i).val)) atTop
      (𝓝 (Q.map (fun X i => X (s i).val)))

theorem WeakLists.weakOn (hr : WeakLists r Q U) : WeakOn r Q U := by
  rintro ι m s u hu ⟨B, hb⟩
  let e := Fintype.equivFin ι
  let v := fun y : Fin (Fintype.card ι) → ℝ => u (fun i => y (e i))
  have hv : Continuous v := hu.comp (continuous_pi fun i => continuous_apply (e i))
  have h := ProbabilityMeasure.tendsto_integral_of_continuous_of_norm_le B hv
    (fun y => (Real.norm_eq_abs _).trans_le (hb _)) (hr _ (s ∘ e.symm))
  have hmap {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
      (Y : Ω → Field) (hY : Measurable Y) :
      (∫ y, v y ∂(μ.map (fun ω i => Y ω ((s ∘ e.symm) i).val)).toMeasure) =
        ∫ ω, u (fun i => Y ω (s i).val) ∂μ.toMeasure := by
    have hm : Measurable (fun ω i => Y ω ((s ∘ e.symm) i).val) :=
      Measurable.of_eval fun i => (measurable_pi_apply _).comp hY
    rw [ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable hv.aestronglyMeasurable]
    simp [v]
  rw [show (∫ y, v y ∂(Q.map (fun X i => X ((s ∘ e.symm) i).val)).toMeasure) =
    mean Q (fun X => u (fun i => X (s i).val)) from hmap Q id measurable_id] at h
  exact h.congr' (Eventually.of_forall fun k => hmap (r k).law (r k).lift (r k).measurable)

theorem WeakLists.approximations (hr : WeakLists r Q (annulus c R)) (hR : 0 < R)
    (hT : Transfer r c g R b) : Chain.Approximations Q c g R b :=
  Ordered.WeakSlabs.approximations hR hr.weakOn hT

end Ordered.WeakSlabs
end
