-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsLimit
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Row integrals of products and local differences of cubes
Use Hölder and Vitali
on the common product space before integrating out the second vertex.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Ordered.Charts

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Strong kernel convergence, using pointwise measurable representatives. -/
structure Strong (μ : Measure X) (p : ℝ≥0∞) (u : ℕ → X → ℝ) (v : X → ℝ) : Prop where
  meas : ∀ n, Measurable (u n)
  mem : ∀ n, MemLp (u n) p μ
  limit : MemLp v p μ
  norm : Tendsto (fun n => eLpNorm (u n - v) p μ) atTop (𝓝 0)

namespace Strong

variable {p : ℝ≥0∞} {u v a : ℕ → X → ℝ} {f g b : X → ℝ}

theorem conv (hu : Strong μ p u f) (hp : p ≠ 0) : Converges μ u f :=
  ⟨hu.meas, tendstoInMeasure_of_tendsto_eLpNorm hp hu.norm⟩

theorem ui (hu : Strong μ p u f) (hp : 1 ≤ p) (ht : p ≠ ∞) : UnifIntegrable u p μ :=
  unifIntegrable_of_tendsto_Lp hp ht hu.mem hu.limit hu.norm

/-- Going from a product kernel to its row integral is a contraction on L¹. -/
theorem rows [SFinite μ] [SFinite ν] {k : ℕ → X × Y → ℝ} {K : X × Y → ℝ}
    (hk : Strong (μ.prod ν) 1 k K) :
    Strong μ 1 (fun n x => ∫ y, k n (x,y) ∂ν) (fun x => ∫ y, K (x,y) ∂ν) := by
  have hn := fun n => memLp_one_iff_integrable.mp (hk.mem n)
  have hK := memLp_one_iff_integrable.mp hk.limit
  refine ⟨fun n => (hk.meas n).stronglyMeasurable.integral_prod_right'.measurable,
    fun n => memLp_one_iff_integrable.mpr (hn n).integral_prod_left,
    memLp_one_iff_integrable.mpr hK.integral_prod_left, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hk.norm (fun _ => bot_le)
  intro n
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm
      ((hn n).integral_prod_left.sub hK.integral_prod_left).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm ((hn n).sub hK).aestronglyMeasurable,
    lintegral_prod _ ((hn n).sub hK).aestronglyMeasurable.eNorm]
  simp only [Pi.sub_apply]
  rw [← lintegral_fn_integral_sub (fun x : ℝ => ‖x‖ₑ) (hn n) hK]
  exact lintegral_mono fun _ => eNorm_integral_le_lintegral_eNorm _

variable [IsFiniteMeasure μ]

theorem prod (hu : Strong μ 2 u f) (hv : Strong μ 2 v g) :
    Strong μ 1 (fun n x => u n x * v n x) (fun x => f x * g x) := by
  have hc := (hu.conv (by norm_num)).mul (hv.conv (by norm_num))
  have hl : MemLp (fun x => f x * g x) 1 μ := hu.limit.mul hv.limit
  have hi : UnifIntegrable (fun n x => u n x * v n x) 1 μ := by
    rw [unifIntegrable_iff_tendsto]
    have ht := ENNReal.Tendsto.mul
      (unifIntegrable_iff_tendsto.mp (hu.ui (by norm_num) (by norm_num)))
      (.inr ENNReal.zero_ne_top)
      (unifIntegrable_iff_tendsto.mp (hv.ui (by norm_num) (by norm_num)))
      (.inr ENNReal.zero_ne_top)
    rw [zero_mul] at ht
    refine tendsto_nhds_bot_mono ht (Eventually.of_forall fun ε => ?_)
    refine iSup_le fun n => iSup_le fun s => iSup_le fun hs => iSup_le fun he => ?_
    refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := u n) (f := v n)
      (μ := μ.restrict s) (p := 2) (q := 2) (r := 1) zero_lt_one).trans ?_
    exact mul_le_mul' (le_iSup_of_le n (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le he le_rfl))))
      (le_iSup_of_le n (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le he le_rfl))))
  exact ⟨hc.meas, fun n => (hu.mem n).mul (hv.mem n), hl,
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num)
      (fun n => (hc.meas n).aestronglyMeasurable) hl hi hc.lim⟩

/-- A uniformly bounded factor need only converge in measure. -/
theorem weight (hu : Strong μ 1 u f) (ha : Converges μ a b) {M : ℝ}
    (hM : ∀ n, ∀ᵐ x ∂μ, |a n x| ≤ M) :
    Strong μ 1 (fun n x => a n x * u n x) (fun x => b x * f x) := by
  have hc := ha.mul (hu.conv one_ne_zero)
  have hb : ∀ᵐ x ∂μ, |b x| ≤ M := by
    obtain ⟨s, -, hs⟩ := ha.lim.exists_seq_tendsto_ae
    filter_upwards [hs, ae_all_iff.mpr hM] with x hx hx'
    exact le_of_tendsto hx.abs (Eventually.of_forall fun n => hx' (s n))
  have bound : ∀ n, MemLp (a n) ∞ μ :=
    fun n => MemLp.of_bound (ha.meas n).aestronglyMeasurable M (by simpa using hM n)
  have hl : MemLp (fun x => b x * f x) 1 μ :=
    (MemLp.of_bound (p := ∞)
      (ha.lim.aestronglyMeasurable (fun n => (ha.meas n).aestronglyMeasurable))
        M (by simpa using hb)).mul hu.limit
  have hi : UnifIntegrable (fun n x => a n x * u n x) 1 μ := by
    rw [unifIntegrable_iff_tendsto]
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
      (unifIntegrable_iff_tendsto.mp (hu.ui le_rfl (by norm_num))) (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    refine tendsto_nhds_bot_mono ht (Eventually.of_forall fun ε => ?_)
    refine iSup_le fun n => iSup_le fun s => iSup_le fun hs => iSup_le fun he => ?_
    refine (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := a n) (f := u n)
      (μ := μ.restrict s) 1 zero_lt_one).trans ?_
    refine mul_le_mul' ?_ (le_iSup_of_le n (le_iSup_of_le s
      (le_iSup_of_le hs (le_iSup_of_le he le_rfl))))
    rw [eLpNorm_exponent_top (bound n).aestronglyMeasurable.restrict]
    apply eLpNormEssSup_le_of_ae_bound
    simpa using ae_restrict_of_ae (s := s) (hM n)
  exact ⟨hc.meas, fun n => (bound n).mul (hu.mem n), hl,
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num)
      (fun n => (hc.meas n).aestronglyMeasurable) hl hi hc.lim⟩

theorem add (hu : Strong μ 1 u f) (hv : Strong μ 1 v g) :
    Strong μ 1 (fun n x => u n x + v n x) (fun x => f x + g x) := by
  have hc := (hu.conv one_ne_zero).add (hv.conv one_ne_zero)
  exact ⟨hc.meas, fun n => (hu.mem n).add (hv.mem n), hu.limit.add hv.limit,
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num)
      (fun n => (hc.meas n).aestronglyMeasurable) (hu.limit.add hv.limit)
      ((hu.ui le_rfl (by norm_num)).add (hv.ui le_rfl (by norm_num))) hc.lim⟩

/-- Difference of cubes on a region where the two Green kernels have
bounded difference. No L³ estimate is required for either kernel. -/
theorem cube_difference (hu : Strong μ 2 u f) (hv : Strong μ 2 v g) {M : ℝ}
    (hM : ∀ n, ∀ᵐ x ∂μ, |u n x - v n x| ≤ M) :
    Strong μ 1 (fun n x => u n x ^ 3 - v n x ^ 3) (fun x => f x ^ 3 - g x ^ 3) := by
  have h := (((hu.prod hu).add (hu.prod hv)).add (hv.prod hv)).weight
    ((hu.conv (by norm_num)).sub (hv.conv (by norm_num))) hM
  rw [show (fun n x => u n x ^ 3 - v n x ^ 3) = fun n x =>
      (u n x - v n x) * (u n x * u n x + u n x * v n x + v n x * v n x) by
        funext n x; ring,
    show (fun x => f x ^ 3 - g x ^ 3) = fun x =>
      (f x - g x) * (f x * f x + f x * g x + g x * g x) by funext x; ring]
  exact h

end Strong

/-- A finite measurable partition with graph mass given by density
times cell mass. This also allows graph volume to equal cell volume. -/
structure Cells (μ : Measure X) {ι : Type*} (G : Mesh ι) where
  site : X → ι
  density : ι → ℝ
  measurable : ∀ i, MeasurableSet {x | site x = i}
  mass : ∀ i, G.w i = density i * μ.real {x | site x = i}

namespace Cells

variable {ι : Type*} {G : Mesh ι} (Q : Cells μ G) [Fintype ι]

theorem expansion (F : ι → ℝ) :
    (fun x => F (Q.site x)) = fun x =>
      ∑ i, ({y | Q.site y = i} : Set X).indicator (fun _ => F i) x := by
  classical
  funext x
  simp [indicator]

theorem step (F : ι → ℝ) : Measurable (fun x => F (Q.site x)) := by
  rw [Q.expansion F]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (Q.measurable i)

theorem sum_eq [IsFiniteMeasure μ] (F : ι → ℝ) :
    (∫ x, Q.density (Q.site x) * F (Q.site x) ∂μ) = ∑ i, G.w i * F i := by
  rw [Q.expansion (fun i => Q.density i * F i)]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_const (Q.density i * F i)).indicator (Q.measurable i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (Q.measurable i), setIntegral_const, Q.mass, smul_eq_mul]
  ring

end Cells

namespace Cells

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] {G : ∀ n, Mesh (I n)}
  (Q : ∀ n, Cells μ (G n))

def kernel (U : ∀ n, I n → I n → ℝ) (n : ℕ) (x : X × X) :=
  U n ((Q n).site x.1) ((Q n).site x.2)

def second (a : ∀ n, I n → ℝ) (n : ℕ) (x : X × X) :=
  (Q n).density ((Q n).site x.2) * a n ((Q n).site x.2)

variable [IsFiniteMeasure μ] {ρ : Measure X} [IsFiniteMeasure ρ]
  {U V : ∀ n, I n → I n → ℝ} {u v : X × X → ℝ}

/-- A weighted row of two kernels, in particular the diagonal of the
resolvent identity. The first variable can be restricted to a chart. -/
theorem product_rows (hU : Strong (ρ.prod μ) 2 (kernel Q U) u)
    (hV : Strong (ρ.prod μ) 2 (kernel Q V) v)
    {a : ∀ n, I n → ℝ} {b : X × X → ℝ} {M : ℝ}
    (ha : Converges (ρ.prod μ) (second Q a) b)
    (hb : ∀ n, ∀ᵐ x ∂ρ.prod μ, |second Q a n x| ≤ M) :
    Converges ρ (fun n x => ∑ j, (G n).w j * U n ((Q n).site x) j *
      (a n j * V n ((Q n).site x) j))
      (fun x => ∫ y, b (x,y) * (u (x,y) * v (x,y)) ∂μ) := by
  refine ((((hU.prod hV).weight ha hb).rows).conv one_ne_zero).congr ?_ (fun _ => rfl)
  intro n x
  convert (Q n).sum_eq (fun j => a n j * (U n ((Q n).site x) j * V n ((Q n).site x) j)) using 1
  · apply integral_congr_ae
    filter_upwards with y
    unfold second kernel
    ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

/-- Local change from K³ to C³, or from E³ to C³ on an exact cubic
ball. The two kernels can already include a common spatial cutoff. -/
theorem cube_rows (hU : Strong (ρ.prod μ) 2 (kernel Q U) u)
    (hV : Strong (ρ.prod μ) 2 (kernel Q V) v)
    {M B : ℝ} (hd : ∀ n, ∀ᵐ x ∂ρ.prod μ, |kernel Q U n x - kernel Q V n x| ≤ M)
    (ha : Converges (ρ.prod μ) (second Q (fun _ _ => 1)) (fun _ => 1))
    (hb : ∀ n, ∀ᵐ x ∂ρ.prod μ, |second Q (fun _ _ => 1) n x| ≤ B) :
    Converges ρ (fun n x => (G n).row (U n) 1 ((Q n).site x) -
      (G n).row (V n) 1 ((Q n).site x))
      (fun x => ∫ y, u (x,y)^3 - v (x,y)^3 ∂μ) := by
  refine ((((hU.cube_difference hV hd).weight ha hb).rows).conv one_ne_zero).congr ?_
    (fun _ => by simp)
  intro n x
  simp only [second, kernel, mul_one, Mesh.row, Pi.one_apply]
  rw [(Q n).sum_eq (fun j => U n ((Q n).site x) j ^ 3 - V n ((Q n).site x) j ^ 3)]
  simp [mul_sub, Finset.sum_sub_distrib]

/-- Weighted cubes at fixed positive heat cutoff. The coefficient may
depend on both sites, in particular it can be k_i − k_j. -/
theorem weighted_rows (hU : Strong (ρ.prod μ) 2 (kernel Q U) u)
    {a : ∀ n, I n → I n → ℝ} {b : X × X → ℝ} {M : ℝ}
    (ha : Converges (ρ.prod μ)
      (fun n x => (Q n).density ((Q n).site x.2) * kernel Q a n x * kernel Q U n x)
      (fun x => b x * u x))
    (hb : ∀ n, ∀ᵐ x ∂ρ.prod μ,
      |(Q n).density ((Q n).site x.2) * kernel Q a n x * kernel Q U n x| ≤ M) :
    Converges ρ (fun n x => ∑ j, (G n).w j * a n ((Q n).site x) j *
      U n ((Q n).site x) j ^ 3)
      (fun x => ∫ y, b (x,y) * u (x,y)^3 ∂μ) := by
  refine ((((hU.prod hU).weight ha hb).rows).conv one_ne_zero).congr ?_ ?_
  · intro n x
    convert (Q n).sum_eq (fun j => a n ((Q n).site x) j * U n ((Q n).site x) j ^ 3) using 1
    · apply integral_congr_ae
      filter_upwards with y
      unfold kernel
      ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  · intro x
    apply integral_congr_ae
    filter_upwards with y
    ring

/-- A fixed-cutoff L² limit suffices, with a cutoff-dependent supremum
and small tails in the actual weighted rows. No convergence is assumed
for the untruncated integrals. -/
theorem displacement_limit (U : ∀ n, I n → I n → ℝ)
    (a : ∀ n, I n → I n → ℝ) (b : X × X → ℝ) (target : X → ℝ)
    (ha : Converges (ρ.prod μ)
      (fun n x => (Q n).density ((Q n).site x.2) * kernel Q a n x) b)
    (hcut : ∀ η > (0 : ℝ), ∃ (T : ∀ n, I n → I n → ℝ) (t : X × X → ℝ) (M : ℝ),
      Strong (ρ.prod μ) 2 (kernel Q T) t ∧
      (∀ n, ∀ᵐ x ∂ρ.prod μ,
        |(Q n).density ((Q n).site x.2) * kernel Q a n x * kernel Q T n x| ≤ M) ∧
      (∀ᶠ n in atTop, ∀ i,
        ∑ j, |(G n).w j * a n i j * (U n i j ^ 3 - T n i j ^ 3)| ≤ η) ∧
      (∀ x, |target x - ∫ y, b (x,y) * t (x,y)^3 ∂μ| ≤ η)) :
    Converges ρ (fun n x => ∑ j, (G n).w j * a n ((Q n).site x) j *
      U n ((Q n).site x) j ^ 3) target := by
  apply Converges.remove_tail (fun n => (Q n).step
    (fun i => ∑ j, (G n).w j * a n i j * U n i j ^ 3))
  intro η hη
  obtain ⟨T, t, M, ht, hb, hn, h⟩ := hcut η hη
  refine ⟨_, _, (weighted_rows Q ht (ha.mul (ht.conv (by norm_num))) hb).lim, ?_, h⟩
  filter_upwards [hn] with n hn'
  intro x
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (hn' _)

end Cells

end Ordered.Charts
