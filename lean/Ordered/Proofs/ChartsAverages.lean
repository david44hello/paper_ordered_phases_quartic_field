-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsRows
public import Ordered.Proofs.ChartsGreen
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Exterior base coefficients by cell averages
The partitions need
not be nested and the limiting remainder need only be integrable.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set

namespace Ordered.Charts

namespace Cells

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {ι : Type*} [Fintype ι] {G : Mesh ι} (Q : Cells μ G)

def fiber (i : ι) := {x | Q.site x = i}

def avg (f : X → ℝ) (i : ι) := (∫ x in Q.fiber i, f x ∂μ) / μ.real (Q.fiber i)

omit [IsFiniteMeasure μ] [Fintype ι] in
theorem pos (h : G.Valid) (i : ι) : 0 < μ.real (Q.fiber i) := by
  refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ?_)
  intro he
  have hm : G.w i = Q.density i * μ.real (Q.fiber i) := Q.mass i
  rw [he, mul_zero] at hm
  exact (h.pos i).ne' hm

theorem integrable_step (F : ι → ℝ) : Integrable (fun x => F (Q.site x)) μ := by
  rw [Q.expansion]
  exact integrable_finsetSum _ fun i _ => (integrable_const _).indicator (Q.measurable i)

omit [IsFiniteMeasure μ] in
theorem split_integral {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i, ∫ x in Q.fiber i, f x ∂μ := by
  classical
  have he : f = (fun x => ∑ i, (Q.fiber i).indicator f x) := by
    funext x
    rw [Finset.sum_eq_single_of_mem (Q.site x) (Finset.mem_univ _)]
    · simp [fiber]
    · intro j _ hne
      exact Set.indicator_of_notMem (show x ∉ Q.fiber j from Ne.symm hne) _
  calc
    _ = ∫ x, ∑ i, (Q.fiber i).indicator f x ∂μ := congrArg (integral μ) he
    _ = _ := by
      erw [integral_finsetSum _ (fun i _ => hf.indicator (Q.measurable i))]
      exact Finset.sum_congr rfl fun i _ => integral_indicator (Q.measurable i)

theorem contraction (h : G.Valid) {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, ‖Q.avg f (Q.site x) - Q.avg g (Q.site x)‖ ∂μ) ≤ ∫ x, ‖f x - g x‖ ∂μ := by
  erw [Q.split_integral ((Q.integrable_step (Q.avg f)).sub (Q.integrable_step (Q.avg g))).norm,
    Q.split_integral (hf.sub hg).norm]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = ∫ _x in Q.fiber i, ‖Q.avg f i - Q.avg g i‖ ∂μ := by
      apply setIntegral_congr_fun (Q.measurable i)
      intro x hx
      simp only [Pi.sub_apply, show Q.site x = i from hx]
    _ = ‖∫ x in Q.fiber i, f x - g x ∂μ‖ := by
      rw [setIntegral_const, smul_eq_mul, avg, avg, ← sub_div,
        integral_sub hf.integrableOn hg.integrableOn, norm_div, Real.norm_of_nonneg (Q.pos h i).le]
      have hp := Q.pos h i
      field_simp
    _ ≤ _ := norm_integral_le_integral_norm _

omit [Fintype ι] in
theorem approx (h : G.Valid) {f : X → ℝ} (hf : Integrable f μ)
    (x : X) {η : ℝ} (hη : ∀ y, Q.site y = Q.site x → ‖f y - f x‖ ≤ η) :
    ‖Q.avg f (Q.site x) - f x‖ ≤ η := by
  let i := Q.site x
  have he := norm_setIntegral_le_of_norm_le_const (μ := μ)
    (f := fun y => f y - f x) (measure_lt_top μ (Q.fiber i)) hη
  rw [integral_sub hf.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul] at he
  have hp := Q.pos h i
  change ‖Q.avg f i - f x‖ ≤ η
  rw [avg, div_sub' hp.ne', norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  exact he

omit [Fintype ι] in
theorem avg_bound (h : G.Valid) {f : X → ℝ} {M : ℝ} (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) (i : ι) :
    ‖Q.avg f i‖ ≤ M := by
  have hp := Q.pos h i
  rw [avg, norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  exact norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) (ae_restrict_of_ae hb)

variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [μ.WeaklyRegular]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] {M : ∀ n, Mesh (I n)}
  (L : ∀ n, Cells μ (M n))

def Shrinking :=
  ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ x y, (L n).site x = (L n).site y → dist x y < r

theorem avg_L1 (h : ∀ n, (M n).Valid) (hs : Shrinking L)
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x, ‖(L n).avg f ((L n).site x) - f x‖ ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hi⟩ := hf.exists_boundedContinuous_integral_sub_le
    (show 0 < ε/4 by positivity)
  let η := ε / (4 * (μ.real univ + 1))
  have hη : 0 < η := by unfold η; positivity
  have hb : μ.real univ * η < ε/4 := by
    have hu : 0 ≤ μ.real univ := measureReal_nonneg
    unfold η
    field_simp
    linarith
  obtain ⟨r, hr, hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) η hη
  filter_upwards [hs r hr] with n hn
  have ha : ∀ x, ‖(L n).avg g ((L n).site x) - g x‖ ≤ η := by
    intro x
    apply (L n).approx (h n) hi
    intro y hy
    rw [← dist_eq_norm]
    exact (hc (hn y x hy)).le
  have hnn : 0 ≤ ∫ x, ‖(L n).avg f ((L n).site x) - f x‖ ∂μ :=
    integral_nonneg (fun _ => norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have iu := (L n).integrable_step ((L n).avg f)
  have iv := (L n).integrable_step ((L n).avg g)
  calc
    _ ≤ ∫ x, (‖(L n).avg f ((L n).site x) - (L n).avg g ((L n).site x)‖ +
        η + ‖f x - g x‖) ∂μ := by
      apply integral_mono (iu.sub hf).norm (((iu.sub iv).norm.add (integrable_const η)).add
        (hf.sub hi).norm)
      intro x
      simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs]
      have hh := ha x
      simp only [Real.norm_eq_abs] at hh
      linarith [abs_sub_le ((L n).avg f ((L n).site x)) ((L n).avg g ((L n).site x)) (g x),
        abs_sub_le ((L n).avg f ((L n).site x)) (g x) (f x), abs_sub_comm (g x) (f x)]
    _ < ε := by
      erw [integral_add ((iu.sub iv).norm.add (integrable_const η)) (hf.sub hi).norm,
        integral_add (iu.sub iv).norm (integrable_const η), integral_const, smul_eq_mul]
      simp only [Pi.sub_apply]
      linarith [(L n).contraction (h n) hf hi]

theorem avg_limit (h : ∀ n, (M n).Valid) (hs : Shrinking L)
    {f : X → ℝ} (hf : Integrable f μ) :
    Converges μ (fun n x => (L n).avg f ((L n).site x)) f := by
  refine ⟨fun n => (L n).step _, tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_⟩
  have ht := (avg_L1 L h hs hf).div_const ε
  rw [zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg)
  intro n
  simp only [dist_eq_norm]
  rw [le_div_iff₀ hε, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((L n).integrable_step _).sub hf).norm ε

end Cells

end Ordered.Charts
