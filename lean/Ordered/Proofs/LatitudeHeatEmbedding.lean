-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatProfiles
public import Ordered.Proofs.ChartsKernel

/-!
# The cell embedding of the heat kernel
The factors on both
sides are the square roots of the cell density. The estimates are then
transferred to the ordinary cell kernels used in the cube rows.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Topology Ordered.Thermal
open scoped ENNReal

namespace Ordered.Charts

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem Converges.bounded_strong [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : Converges μ f g)
    {M : ℝ} (hb : ∀ n, ∀ x, |f n x| ≤ M) :
    Strong μ 2 f g := by
  have he : ∀ᵐ x ∂μ, ‖g x‖ ≤ M := by
    obtain ⟨s, -, hs⟩ := hf.lim.exists_seq_tendsto_ae
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs]
    exact le_of_tendsto hx.abs (Eventually.of_forall fun n => hb (s n) x)
  have hu : UnifIntegrable f 2 μ := by
    have hc := unifIntegrable_const (ι := ℕ) (p := 2) (by norm_num) (by norm_num)
      (memLp_const (μ := μ) M)
    refine hc.ae_mono (fun n => (hf.meas n).aestronglyMeasurable)
      (fun n => ae_of_all _ fun x => ?_)
    simp only [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hb n x).trans (le_abs_self _))
  have hg : MemLp g 2 μ := MemLp.of_bound
    (hf.lim.aestronglyMeasurable (fun n => (hf.meas n).aestronglyMeasurable)) M he
  exact ⟨hf.meas, fun n => MemLp.of_bound (hf.meas n).aestronglyMeasurable M
    (ae_of_all _ fun x => by simpa using hb n x), hg,
    tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by norm_num)
      (fun n => (hf.meas n).aestronglyMeasurable) hg hu hf.lim⟩

namespace Cells

variable {ι : Type*} [Fintype ι] {G : Mesh ι} (Q : Cells μ G)

omit [Fintype ι] in
theorem density_pos (h : G.Valid) (i : ι) : 0 < Q.density i := by
  have he := h.pos i
  rw [Q.mass] at he
  exact pos_of_mul_pos_left he measureReal_nonneg

theorem measurable_pair (K : ι → ι → ℝ) :
    Measurable (fun p : X × X => K (Q.site p.1) (Q.site p.2)) := by
  classical
  have he : (fun p : X × X => K (Q.site p.1) (Q.site p.2)) =
      fun p => ∑ i, ({z : X × X | Q.site z.1 = i} : Set (X × X)).indicator
        (fun z => K i (Q.site z.2)) p := by
    funext x
    simp [Set.indicator]
  rw [he]
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((Q.step (K i)).comp measurable_snd).indicator ((Q.measurable i).preimage measurable_fst)

def siteKernel (Q : Cells μ G) (t : ℝ) (i j : ι) :=
  sqrt (Q.density i) * G.kernel t i j * sqrt (Q.density j)

/-- Heat in the isometric embedding on the common space. -/
def embedded (t : ℝ) : Heat.Kernel X where
  val p := Q.siteKernel t (Q.site p.1) (Q.site p.2)
  meas := Q.measurable_pair _
  bound := ∑ i, ∑ j, ‖Q.siteKernel t i j‖
  le p := (Finset.single_le_sum
    (f := fun j => ‖Q.siteKernel t (Q.site p.1) j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (Q.site p.2))).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖Q.siteKernel t i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ _))

variable [IsFiniteMeasure μ]

theorem embedded_mix (h : G.Valid) (s t : ℝ) :
    ((Q.embedded s).mix (Q.embedded t) μ).val = (Q.embedded (s+t)).val := by
  funext p
  let i := Q.site p.1
  let j := Q.site p.2
  change (∫ z, Q.siteKernel s i (Q.site z) * Q.siteKernel t j (Q.site z) ∂μ) =
    Q.siteKernel (s+t) i j
  calc
    _ = ∫ z, Q.density (Q.site z) *
        (sqrt (Q.density i) * (G.kernel s i (Q.site z) * G.kernel t (Q.site z) j)
          * sqrt (Q.density j)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      unfold siteKernel
      rw [h.kernel_symm t j (Q.site z)]
      linear_combination sqrt (Q.density i) * G.kernel s i (Q.site z) *
        G.kernel t (Q.site z) j * sqrt (Q.density j) * sq_sqrt (Q.density_pos h (Q.site z)).le
    _ = _ := by
      rw [Q.sum_eq (fun k => sqrt (Q.density i) *
        (G.kernel s i k * G.kernel t k j) * sqrt (Q.density j))]
      rw [siteKernel, ← h.kernel_semi]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem embedded_trace (h : G.Valid) (s : ℝ) :
    (∫ x, (Q.embedded s).val (x,x) ∂μ) = ∑ i, G.w i * G.kernel s i i := by
  rw [← Q.sum_eq (fun i => G.kernel s i i)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [embedded, siteKernel]
  linear_combination G.kernel s (Q.site x) (Q.site x) * sq_sqrt (Q.density_pos h (Q.site x)).le

theorem size_bound [DecidableEq ι] (h : G.Valid) {A : ℝ}
    (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A)
    {M : ℝ} (hm : (∑ i, G.w i) ≤ M) {t : ℝ} (ht : 0 < t) :
    (Q.embedded t).size μ ≤ M * (A * (1 + (t+t)^(-(3:ℝ)/2))) := by
  rw [Heat.Kernel.size_diag, Q.embedded_mix h, Q.embedded_trace h]
  have ha := hp.hA₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hp.heat_bound _ (by positivity) i i) (h.pos i).le

end Cells

namespace Cells

variable [IsFiniteMeasure μ]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {H : ∀ n, Mesh (I n)} (Q : ∀ n, Cells μ (H n))

theorem raw_heat {A : ℝ} (hv : ∀ n, (H n).Valid)
    (hp : ∀ n, MarkovHeatSemigroup (H n).w (H n).matrix (H n).kernel A)
    (hd : ∀ x, Tendsto (fun n => (Q n).density ((Q n).site x)) atTop (𝓝 1))
    {s : ℝ} (hs : 0 < s) {K : X × X → ℝ}
    (he : Strong (μ.prod μ) 2 (fun n => ((Q n).embedded s).val) K) :
    Strong (μ.prod μ) 2 (kernel Q (fun n => (H n).kernel s)) K := by
  let d := fun (n : ℕ) (i j : I n) => sqrt ((Q n).density i) * sqrt ((Q n).density j)
  have hh : Converges (μ.prod μ) (kernel Q d) (fun _ => 1) := by
    apply Converges.ae (fun n => (Q n).measurable_pair (d n))
    filter_upwards with x
    simpa using! (hd x.1).sqrt.mul (hd x.2).sqrt
  have hr : Converges (μ.prod μ) (kernel Q (fun n => (H n).kernel s)) K := by
    refine ((he.conv (by norm_num)).div hh (ae_of_all _ fun _ => one_ne_zero)).congr
      (fun n x => ?_) (by simp)
    simp only [embedded, kernel, siteKernel, d]
    have ha := sqrt_pos.mpr ((Q n).density_pos (hv n) ((Q n).site x.1))
    have hb := sqrt_pos.mpr ((Q n).density_pos (hv n) ((Q n).site x.2))
    field_simp
  apply hr.bounded_strong (M := A * (1 + s^(-(3:ℝ)/2)))
  intro n x
  unfold kernel
  rw [abs_of_nonneg ((hp n).nonneg _ hs.le ..)]
  exact (hp n).heat_bound s hs ..

/-- Given operator norm convergence at half time in the integral form
`Small`, obtain precisely the strong kernel input of (gl:theorem) at
time t+t. The bound on the integrated diagonal is proved on the graph. -/
theorem kernel_limit {A M : ℝ} (hv : ∀ n, (H n).Valid)
    (hp : ∀ n, MarkovHeatSemigroup (H n).w (H n).matrix (H n).kernel A)
    (hm : ∀ n, (∑ i, (H n).w i) ≤ M)
    (hd : ∀ x, Tendsto (fun n => (Q n).density ((Q n).site x)) atTop (𝓝 1))
    {t : ℝ} (ht : 0 < t) {T : Heat.Kernel X}
    {δ : ℕ → ℝ} (hs : ∀ n, (((Q n).embedded t).diff T).Small μ (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Strong (μ.prod μ) 2 (fun n => ((Q n).embedded (t+t)).val) (T.mix T μ).val ∧
    Strong (μ.prod μ) 2 (kernel Q (fun n => (H n).kernel (t+t))) (T.mix T μ).val := by
  have hb := Heat.Kernel.strong_double hs hδ
    (fun n => (Q n).size_bound (hv n) (hp n) (hm n) ht)
  have he : (fun n => (((Q n).embedded t).mix ((Q n).embedded t) μ).val) =
      (fun n => ((Q n).embedded (t+t)).val) :=
    funext fun n => (Q n).embedded_mix (hv n) t t
  rw [he] at hb
  exact ⟨hb,raw_heat Q hv hp hd (add_pos ht ht) hb⟩

end Cells

end Ordered.Charts
