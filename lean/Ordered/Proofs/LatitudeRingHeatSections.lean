-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatKernel
public import Ordered.Proofs.LatitudeRingHeatLift

/-! Sections of a norm limit of graph heat operators. Half-time norm convergence makes the sections of the embedded kernels Cauchy in the square mean. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

section One
variable {ι : Type*} [Fintype ι] {G : Mesh ι} (Q : Cells μ G)

/-- Section of the embedded heat kernel at a point. -/
def slice (t : ℝ) (x : X) : Lp ℝ 2 μ :=
  √(Q.density (Q.site x)) • up Q (G.kernel t (Q.site x))

theorem slice_ae (t : ℝ) (x : X) : ⇑(slice Q t x) =ᵐ[μ] fun y => (Q.embedded t).val (x,y) := by
  filter_upwards [Lp.coeFn_smul (√(Q.density (Q.site x))) (up Q (G.kernel t (Q.site x))),
    lift_ae Q (G.kernel t (Q.site x))] with y a b
  unfold slice
  rw [a, Pi.smul_apply, up_apply, b, smul_eq_mul]
  change _ = √(Q.density (Q.site x)) * G.kernel t (Q.site x) (Q.site y) * √(Q.density (Q.site y))
  ring

theorem slice_meas (t : ℝ) : StronglyMeasurable (slice Q t) := by
  classical
  have he : slice Q t = fun x => ∑ i, ({y | Q.site y = i} : Set X).indicator
      (fun _ => √(Q.density i) • up Q (G.kernel t i)) x := by
    funext x
    simp [slice, indicator]
  rw [he]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    stronglyMeasurable_const.indicator (Q.measurable i)

theorem slice_sq (h : G.Valid) {t B D : ℝ} (hB : ∀ i, G.kernel (t+t) i i ≤ B)
    (hD : ∀ i, Q.density i ≤ D) (x : X) : ‖slice Q t x‖^2 ≤ D*B := by
  have hd := (Q.density_pos h (Q.site x)).le
  rw [slice, norm_smul, mul_pow, up_norm Q h, Real.norm_eq_abs, sq_abs, sq_sqrt hd]
  have he : G.L2sq (G.kernel t (Q.site x)) = G.kernel (t+t) (Q.site x) (Q.site x) := by
    rw [← h.kernel_semi]
    exact Finset.sum_congr rfl fun j _ => by rw [h.kernel_symm t j]; ring
  have hn : 0 ≤ G.L2sq (G.kernel t (Q.site x)) := h.mass_nn fun _ => sq_nonneg _
  rw [he] at hn ⊢
  exact mul_le_mul (hD _) (hB _) hn (hd.trans (hD _))

theorem slice_apply (h : G.Valid) (t : ℝ) (g : Lp ℝ 2 μ) :
    ⇑(heatOp Q t g) =ᵐ[μ] fun x => ⟪slice Q t x, g⟫ := by
  have h1 := heat_represents Q h t g (Lp.memLp g)
  rw [Lp.toLp_coeFn] at h1
  refine h1.trans (ae_of_all _ fun x => ?_)
  dsimp only
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [slice_ae Q t x] with y hy
  rw [hy, Real.inner_apply]

end One

theorem lp_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] {G : ∀ n, Mesh (I n)} (Q : ∀ n, Cells μ (G n))

theorem slice_distance (n m : ℕ) (t : ℝ) (x : X) : ‖slice (Q n) t x - slice (Q m) t x‖^2 =
    ∫ y, (((Q n).embedded t).diff ((Q m).embedded t)).val (x,y)^2 ∂μ := by
  rw [Heat.Kernel.sq_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (slice (Q n) t x) (slice (Q m) t x), slice_ae (Q n) t x,
    slice_ae (Q m) t x] with y a b c
  rw [a, Pi.sub_apply, b, c]
  rfl

theorem size_half (hv : ∀ n, (G n).Valid) (n m : ℕ) {t M : ℝ}
    (hM : ∀ n, ((Q n).embedded (t/2)).size μ ≤ M) :
    (((Q n).embedded t).diff ((Q m).embedded t)).size μ ≤
      4*M*‖heatOp (Q n) (t/2) - heatOp (Q m) (t/2)‖^2 := by
  have h1 := Heat.Kernel.size_double _ _
    ((heat_represents (Q n) (hv n) (t/2)).difference (heat_represents (Q m) (hv m) (t/2)))
  have e (n : ℕ) : (((Q n).embedded (t/2)).mix ((Q n).embedded (t/2)) μ).val =
      ((Q n).embedded t).val := by
    rw [(Q n).embedded_mix (hv n), add_halves]
  have e2 : ((((Q n).embedded (t/2)).mix ((Q n).embedded (t/2)) μ).diff
      (((Q m).embedded (t/2)).mix ((Q m).embedded (t/2)) μ)).size μ =
      (((Q n).embedded t).diff ((Q m).embedded t)).size μ := by
    unfold Heat.Kernel.size Heat.Kernel.diff
    dsimp only
    rw [e n, e m]
  rw [e2] at h1
  refine h1.trans ?_
  have := mul_le_mul_of_nonneg_left (add_le_add (hM n) (hM m))
    (show 0 ≤ 2*‖heatOp (Q n) (t/2) - heatOp (Q m) (t/2)‖^2 by positivity)
  linarith

/-- The limit operator has bounded square integrable sections. -/
theorem sections_limit (hv : ∀ n, (G n).Valid) {t B D M : ℝ}
    (hB : ∀ n i, (G n).kernel (t+t) i i ≤ B) (hD : ∀ n i, (Q n).density i ≤ D)
    (hM : ∀ n, ((Q n).embedded (t/2)).size μ ≤ M) {A A' : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hA' : Tendsto (fun n => heatOp (Q n) (t/2)) atTop (𝓝 A'))
    (hA : Tendsto (fun n => heatOp (Q n) t) atTop (𝓝 A)) :
    ∃ k C, Sections A k C := by
  have hb (n : ℕ) (x : X) : ‖slice (Q n) t x‖ ≤ √(D*B) :=
    Real.le_sqrt_of_sq_le (slice_sq (Q n) (hv n) (hB n) (hD n) x)
  have hm (n : ℕ) : MemLp (slice (Q n) t) 2 μ :=
    MemLp.of_bound (slice_meas (Q n) t).aestronglyMeasurable _ (ae_of_all _ (hb n))
  let F (n : ℕ) : Lp (Lp ℝ 2 μ) 2 μ := (hm n).toLp _
  have hM0 : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans (hM 0)
  have hd (n m : ℕ) : ‖F n - F m‖^2 ≤ 4*M*‖heatOp (Q n) (t/2) - heatOp (Q m) (t/2)‖^2 := by
    refine le_trans (le_of_eq ?_) (size_half Q hv n m hM)
    rw [lp_norm_sq, Heat.Kernel.size,
      integral_prod _ ((((Q n).embedded t).diff ((Q m).embedded t)).sq_int μ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F n) (F m), (hm n).coeFn_toLp, (hm m).coeFn_toLp] with x a b c
    rw [a, Pi.sub_apply, b, c, slice_distance Q]
  have hc : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have h1 := Metric.cauchySeq_iff.mp hA'.cauchySeq (ε/(2*√(M+1))) (by positivity)
    obtain ⟨N,hN⟩ := h1
    refine ⟨N, fun n hn m hm' => ?_⟩
    have h2 := hN n hn m hm'
    rw [dist_eq_norm] at h2 ⊢
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    refine (hd n m).trans_lt ?_
    have h3 : ‖heatOp (Q n) (t/2) - heatOp (Q m) (t/2)‖^2 ≤ (ε/(2*√(M+1)))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2.le 2
    rw [div_pow, mul_pow, sq_sqrt (by linarith)] at h3
    calc _ ≤ 4*M*(ε^2/(2^2*(M+1))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ε^2*(M/(M+1)) := by field_simp; ring
      _ < ε^2*1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith))
          (by positivity)
      _ = _ := mul_one _
  obtain ⟨k,hk⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨k, √(D*B), Lp.stronglyMeasurable k, ?_, fun g => ?_⟩
  · obtain ⟨s,-,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hk).exists_seq_tendsto_ae
    have ha : ∀ᵐ x ∂μ, ∀ n, F n x = slice (Q n) t x := ae_all_iff.mpr fun n => (hm n).coeFn_toLp
    filter_upwards [hs, ha] with x a b
    refine le_of_tendsto a.norm (Eventually.of_forall fun n => ?_)
    rw [b]
    exact hb _ x
  · let L := (innerSL ℝ g).compLpL 2 μ
    have h1 (n : ℕ) : L (F n) = heatOp (Q n) t g := by
      apply Lp.ext
      filter_upwards [(innerSL ℝ g).coeFn_compLpL (F n), (hm n).coeFn_toLp,
        slice_apply (Q n) (hv n) t g] with x a b c
      rw [a, c, b, innerSL_apply_apply, real_inner_comm]
    have h2 : Tendsto (fun n => L (F n)) atTop (𝓝 (L k)) := (L.continuous.tendsto k).comp hk
    have h3 : Tendsto (fun n => L (F n)) atTop (𝓝 (A g)) := by
      simp only [h1]
      exact ((ContinuousLinearMap.apply ℝ _ g).continuous.tendsto A).comp hA
    rw [tendsto_nhds_unique h3 h2]
    filter_upwards [(innerSL ℝ g).coeFn_compLpL k] with x a
    rw [a, innerSL_apply_apply, real_inner_comm]
end Ordered.Charts.RingHeat
end
