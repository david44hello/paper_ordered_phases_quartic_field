-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoPolar
public import Mathlib.Topology.UniformSpace.Uniformizable

/-! Cell averages converge when the cells become small in the image of a map which
determines the function. On the double annulus the map is the Euclidean point and the copy. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts

namespace Cells

variable {X Z : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [LocallyCompactSpace Z]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] {M : ∀ n, Mesh (I n)} (L : ∀ n, Cells μ (M n))

/-- One comparison function with small oscillation on the cells suffices. -/
theorem avg_close {ι : Type*} [Fintype ι] {G : Mesh ι} (Q : Cells μ G) (h : G.Valid) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {η : ℝ}
    (ho : ∀ x y, Q.site y = Q.site x → ‖g y - g x‖ ≤ η) :
    (∫ x, ‖Q.avg f (Q.site x) - f x‖ ∂μ) ≤ 2*(∫ x, ‖f x - g x‖ ∂μ) + μ.real univ*η := by
  have iu := Q.integrable_step (Q.avg f)
  have iv := Q.integrable_step (Q.avg g)
  have hc := Q.contraction h hf hg
  have hm : (∫ x, ‖Q.avg f (Q.site x) - f x‖ ∂μ) ≤
      ∫ x, ((‖Q.avg f (Q.site x) - Q.avg g (Q.site x)‖ + η) + ‖f x - g x‖) ∂μ := by
    refine integral_mono (iu.sub hf).norm
      (((iu.sub iv).norm.add (integrable_const η)).add (hf.sub hg).norm) fun x => ?_
    have h1 := Q.approx h hg x (ho x)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (Q.avg f (Q.site x)) (Q.avg g (Q.site x)) (f x)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Q.avg g (Q.site x)) (g x) (f x)
    rw [norm_sub_rev (g x)] at h3
    change ‖Q.avg f (Q.site x) - f x‖ ≤
      (‖Q.avg f (Q.site x) - Q.avg g (Q.site x)‖ + η) + ‖f x - g x‖
    linarith
  refine hm.trans ?_
  have e1 := integral_add ((iu.sub iv).norm.add (integrable_const η)) (hf.sub hg).norm
  have e2 := integral_add (iu.sub iv).norm (integrable_const (μ := μ) η)
  rw [integral_const,smul_eq_mul] at e2
  refine (e1.trans (congrArg (· + _) e2)).trans_le ?_
  simp only [Pi.sub_apply]
  linarith

theorem avg_along (h : ∀ n, (M n).Valid) {Φ : X → Z} (hΦ : Measurable Φ)
    (hs : ∀ r > 0, ∀ᶠ n in atTop, ∀ x y, (L n).site x = (L n).site y → dist (Φ x) (Φ y) < r)
    {f : X → ℝ} (hf : Integrable f μ) {φ : Z → ℝ} (hφ : Measurable φ) (he : f =ᵐ[μ] φ ∘ Φ) :
    Converges μ (fun n x => (L n).avg f ((L n).site x)) f := by
  have hi : Integrable φ (μ.map Φ) :=
    (integrable_map_measure hφ.aestronglyMeasurable hΦ.aemeasurable).mpr (hf.congr he)
  have ht : Tendsto (fun n => ∫ x, ‖(L n).avg f ((L n).site x) - f x‖ ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g,hk,hd,hg,hgi⟩ := hi.exists_hasCompactSupport_integral_sub_le
      (show 0 < ε/4 by positivity)
    have hgi' : Integrable (g ∘ Φ) μ :=
      (integrable_map_measure hg.aestronglyMeasurable hΦ.aemeasurable).mp hgi
    have hd' : (∫ x, ‖f x - (g ∘ Φ) x‖ ∂μ) ≤ ε/4 := by
      refine le_trans (le_of_eq ?_) hd
      refine Eq.trans ?_ (integral_map hΦ.aemeasurable
        (hφ.sub hg.measurable).norm.aestronglyMeasurable).symm
      refine integral_congr_ae ?_
      filter_upwards [he] with x hx
      rw [hx]
      rfl
    let η := ε / (4*(μ.real univ + 1))
    have hu : 0 ≤ μ.real univ := measureReal_nonneg
    have hη : 0 < η := by unfold η; positivity
    have hb : μ.real univ*η < ε/4 := by
      unfold η
      field_simp
      linarith
    obtain ⟨r,hr,hc⟩ := Metric.uniformContinuous_iff.mp
      (hk.uniformContinuous_of_continuous hg) η hη
    filter_upwards [hs r hr] with n hn
    have hh := (L n).avg_close (h n) hf hgi' (η := η) fun x y hy => by
      rw [← dist_eq_norm]
      exact (hc (hn y x hy)).le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    linarith
  refine ⟨fun n => (L n).step _,tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_⟩
  have ht' := ht.div_const ε
  rw [zero_div] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => measureReal_nonneg) fun n => ?_
  simp only [dist_eq_norm]
  rw [le_div_iff₀ hε,mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((L n).integrable_step _).sub hf).norm ε

/-- A function on a set of full measure factors through an injective measurable map. -/
theorem factor {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
    [MeasurableSpace Z] [StandardBorelSpace Z] {Φ : X → Z} (hΦ : Measurable Φ) {S : Set X}
    (hS : MeasurableSet S) (hi : InjOn Φ S) (hm : ∀ᵐ x ∂μ, x ∈ S) {f : X → ℝ}
    (hf : Measurable f) : ∃ φ : Z → ℝ, Measurable φ ∧ f =ᵐ[μ] φ ∘ Φ := by
  have hs := hS.standardBorel
  have he : MeasurableEmbedding (fun x : S => Φ x.val) :=
    (hΦ.comp measurable_subtypeVal).measurableEmbedding fun x y h =>
      Subtype.ext (hi x.property y.property h)
  obtain ⟨φ,hφ,h⟩ := he.exists_measurable_extend (hf.comp measurable_subtypeVal)
    (fun _ => ⟨0⟩)
  exact ⟨φ,hφ,hm.mono fun x hx => (congrFun h ⟨x,hx⟩).symm⟩

end Cells

end Ordered.Charts
end
