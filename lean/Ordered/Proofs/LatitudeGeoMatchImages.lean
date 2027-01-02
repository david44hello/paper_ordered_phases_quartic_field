-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoMatchChart
public import Std.Tactic.BVDecide.Normalize.Prop

/-! The sum over all time images of an integrable function on the cylinder has the same integral over one period. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux

variable {R T : ℝ}

/-- Move by m periods. -/
def turn (T : ℝ) (m : ℤ) (q : Cyl R) : Cyl R := (q.1+m*T,q.2)

theorem turn_preserving (T : ℝ) (m : ℤ) :
    MeasurePreserving (turn (R := R) T m) (cylMeasure R) (cylMeasure R) :=
  (measurePreserving_add_right volume (m*T)).prod (MeasurePreserving.id _)

theorem turn_embedding (T : ℝ) (m : ℤ) : MeasurableEmbedding (turn (R := R) T m) :=
  ((MeasurableEquiv.addRight (m*T)).prodCongr (MeasurableEquiv.refl _)).measurableEmbedding

def slab (R T : ℝ) (m : ℤ) : Set (Cyl R) := Ico (m • T) ((m+1) • T) ×ˢ univ

theorem slab_turn (T : ℝ) (m : ℤ) : turn T m ⁻¹' slab R T m = Ico 0 T ×ˢ univ := by
  ext q
  simp only [slab,turn,mem_preimage,mem_prod,mem_Ico,mem_univ,and_true,zsmul_eq_mul]
  push_cast
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem slab_union (hT : 0 < T) : (⋃ m, slab R T m) = univ := by
  simp_rw [slab]
  rw [← iUnion_prod_const,iUnion_Ico_zsmul hT,univ_prod_univ]

theorem slab_disjoint (hT : 0 < T) : Pairwise (Function.onFun Disjoint (slab R T)) := by
  have key {m n : ℤ} {t : ℝ} (h : t ∈ Ico (m • T) ((m+1) • T))
      (h' : t ∈ Ico (n • T) ((n+1) • T)) : m ≤ n := by
    have he : (m:ℝ)*T < ((n+1:ℤ):ℝ)*T := by
      simpa only [zsmul_eq_mul] using h.1.trans_lt h'.2
    exact Int.lt_add_one_iff.mp (by exact_mod_cast lt_of_mul_lt_mul_right he hT.le)
  intro m n hmn
  refine Set.disjoint_left.mpr fun q h h' => hmn (le_antisymm (key h.1 h'.1) (key h'.1 h.1))

theorem unfold_time (hT : 0 < T) {g : Cyl R → ℝ} (hg : Integrable g (cylMeasure R)) :
    (∀ᵐ q ∂(cylMeasure R).restrict (Ico 0 T ×ˢ univ), Summable (fun m => g (turn T m q))) ∧
    IntegrableOn (fun q => ∑' m, g (turn T m q)) (Ico 0 T ×ˢ univ) (cylMeasure R) ∧
    (∫ q in Ico 0 T ×ˢ univ, ∑' m, g (turn T m q) ∂cylMeasure R) = ∫ q, g q ∂cylMeasure R := by
  let μ := (cylMeasure R).restrict (Ico 0 T ×ˢ univ)
  have hm (m) : MeasurableSet (slab R T m) := measurableSet_Ico.prod .univ
  have hi (m) : Integrable (fun q => g (turn T m q)) μ :=
    ((turn_preserving T m).integrable_comp_of_integrable hg).integrableOn
  have hs (f : Cyl R → ℝ) (m) : (∫ q, f (turn T m q) ∂μ) = ∫ q in slab R T m, f q ∂cylMeasure R := by
    unfold μ
    rw [← slab_turn T m]
    exact (turn_preserving T m).setIntegral_preimage_emb (turn_embedding T m) f _
  have hn : HasSum (fun m => ∫ q, ‖g (turn T m q)‖ ∂μ) (∫ q, ‖g q‖ ∂cylMeasure R) := by
    simp_rw [hs (fun q => ‖g q‖)]
    have h := hasSum_integral_iUnion hm (slab_disjoint hT) hg.norm.integrableOn
    rwa [slab_union hT,Measure.restrict_univ] at h
  have hv : HasSum (fun m => ∫ q, g (turn T m q) ∂μ) (∫ q, g q ∂cylMeasure R) := by
    simp_rw [hs g]
    have h := hasSum_integral_iUnion hm (slab_disjoint hT) hg.integrableOn
    rwa [slab_union hT,Measure.restrict_univ] at h
  have hl : (∫⁻ q, ∑' m, ‖g (turn T m q)‖ₑ ∂μ) < ∞ := by
    rw [lintegral_tsum (fun m => (hi m).aestronglyMeasurable.eNorm)]
    have he (m : ℤ) : (∫⁻ q, ‖g (turn T m q)‖ₑ ∂μ) =
        ENNReal.ofReal (∫ q, ‖g (turn T m q)‖ ∂μ) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hi m)).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => integral_nonneg fun _ => norm_nonneg _) hn.summable]
    exact ENNReal.ofReal_lt_top
  have ha : ∀ᵐ q ∂μ, Summable (fun m => ‖g (turn T m q)‖) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum
      fun m => (hi m).aestronglyMeasurable.eNorm) hl.ne] with q hq
    have h := ENNReal.summable_toReal hq.ne
    simpa only [toReal_eNorm] using h
  have hsum : ∀ᵐ q ∂μ, Summable (fun m => g (turn T m q)) := ha.mono fun q hq => hq.of_norm
  refine ⟨hsum,⟨?_,?_⟩,?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun s : Finset ℤ => fun q => ∑ m ∈ s, g (turn T m q))
      (fun s => Finset.aestronglyMeasurable_fun_sum s fun m _ => (hi m).aestronglyMeasurable)
      (hsum.mono fun q hq => hq.hasSum)
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) hl
    filter_upwards [ha] with q hq
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hq)).trans_eq ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hq]
    exact tsum_congr fun m => ofReal_norm _
  · exact (hasSum_integral_of_summable_integral_norm hi hn.summable).unique hv

end Ordered.FiniteParts.Flux
end
