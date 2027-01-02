-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeProbe

/-! At fixed cutoff every real linear combination of the spatial
observations and the interaction converges in distribution. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real Finset
open scoped Topology
namespace Ordered.Longitude.GaussianSites

variable {T : Type} [MeasurableSpace T] {X : Interaction} (F : GaussianSites T X)
    (ν : Measure T) [IsProbabilityMeasure ν] (p : Probe T) (c : ℝ)

def blended {n : ℕ} (t : Fin n → T) (b : ℝ) (u : Samples n) :=
  ∏ i, Average.clamp b (c * site (u (Sum.inr (i,0))) (u (Sum.inr (i,1)))
    (u (Sum.inr (i,2))) (u (Sum.inr (i,3))) (u (Sum.inl i)) + p.read (t i)*u (Sum.inl i))

theorem blended_cont {n : ℕ} (t : Fin n → T) (b : ℝ) : Continuous (blended p c t b) := by
  unfold blended Average.clamp site quadratic wick₂ wick₄
  fun_prop

theorem blended_bound {n : ℕ} (t : Fin n → T) {b : ℝ} (hb : 0 < b) (u : Samples n) :
    ‖blended p c t b u‖ ≤ b^n := by
  rw [blended,norm_prod,show b^n = ∏ _i : Fin n, b by simp]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => Average.clamp_bound hb _)

theorem blended_eq {C D b : ℝ} (h : F.dataBound C) (hs : F.secondBound D) (hb : 0 < b)
    (l : List T) (z : X.Ω) :
    ((F.blend p c h hs).trunc hb).obs l z = blended p c l.get b (F.sample l.get z) := by
  unfold Average.Bounded.obs
  rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
  rfl

variable {U : ℕ → Interaction} {Y : Interaction} {A : ∀ i, GaussianSites T (U i)}
    {D : GaussianSites T Y} {k : ℕ}

theorem Converges.blended_lists (h : Converges A D) {B C b : ℝ}
    (hA : ∀ i, (A i).dataBound C) (hD : D.dataBound C)
    (sA : ∀ i, (A i).secondBound B) (sD : D.secondBound B) (hb : 0 < b) :
    Average.Bounded.Lists (fun i => ((A i).blend p c (hA i) (sA i)).trunc hb)
      ((D.blend p c hD sD).trunc hb) := by
  intro l
  have ht := h.sample_limit l.get
  let f : BoundedContinuousFunction (Samples l.length) ℝ :=
    ⟨⟨_,blended_cont p c l.get b⟩,2*b^l.length,fun u v => by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        linarith [blended_bound p c l.get hb u,blended_bound p c l.get hb v])⟩
  simp_rw [blended_eq]
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    ht.forall_aemeasurable ht.aemeasurable_limit).mp ht f

theorem Fixed.blended (W : Fixed ν U Y k)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∃ B, ∀ x, |f x| ≤ B) :
    Tendsto (fun i => ∫ z, f (c*(U i).cut k z + (W.grid i).smear ν p z) ∂(U i).μ)
      atTop (𝓝 (∫ z, f (c*Y.cut k z + W.limit.smear ν p z) ∂Y.μ)) := by
  obtain ⟨C,hA,hD⟩ := W.bounded
  obtain ⟨B,hB⟩ := uniform_second (T := T) C
  have he (i : ℕ) : (∫ z, f (c*(U i).cut k z + (W.grid i).smear ν p z) ∂(U i).μ) =
      ∫ z, f (((W.grid i).blend p c (hA i) (hB _ (hA i))).avg ν z) ∂(U i).μ := by
    apply integral_congr_ae
    filter_upwards [W.grid_action i,(W.grid i).blend_avg ν p c (hA i) (hB _ (hA i))]
      with z hz hw
    rw [hw,hz]
  have hl : (∫ z, f (c*Y.cut k z + W.limit.smear ν p z) ∂Y.μ) =
      ∫ z, f ((W.limit.blend p c hD (hB _ hD)).avg ν z) ∂Y.μ := by
    apply integral_congr_ae
    filter_upwards [W.limit_action,W.limit.blend_avg ν p c hD (hB _ hD)] with z hz hw
    rw [hw,hz]
  simp_rw [he,hl]
  exact Average.Process.tendsto_avg_test ν
    (fun b hb => W.conv.blended_lists p c hA hD (fun i => hB _ (hA i)) (hB _ hD) hb) hf hb

end Ordered.Longitude.GaussianSites
end
