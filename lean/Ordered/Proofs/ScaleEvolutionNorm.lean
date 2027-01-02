-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairNorm
public import Ordered.Proofs.ScaleEvolutionStop

/-! The actual TruePair norm satisfies the continuity and fixed-graph
coercivity requirements of the stopping construction. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

open TruePair TruePair.Block

namespace HeatNorm

variable {g : TruePair.Model I} (p : TruePair.Block.Heat g) {q : ℝ}

lemma W_cont (hq : 0 < q) (i j : I) :
    ContinuousOn (fun t => p.W t i j) (Ici q) := by
  have hi : IntegrableOn (fun u => p.rate u i j) (Icc 0 q⁻¹) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr (p.integrable_rate i j hq)
  have hc := intervalIntegral.continuousOn_primitive hi
  have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Ici q) :=
    continuousOn_id.inv₀ fun t ht => (hq.trans_le ht).ne'
  refine (continuousOn_id.rpow_const (fun _ ht => Or.inl (hq.trans_le ht).ne')).mul
    (hc.comp hinv fun t ht => ⟨inv_nonneg.mpr (hq.trans_le ht).le, ?_⟩)
  exact one_div_le_one_div_of_le hq ht |> fun h => by simpa only [one_div] using h

lemma weight_cont (hq : 0 < q) (k : Index I) :
    ContinuousOn (fun t => p.weight t k) (Ici q) := by
  rcases k with i|⟨i,j⟩
  · exact continuousOn_const
  · exact continuousOn_const.mul (W_cont p hq i j)

lemma joint (hq : 0 < q) :
    ContinuousOn (fun z : ℝ × (I → ℝ) => ‖p.J z.1 z.2‖) (Ici q ×ˢ univ) := by
  have hc : ContinuousOn (fun z : ℝ × (I → ℝ) => p.cost z.1 z.2) (Ici q ×ˢ univ) := by
    unfold TruePair.Block.Heat.cost
    refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_ ?_
    · exact (weight_cont p hq k).comp continuousOn_fst (fun _ hz => hz.1)
    · exact ((coord_cont k).comp continuous_snd).continuousOn.pow _
  have hs : ContinuousOn (fun z : ℝ × (I → ℝ) => p.size z.1 z.2) (Ici q ×ˢ univ) :=
    hc.rpow_const fun _ _ => Or.inr (by norm_num)
  exact hs.congr (fun _ hz => p.norm_J (hq.trans_le hz.1) _)

lemma lower (_hq : 0 < q) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ t ≥ q, ∀ x, ‖x‖ ≤ k * ‖p.J t x‖ := by
  let c := fun i => g.w i ^ ((1:ℝ)/128)
  have hp (i) : 0 < c i := Real.rpow_pos_of_pos (g.volume i) _
  have hc (i) (_ : i ∈ Finset.univ) : 0 ≤ (c i)⁻¹ := (inv_pos.mpr (hp i)).le
  have hs := Finset.sum_nonneg hc
  refine ⟨_,hs, fun t _ x => (pi_norm_le_iff_of_nonneg (mul_nonneg hs (norm_nonneg _))).mpr ?_⟩
  intro i
  have hb : c i * ‖x i‖ ≤ ‖p.J t x‖ := by
    have h := PiLp.norm_apply_le (p.J t x) (.inl i)
    change ‖c i * x i‖ ≤ _ at h
    rw [norm_mul,Real.norm_of_nonneg (hp i).le] at h
    exact h
  have he := (le_inv_mul_iff₀ (hp i)).mpr hb
  exact he.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum hc (Finset.mem_univ i))
    (norm_nonneg _))

end HeatNorm
end Ordered.ScaleEvolution
end
