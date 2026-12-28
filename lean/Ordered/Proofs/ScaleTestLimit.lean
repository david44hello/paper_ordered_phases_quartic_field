-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTestPath
public import Ordered.Proofs.ScaleStrongSecond

/-! Pass embedded tests through the heat kernels. Strong continuity is used only for the continuum semigroup. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b)

open ScaleMatching
variable {P : ℝ → X × X → ℝ} {u : ∀ n, (G n).I → ℝ} {v : Lp ℝ 2 ν} {t : ℝ}

structure Motion (ν : Measure X) (P : ℝ → X × X → ℝ) where
  apply : ℝ → Lp ℝ 2 ν → Lp ℝ 2 ν
  value : ∀ t > 0, ∀ v, ⇑(apply t v) =ᵐ[ν] fun x => ∫ y, P t (x,y) * v y ∂ν
  continuous : ∀ v, ContinuousOn (fun t => apply t v) (Ici 0)
  zero : ∀ v, apply 0 v = v

lemma bound_test (hu : Tendsto (fun n => (G n).embed (u n)) atTop (𝓝 v)) :
    ∃ M : ℝ, ∀ n, ‖(G n).embed (u n)‖ ≤ M := by
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hu.cauchySeq.isBounded_range
  exact ⟨M,Set.forall_mem_range.mp hM⟩

theorem evolved_limit (hp : HeatLimit G P) (T : Motion ν P)
    (hu : Tendsto (fun n => (G n).embed (u n)) atTop (𝓝 v)) (ht : 0 < t) :
    Tendsto (fun n => (G n).embed ((G n).evolved (u n) t)) atTop (𝓝 (T.apply t v)) := by
  have hr := ((hp.heat t ht).prod (strong_snd (strong_read G hu))).rows
  let w n := CellModes.read (G n).cells ((G n).evolved (u n) t)
  let y x := ∫ z, P t (x,z) * v z ∂ν
  have hc : Converges ν w y := (hr.conv one_ne_zero).congr
    (fun n x => (G n).kernel_act (u n) x t) (fun _ => rfl)
  obtain ⟨M,hM⟩ := bound_test G hu
  have hd : 0 ≤ d :=
    (Finset.sum_nonneg fun i _ => ((G 0).mesh.valid.pos i).le).trans (G 0).mesh.vol
  have ha := (G 0).mesh.heat.hA₀
  have hs : Strong ν 2 w y := by
    apply hc.bounded_strong (M := hp.D*(a*(1+t^(-(3:ℝ)/2))*(d+1)*M))
    intro n x
    refine ((G n).point_flow (u n) x ht (hp.upper n)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM n) (by positivity)) hp.pos
  have he : hs.limit.toLp y = T.apply t v :=
    Lp.ext (hs.limit.coeFn_toLp.trans (T.value t ht v).symm)
  rw [← he]
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hs.mem _ hs.limit).mpr hs.norm

theorem flow_limit (hp : HeatLimit G P) (T : Motion ν P)
    (hu : Tendsto (fun n => (G n).embed (u n)) atTop (𝓝 v)) (ht : 0 < t) :
    Tendsto (fun n => (G n).flowTest (u n) t) atTop (𝓝 (Real.exp (-t) • T.apply t v)) :=
  tendsto_const_nhds.smul (evolved_limit G hp T hu ht)

end Grid

end Ordered.ScaleEvolution
end
