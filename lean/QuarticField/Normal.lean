-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The original material retains its Apache-2.0 terms. Imports adapted for this library.
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import QuarticField.Continuation
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Continuation
open Topology

def LocBound (F : ℕ → ℂ → ℂ) :=
  ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ n z, ‖z‖ ≤ R → ‖F n z‖ ≤ M

variable {F : ℕ → ℂ → ℂ}

theorem LocBound.comp (h : LocBound F) (σ : ℕ → ℕ) : LocBound (F ∘ σ) := by
  intro R hR
  obtain ⟨M,hM⟩ := h _ hR
  exact ⟨M,fun n => hM (σ n)⟩

theorem LocBound.equi (h : LocBound F) (hd : ∀ n, Differentiable ℂ (F n)) :
    Equicontinuous F := by
  intro c
  obtain ⟨B,hB⟩ := h (‖c‖+2) (by positivity)
  let M := max B 1
  have hm : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have bound (n) (x : ℂ) (hx : x ∈ Metric.ball c 1) : ‖deriv (F n) x‖ ≤ M := by
    have he (z : ℂ) (hz : z ∈ Metric.sphere x 1) : ‖F n z‖ ≤ B := by
      refine hB _ _ ?_
      rw [Metric.mem_sphere, dist_comm, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx
      linarith only [hx,hz,norm_le_norm_add_norm_sub x z,norm_le_norm_add_norm_sub c x]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      (hd n).diffContOnCl he
    rw [div_one] at hc
    exact hc.trans (le_max_left _ _)
  rw [Metric.equicontinuousAt_iff]
  intro ε he
  refine ⟨min 1 (ε/M), by positivity, ?_⟩
  intro x hx n
  have hxc := lt_min_iff.mp hx
  have ht := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hd n z)
    (bound n) (convex_ball c 1) (Metric.mem_ball_self zero_lt_one) hxc.1
  rw [dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at hxc
  exact ht.trans_lt ((lt_div_iff₀' hm).mp hxc.2)

/-- A compactness argument for an entire family, starting with bounds
on disks. The closed embedding uses the compact-open topology. -/
theorem normal (h : LocBound F) (hd : ∀ n, Differentiable ℂ (F n)) :
    ∃ (σ : ℕ → ℕ) (G : ℂ → ℂ), StrictMono σ ∧ Differentiable ℂ G ∧
      ∀ z : ℂ, Tendsto (fun i => F (σ i) z) atTop (𝓝 (G z)) := by
  let u := fun n => (⟨F n,(hd n).continuous⟩ : C(ℂ,ℂ))
  let T := fun f : C(ℂ,ℂ) => (f : ℂ → ℂ)
  have : T2Space (UniformOnFun ℂ ℂ {K : Set ℂ | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (Set.eq_univ_iff_forall.mpr
      (fun z => Set.mem_sUnion_of_mem (Set.mem_singleton z) isCompact_singleton))
  have hi : IsClosedEmbedding ((UniformOnFun.ofFun {K : Set ℂ | IsCompact K}) ∘ T) :=
    (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact (α := ℂ)
      (β := ℂ)).isClosedEmbedding
  have he : Equicontinuous (T ∘ (Subtype.val : Set.range u → C(ℂ,ℂ))) := by
    intro c
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,h'⟩ := (Metric.equicontinuousAt_iff.mp (h.equi hd c)) _ hε
    refine ⟨δ,hδ,?_⟩
    rintro x hx ⟨_,n,rfl⟩
    exact h' x hx n
  have hc : IsCompact (closure (Set.range u)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ h => h) hi
      (fun K _ => he.equicontinuousOn K) ?_
    intro K _ z _
    obtain ⟨M,hM⟩ := h _ (norm_nonneg z)
    refine ⟨Metric.closedBall 0 M, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨n,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM n z le_rfl
  obtain ⟨g,_,σ,hs,ht⟩ := hc.tendsto_subseq (x := u) (fun n => subset_closure (Set.mem_range_self _))
  have hu := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
  have hd' := hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun i => (hd (σ i)).differentiableOn) isOpen_univ
  exact ⟨σ,g,hs,differentiableOn_univ.mp hd',fun z => ht.eval tendsto_const_nhds⟩

/-- Nonvanishing on the real axis follows from a positive lower bound
that may depend on the evaluation point. -/
theorem ratios_limit {N D : ℕ → ℂ → ℂ} (hN : LocBound N) (hD : LocBound D)
    (hn : ∀ n, Differentiable ℂ (N n)) (hd : ∀ n, Differentiable ℂ (D n))
    (hp : ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ‖D n t‖)
    {u v : ℝ} (huv : u < v)
    (h : ∀ x : ℝ, x ∈ Ioo u v → ∃ z, Tendsto (fun n => N n x / D n x) atTop (𝓝 z)) :
    ∀ x : ℝ, ∃ z, Tendsto (fun n => N n x / D n x) atTop (𝓝 z) := by
  refine propagate N D huv h ?_
  intro σ hσ
  obtain ⟨τ,B,hτ,hb,hl⟩ := normal (hD.comp σ) (fun i => hd (σ i))
  obtain ⟨κ,A,hκ,ha,hk⟩ := normal (hN.comp (σ ∘ τ)) (fun i => hn _)
  refine ⟨τ ∘ κ,A,B,hτ.comp hκ,ha,hb,?_,fun x => hk x,
    fun x => (hl x).comp hκ.tendsto_atTop⟩
  intro t
  obtain ⟨c,hc,he⟩ := hp t
  exact norm_pos_iff.mp (hc.trans_le (ge_of_tendsto (hl t).norm
    ((hσ.comp hτ).tendsto_atTop.eventually he)))

end Continuation

end QuarticField
end
