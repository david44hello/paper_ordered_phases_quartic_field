-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairMartingale
public import Ordered.Proofs.TruePairFrozen

/-! Frozen resolvents applied to a continuous driver, with integration
over the varying resolvent parameter. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
open Function
variable {I T Ω : Type} [Fintype I] [m : MeasurableSpace Ω]
  [TopologicalSpace T] [SecondCountableTopology T] [CompactSpace T] [Nonempty T] [LinearOrder T]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration T m} {g : Model I}
  {p : Heat g} {a : ℝ} {B : T → Ω → I → ℝ}

omit [IsProbabilityMeasure μ] in
lemma env_meas (p : Heat g) (a : ℝ) (hb : Driver B ℱ μ)
    {K : ℝ → Kernel I} (hk : ∀ i j, Measurable (fun t => K t i j)) :
    Measurable (uncurry (fun t => env p a B (K t))) := by
  refine Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (Measurable.pow_const ?_ 2)
  apply Maximal.measurable_top
    (X := fun s (z : ℝ × Ω) => read g (K z.1) k (B s z.2) ^ 64)
  · intro s z; positivity
  · intro z
    exact ((read g _ _).continuous_of_finiteDimensional.comp (hb.continuous z.2)).pow _
  · intro s
    refine Measurable.pow_const ((coord_cont k).measurable.comp ?_) 64
    refine Measurable.of_eval fun i => ?_
    exact Finset.measurable_fun_sum _ fun j _ =>
      (measurable_const.mul ((hk i j).comp measurable_fst)).mul
        (((measurable_pi_apply j).comp (hb.measurable s)).comp measurable_snd)

omit [IsProbabilityMeasure μ] in
lemma env_integrable (hb : Driver B ℱ μ) (ha : 0 < a)
    {K : ℝ → Kernel I} (hm : ∀ i j, Measurable (fun t => K t i j))
    (hk : ∀ i j, ContinuousOn (fun t => K t i j) (Icc 0 1)) (ω : Ω) :
    Integrable (fun t => env p a B (K t) ω) unit := by
  let A := Icc (0:ℝ) 1 ×ˢ (Set.univ : Set T)
  have hbd (k : Index I) : ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ s, read g (K t) k (B s ω) ^ 64 ≤ M := by
    have hc : ContinuousOn (fun z : ℝ × T => (read g (K z.1) k (B z.2 ω))^64) A := by
      refine ContinuousOn.pow ((coord_cont k).comp_continuousOn ?_) 64
      refine continuousOn_pi.mpr fun i => ?_
      refine continuousOn_finsetSum _ fun j _ => ?_
      have h₁ : ContinuousOn (fun z : ℝ × T => K z.1 i j) A :=
        (hk i j).comp continuous_fst.continuousOn (fun _ h => h.1)
      have h₂ : Continuous (fun z : ℝ × T => B z.2 ω j) :=
        (continuous_apply _).comp ((hb.continuous ω).comp continuous_snd)
      exact (continuousOn_const.mul h₁).mul h₂.continuousOn
    obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hc
    exact ⟨M,fun t ht s => hM ⟨(t,s),⟨ht,mem_univ _⟩,rfl⟩⟩
  choose M hM using hbd
  have he := (env_meas p a hb hm).comp (measurable_id.prodMk (measurable_const (a := ω)))
  refine Integrable.of_bound he.aestronglyMeasurable (∑ k, p.weight a k * M k ^ 2) ?_
  filter_upwards [ae_unit] with t ht
  change ‖env p a B (K t) ω‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (env_nonneg ha _ _ _)]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (p.weight_pos ha k)
  have hu : BddAbove (range fun s => read g (K t) k (B s ω)^64) :=
    ⟨M k, forall_mem_range.mpr (hM k t ht)⟩
  exact pow_le_pow_left₀ ((by positivity : 0 ≤ read g (K t) k (B (Classical.arbitrary T) ω)^64).trans
    (le_ciSup hu _)) (ciSup_le (hM k t ht)) 2

namespace Path

variable (b : Path g)

/-- At fixed a the martingale input uses only the final-time heat norms
at 2a. All supremum and time-parameter estimates are conclusions. -/
def Terminal (p : Heat g) (μ : Measure Ω) (W : ℝ → Ω → I → ℝ) (a c : ℝ) : Prop :=
  (∫ ω, p.cost a (act g (b.C a) (W (2*a) ω)) ∂μ) ≤ c * a^32 ∧
    ∀ t ∈ Icc 0 1, (∫ ω, p.cost a (act g (b.dC a t) (W (2*a) ω)) ∂μ) ≤ c * a^32

theorem frozen {W : ℝ → Ω → I → ℝ} {c : ℝ} (ha : 1 ≤ a)
    {ℱ : Filtration (↥(Icc a (2*a))) m}
    (hb : Driver (fun s : ↥(Icc a (2*a)) => W s.val) ℱ μ)
    (he : b.Terminal p μ W a c) : Nonempty (b.Frozen p μ W a (4*c)) := by
  have ha0 : 0 < a := by linarith
  let v : ↥(Icc a (2*a)) := ⟨2*a,by constructor <;> linarith⟩
  let _ : Nonempty (↥(Icc a (2*a))) := ⟨v⟩
  have hv (s : ↥(Icc a (2*a))) : s ≤ v := s.property.2
  let B := fun s : ↥(Icc a (2*a)) => W s.val
  have hh (K : Kernel I) := env_bound (p := p) hb ha0 K hv
  refine ⟨⟨env p a B (b.C a),fun t => env p a B (b.dC a t),
    (hh _).1,env_nonneg ha0 _ _,?_,?_,env_meas p a hb (fun i j => (b.d_meas a i j).1),
    fun t _ => env_nonneg ha0 _ _,fun t _ => (hh _).1,?_,
    env_integrable hb ha0 (fun i j => (b.d_meas a i j).1)
      (fun i j => (b.d_cont ha i j).1),?_⟩⟩
  · rw [mul_assoc]
    exact (hh _).2.trans (mul_le_mul_of_nonneg_left he.1 (by norm_num))
  · exact fun s hs ω => cover hb ha0 _ ⟨s,hs⟩ ω
  · intro t ht
    rw [mul_assoc]
    exact (hh _).2.trans (mul_le_mul_of_nonneg_left (he.2 _ ht) (by norm_num))
  · exact fun s hs t _ ω => cover hb ha0 _ ⟨s,hs⟩ ω

end Path


end Block
end Ordered.TruePair
end
