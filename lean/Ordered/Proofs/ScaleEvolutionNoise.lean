-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionChange

/-! Transfer the free block estimate to the corrected trial noise. Use
countable suprema only on paths whose continuity has been proved. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {q : ℝ}

namespace Scheme
attribute [local instance] Scheme.freeProb Scheme.standardProb

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (S : Scheme E H I Ω q)

lemma initial_law [CompleteSpace H] {d : ℝ} (hb : S.u.Bound S.M S.J d) :
    S.trialLaw.map (S.X.X q) = (tilt S.free (S.ψ ∘ S.X.X q)).map (S.X.X q) := by
  have := (Measure.isProbabilityMeasure_map_iff S.X.incr_meas.aemeasurable
    (μ := S.free)).mpr inferInstance
  have := tilt_probability S.start.int (fun _ => S.start.nonneg _) S.start.one
  have h := congrArg (Measure.map Prod.fst) (S.law hb).2
  rw [Measure.map_map measurable_fst (S.u.driver_meas S.M S.X),
    source,Measure.map_fst_prod,measure_univ,one_smul] at h
  exact h

lemma noise_law [CompleteSpace H] {d : ℝ} (hb : S.u.Bound S.M S.J d) :
    S.trialLaw.map (S.u.innovation S.M S.X) = S.free.map S.X.incr := by
  have := tilt_probability S.start.int (fun _ => S.start.nonneg _) S.start.one
  have := (Measure.isProbabilityMeasure_map_iff (S.X.meas q).aemeasurable
    (μ := tilt S.free (S.ψ ∘ S.X.X q))).mpr inferInstance
  have h := congrArg (Measure.map Prod.snd) (S.law hb).2
  rw [Measure.map_map measurable_snd (S.u.driver_meas S.M S.X),
    source,Measure.map_snd_prod,measure_univ,one_smul] at h
  exact h

lemma N_cont {d : ℝ} (hb : S.u.Bound S.M S.J d) (x : Ω) :
    ContinuousOn (S.u.innovation S.M S.X x) (Ici q) := by
  have hi := hb.integrable S.X x
  have hc : ContinuousOn (fun s => ∫ t in Ioc q s, S.u.drift S.M S.X x t) (Ici q) := by
    apply ((continuousOn_const (c := ∫ t in Ioi q, S.u.drift S.M S.X x t)).sub
      hi.continuousOn_Ici_primitive_Ioi).congr
    intro s hs
    have e := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hs))
    rw [intervalIntegral.integral_of_le hs] at e
    exact eq_sub_of_add_eq e
  apply (((S.X.cont x).sub (continuousOn_const (c := S.X.X q x))).sub hc).congr
  intro t ht
  simp only [Control.innovation, max_eq_right ht, Pi.sub_apply]

section Block
variable (a : ℝ) [Nonempty (Icc a (2*a))]

def supBlock (u : ℝ → E) : ℝ :=
  ⨆ k : ℕ, let t := (TopologicalSpace.denseSeq (Icc a (2*a)) k : ℝ)
           ‖S.J t (u t)‖ ^ 128

omit [FiniteDimensional ℝ E] in
lemma sup_meas : Measurable (S.supBlock a) := by
  unfold supBlock
  exact Measurable.iSup fun k =>
    (((S.J _).continuous.norm.measurable.comp (measurable_pi_apply _)).pow_const _)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
lemma sup_spec (ha : q ≤ a) {u : ℝ → E} (hc : ContinuousOn u (Ici q)) :
    (∀ t ∈ Icc a (2*a), ‖S.J t (u t)‖ ^ 128 ≤ S.supBlock a u) ∧
    ∀ B : ℝ, (∀ t ∈ Icc a (2*a), ‖S.J t (u t)‖ ^ 128 ≤ B) → S.supBlock a u ≤ B := by
  let f := fun t => ‖S.J t (u t)‖ ^ 128
  have hs : Icc a (2*a) ⊆ Ici q := fun _ ht => ha.trans ht.1
  have hcont : ContinuousOn f (Icc a (2*a)) :=
    (S.continuous.comp (continuousOn_id.prodMk (hc.mono hs))
      (fun _ ht => ⟨hs ht,mem_univ _⟩)).pow 128
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let d := TopologicalSpace.denseSeq (Icc a (2*a))
  have hbd : BddAbove (range fun k => f (d k)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨k,rfl⟩
    exact (Real.le_norm_self _).trans (hB _ (d k).property)
  exact ⟨(dense_bound hcont _).mpr fun k => le_ciSup hbd k,
    fun _ h => ciSup_le fun k => h _ (d k).property⟩

end Block

def freeNoise (t : ℝ) (x : Ω) := ‖S.J t (S.X.incr x t)‖

theorem noise_moment [CompleteSpace H] {d n : ℝ} (hb : S.u.Bound S.M S.J d)
    (hm : BlockMoment S.free q n S.freeNoise) :
    BlockMoment S.trialLaw q n (fun t x => ‖S.J t (S.N t x)‖) := by
  intro a ha
  have h2 : a ≤ 2 * a := by linarith [S.hq]
  let : Nonempty (Icc a (2*a)) := ⟨⟨a,le_rfl,h2⟩⟩
  obtain ⟨B,hi,_,hle,hB⟩ := hm a ha
  have hc (x) : ContinuousOn (S.X.incr x) (Ici q) := by
    refine ((S.X.cont x).sub (continuousOn_const (c := S.X.X q x))).congr ?_
    intro t ht
    simp only [Paths.incr, max_eq_right ht, Pi.sub_apply]
  have hn (u : ℝ → E) (hu : ContinuousOn u (Ici q)) : 0 ≤ S.supBlock a u :=
    (by positivity : 0 ≤ ‖S.J a (u a)‖ ^ 128).trans ((S.sup_spec a ha hu).1 a ⟨le_rfl,h2⟩)
  have hb' (x) : S.supBlock a (S.X.incr x) ≤ B x :=
    (S.sup_spec a ha (hc x)).2 _ (hle x)
  have hj : Integrable (S.supBlock a ∘ S.X.incr) S.free := by
    apply hi.mono' ((S.sup_meas a).comp S.X.incr_meas).aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Function.comp_apply,Real.norm_of_nonneg (hn _ (hc x))]; exact hb' x
  have hk := (integrable_map_measure (S.sup_meas a).aestronglyMeasurable
    S.X.incr_meas.aemeasurable).mpr hj
  have hy : Measurable (S.u.innovation S.M S.X) :=
    measurable_snd.comp (S.u.driver_meas S.M S.X)
  rw [← S.noise_law hb] at hk
  refine ⟨S.supBlock a ∘ S.u.innovation S.M S.X,
    (integrable_map_measure (S.sup_meas a).aestronglyMeasurable hy.aemeasurable).mp hk,
    fun x => hn _ (S.N_cont hb x), fun x => (S.sup_spec a ha (S.N_cont hb x)).1, ?_⟩
  simp only [Function.comp_apply]
  rw [← integral_map hy.aemeasurable (S.sup_meas a).aestronglyMeasurable,
    S.noise_law hb, integral_map S.X.incr_meas.aemeasurable (S.sup_meas a).aestronglyMeasurable]
  exact (integral_mono hj hi hb').trans hB

end Scheme
end Ordered.ScaleEvolution
end
