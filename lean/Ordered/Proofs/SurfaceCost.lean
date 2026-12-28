-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Model
public import Ordered.Proofs.SurfaceFixed

/-! The cost of conditioning on the joint cut of a block and its nearest
exterior neighbours. No count of the remaining free sites enters. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Surface

open Split Ordered.Comparison

variable {n s : ℕ} {p : Parameters} {B : Finset Site}
  {I : Type} [Fintype I] {J : I → I → ℝ} {h : I → ℝ}
  {κ b : ℝ} {F : (↥B → ℝ) → ℝ}

def Tail (n : ℕ) (κ : ℝ) (μ : Measure (I → ℝ)) : Prop :=
  ∀ i : I, μ.real {φ | (mesh n)⁻¹ < |φ i|} ≤ 2 * Real.exp (-κ / Real.sqrt (mesh n))

/-- [G] Lemma 2.1, only its one-site estimate, with no additional pins.
The enclosing box may grow arbitrarily rapidly with the mesh index. -/
def Cutoff (p : Parameters) (κ : ℝ) : Prop :=
  ∀ s, ∀ᶠ n in atTop, Tail n κ (periodic p n s).toMeasure ∧
    ∀ D : Finset Site, IsCube n D → ∀ η : Pins D, admissible n η →
      Tail n κ (pinned p n D η).toMeasure

/-- Bounded nonnegative tests cost at most the discarded mass under
conditioning. The two terms in the difference are both in [0,μ(Eᶜ)]. -/
theorem cut_difference {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} (he : MeasurableSet E) (hp : 0 < μ E)
    (f : Ω → ℝ) (hf : Measurable f) (hm : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂normalized μ E| ≤ μ.real Eᶜ := by
  let ν := normalized μ E
  have hv : IsProbabilityMeasure ν := normalized_prob _ hp
  have hi (τ : Measure Ω) [IsFiniteMeasure τ] : Integrable f τ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hm x).1]; exact (hm x).2)
  have ha (τ : Measure Ω) [IsFiniteMeasure τ] :
      (∫ x, f x ∂τ) ≤ τ.real Set.univ := by
    simpa only [integral_const,smul_eq_mul,mul_one] using
      integral_mono (hi τ) (integrable_const (1:ℝ)) (fun x => (hm x).2)
  have hs : (∫ x in E, f x ∂μ) = μ.real E * ∫ x, f x ∂ν := by
    rw [show ν = normalized μ E from rfl,normalized_integral,mul_div_cancel₀]
    exact (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne'
  have hc := ha (μ.restrict Eᶜ)
  rw [measureReal_def,Measure.restrict_apply_univ] at hc
  change (∫ x in Eᶜ, f x ∂μ) ≤ μ.real Eᶜ at hc
  have hn := ha ν
  rw [probReal_univ] at hn
  have hd := probReal_add_probReal_compl (μ := μ) he
  change |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ _
  rw [← integral_add_compl he (hi μ),hs,abs_le]
  have hl : 0 ≤ ∫ x in Eᶜ, f x ∂μ := integral_nonneg fun x => (hm x).1
  have hu : 0 ≤ ∫ x, f x ∂ν := integral_nonneg fun x => (hm x).1
  have hz : 0 ≤ μ.real Eᶜ := measureReal_nonneg
  constructor <;> linarith only [hc,hl,mul_nonneg hz hu,mul_le_mul_of_nonneg_left hn hz,
    congrArg (fun t => t * ∫ x, f x ∂ν) hd]

namespace Chart
variable (d : Chart p n B J h)

def good := {y : Out d.A → ℝ | admissible n (B := B) (y ∘ d.layer)}
def event := joint d.A (clip n (In d.A)) d.good
def restricted := normalized (full p n J h) d.event

theorem good_meas : MeasurableSet d.good := by
  simp only [good,admissible,ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    measurableSet_le (measurable_pi_apply (d.layer j)).abs measurable_const

theorem event_meas : MeasurableSet d.event :=
  joint_measurable d.A (clip_meas _ _) d.good_meas

theorem event_pos : 0 < full p n J h d.event :=
  (clip_pos p n J h).trans_le (measure_mono fun _ hx =>
    ⟨fun i => hx i.val,fun j => hx (d.layer j).val⟩)

theorem prob : IsProbabilityMeasure d.restricted := by
  have := full_prob p n J h
  exact normalized_prob _ d.event_pos

theorem event_cost (hm : Middle n s B) (hs : 8 ≤ (side s : ℝ)) (hn : mesh n ≤ 1/8)
    (ht : Tail n κ (full p n J h)) :
    (full p n J h).real d.eventᶜ ≤ cutError κ n s := by
  have := full_prob p n J h
  let bad (i : I) := {φ : I → ℝ | (mesh n)⁻¹ < |φ i|}
  have hsub : d.eventᶜ ⊆ (⋃ i : ↥B, bad (d.e i).val) ∪
      (⋃ j : ↥(exteriorSites B), bad (d.layer j).val) := by
    intro φ hx
    by_contra hh
    apply hx
    constructor
    · intro u
      obtain ⟨i,rfl⟩ := d.e.surjective u
      exact le_of_not_gt fun he => hh (.inl (mem_iUnion.mpr ⟨i,he⟩))
    · intro j
      exact le_of_not_gt fun he => hh (.inr (mem_iUnion.mpr ⟨j,he⟩))
  have hcost (V : Type) [Fintype V] (f : V → I) :
      (full p n J h).real (⋃ i, bad (f i)) ≤
      Fintype.card V * (2 * Real.exp (-κ / Real.sqrt (mesh n))) :=
    (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => ht (f i)).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]))
  have hdis : Disjoint B (exteriorSites B) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi
  have hc := hm.card hs hn
  rw [Finset.card_union_of_disjoint hdis] at hc
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hcost ↥B fun i => (d.e i).val)
      (hcost ↥(exteriorSites B) fun j => (d.layer j).val)).trans ?_))
  rw [Fintype.card_coe,Fintype.card_coe,← add_mul,← Nat.cast_add,cutError]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq (by ring)

/-- Resampling all the free spins in the intermediate cube commutes with
the joint cut. On this event the incoming pins are admissible a.s. -/
theorem restricted_average (sym : ∀ i j, J i j = J j i)
    (hf : Measurable F) (hb : ∀ x, |F x| ≤ 1) :
    let E := fun φ => ∫ x, F x ∂cut p n B (right d.A φ ∘ d.layer)
    (∫ φ, F (d.read φ) ∂d.restricted) = (∫ φ, E φ ∂d.restricted) ∧
      Integrable E d.restricted ∧
      ∀ᵐ φ ∂d.restricted, admissible n (B := B) (right d.A φ ∘ d.layer) := by
  have := d.prob
  have ht (y : Out d.A → ℝ) :
      0 < Split.law d.A J h (quad p n I) (quart p n I) y (clip n (In d.A)) :=
    clip_pos p n (Jl d.A J) (source d.A J h y)
  have hm := hf.comp d.measurable
  have hu (φ) : |(F ∘ d.read) φ| ≤ 1 := hb _
  dsimp only
  simp_rw [← d.transport F]
  refine ⟨?_, ?_, ?_⟩
  · exact cut_resample d.A J h (quad p n I) (quart p n I) sym (qp p n)
      (clip_meas _ _) d.good_meas ht hm hu
  · have hmeas := conditional_measurable d.A J h (quad p n I) (quart p n I)
      (qp p n) (clip_meas n (In d.A)) hm
    refine Integrable.of_bound (hmeas.comp (right_measurable d.A)).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun φ => by
      rw [Real.norm_eq_abs]
      exact conditional_bound d.A J h (quad p n I) (quart p n I) (qp p n) ht hu _
  · apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem d.event_meas] with φ hφ
    exact hφ.2

theorem remove (hm : Middle n s B) (hs : 8 ≤ (side s : ℝ)) (hn : mesh n ≤ 1/8)
    (ht : Tail n κ (full p n J h)) (hf : Reads B (fun i => point n i ∈ inner s) F) :
    |(∫ φ, F (d.read φ) ∂full p n J h) - ∫ φ, F (d.read φ) ∂d.restricted| ≤ cutError κ n s := by
  have := full_prob p n J h
  exact (cut_difference _ d.event_meas d.event_pos (F ∘ d.read) (hf.1.comp d.measurable)
    (fun _ => hf.2.1 _)).trans (d.event_cost hm hs hn ht)

variable {V : Type} [Fintype V] {J' : V → V → ℝ} {g : V → ℝ}

/-- Fixed-mesh comparison for any two enclosures, independent of the
ambient volumes, with a common explicit additive error. -/
theorem compare (e : Chart p n B J' g)
    (sym : ∀ i j, J i j = J j i) (sym' : ∀ i j, J' i j = J' j i)
    (hm : Middle n s B) (hs : 8 ≤ (side s : ℝ)) (hn : mesh n ≤ 1/8)
    (ht : Tail n κ (full p n J h)) (ht' : Tail n κ (full p n J' g))
    (hb : 0 ≤ b) (hd : AtQuarter p n s b)
    (hf : Reads B (fun i => point n i ∈ inner s) F) :
    let C := Real.exp ((24*b)*(side s : ℝ)^2)
    (∫ φ, F (d.read φ) ∂full p n J h) ≤
      C * (∫ φ, F (e.read φ) ∂full p n J' g) + (1+C)*cutError κ n s := by
  let C := Real.exp ((24*b)*(side s : ℝ)^2)
  have hc : 0 ≤ C := (Real.exp_pos _).le
  have := d.prob
  have := e.prob
  obtain ⟨ed,id,ad⟩ := d.restricted_average sym hf.1 hf.bound
  obtain ⟨ee,ie,ae⟩ := e.restricted_average sym' hf.1 hf.bound
  have hr : (∫ φ, F (d.read φ) ∂d.restricted) ≤ C * ∫ φ, F (e.read φ) ∂e.restricted := by
    rw [ed,ee]
    refine (integral_mono_ae id (integrable_const (C * ∫ φ, ∫ x, F x ∂cut p n B
      (right e.A φ ∘ e.layer) ∂e.restricted)) ?_).trans_eq ?_
    · filter_upwards [ad] with φ hφ
      have hw := integral_mono_ae (integrable_const
        (∫ x, F x ∂cut p n B (right d.A φ ∘ d.layer))) (ie.const_mul C)
        (ae.mono fun _ hy => compare_cut hm hs hn hb hd hf hφ hy)
      rw [integral_const,probReal_univ,one_smul,integral_const_mul] at hw
      exact hw
    · rw [integral_const,probReal_univ,one_smul]
  have hl := (abs_le.mp (d.remove hm hs hn ht hf)).2
  have hu := (abs_le.mp (e.remove hm hs hn ht' hf)).1
  dsimp only
  unfold C at *
  linarith only [hl,hr,mul_le_mul_of_nonneg_left hu hc]

end Chart
end Ordered.Surface
end
