-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxOrdinary
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Ordered.Proofs.MeridianApproxMultiplier

/-! Section 22. One-step Markov regression and unbounded polynomial observations. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer

variable {Ω Λ : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Λ}

def AllLp {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) : Prop :=
  ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p ≠ ∞ → MemLp f p μ

theorem AllLp.mul {f g : Ω → ℂ} (hf : AllLp μ f) (hg : AllLp μ g) :
    AllLp μ (fun x => f x * g x) := by
  intro p h hp
  let := two_fact p
  let := twice p
  exact (hf (2*p) (by finiteness)).mul (hg (2*p) (by finiteness))

theorem AllLp.conj {f : Ω → ℂ} (hf : AllLp μ f) :
    AllLp μ (fun x => conj (f x)) := by
  intro p h hp
  exact (hf p hp).congr_norm
    (Complex.continuous_conj.comp_aestronglyMeasurable (hf p hp).aestronglyMeasurable)
    (ae_of_all _ fun _ => (Complex.norm_conj _).symm)

theorem AllLp.pull {f : Ω → ℂ} {x : Λ → Ω} (hf : AllLp μ f)
    (h : MeasurePreserving x ν μ) : AllLp ν (f ∘ x) :=
  fun p _ hp => (hf p hp).comp_measurePreserving h

/-- One ordinary gap and one real insertion at its left endpoint. -/
structure Link (μ : Measure Ω) where
  jump : Op μ
  w : Ω → ℝ
  meas : Measurable w
  moments : AllLp μ (fun s => (w s : ℂ))
  op : Op μ
  acts : Acts op w jump

namespace Link

def operator (l : List (Link μ)) := (l.map Link.op).prod

def read (x : ℕ → Λ → Ω) (l : List (Link μ)) (ω : Λ) : ℂ :=
  ∏ i : Fin l.length, ((l.get i).w (x i ω) : ℂ)

omit mΛ in
theorem read_empty (x : ℕ → Λ → Ω) (ω) : read x ([] : List (Link μ)) ω = 1 := by
  simp [read]

omit mΛ in
theorem read_append (x : ℕ → Λ → Ω) (l : List (Link μ)) (b : Link μ) (ω : Λ) :
    read x (l ++ [b]) ω = read x l ω * (b.w (x l.length ω) : ℂ) := by
  unfold read
  let e := finCongr (show l.length + 1 = (l ++ [b]).length by simp)
  rw [← e.prod_comp,Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [e,List.get_eq_getElem,List.getElem_append_left]
  · simp [e,List.get_eq_getElem,List.getElem_append_right]

@[instance_reducible] def past (x : ℕ → Λ → Ω) (n : ℕ) := ⨆ i : Fin (n+1),
  MeasurableSpace.comap (x i) inferInstance

omit mΛ in
theorem past_meas (x : ℕ → Λ → Ω) {i n : ℕ} (hi : i ≤ n) :
    Measurable[past x n] (x i) :=
  Measurable.of_comap_le (le_iSup (fun j : Fin (n+1) =>
    MeasurableSpace.comap (x j) inferInstance) ⟨i,Nat.lt_succ_of_le hi⟩)

omit mΛ in
theorem read_meas (x : ℕ → Λ → Ω) (l : List (Link μ)) :
    Measurable[past x l.length] (read x l) :=
  Finset.measurable_prod _ fun i _ =>
    ((l.get i).meas.comp (past_meas x i.isLt.le)).complex_ofReal

theorem read_all [IsProbabilityMeasure ν] {x : ℕ → Λ → Ω}
    (h : ∀ i, MeasurePreserving (x i) ν μ) (l : List (Link μ)) :
    AllLp ν (read x l) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp_rw [show read x ([] : List (Link μ)) = fun _ => 1 from funext (read_empty x)]
    exact fun _ _ _ => memLp_const _
  | append_singleton l b ih =>
    simp_rw [show read x (l ++ [b]) = _ from funext (read_append x l b)]
    exact ih.mul (b.moments.pull (h _))

/-- Only one-step conditional expectations of the free process. -/
structure Markov (ν : Measure Λ) (x : ℕ → Λ → Ω) (l : List (Link μ)) : Prop where
  stationary : ∀ i, MeasurePreserving (x i) ν μ
  step : ∀ (a : List (Link μ)) (b : Link μ) (c : List (Link μ)), l = a ++ b :: c →
    ∀ g : H μ, ν[(⇑g ∘ x (a.length+1)) | past x a.length] =ᵐ[ν]
      b.jump g ∘ x a.length

variable [IsProbabilityMeasure ν] {x : ℕ → Λ → Ω} {l : List (Link μ)}

omit [IsProbabilityMeasure ν] in
theorem Markov.initial {b : Link μ} (h : Markov ν x (l ++ [b])) : Markov ν x l := by
  refine ⟨h.stationary,fun a d c he => h.step a d (c ++ [b]) ?_⟩
  rw [he,List.append_assoc,List.cons_append]

theorem Markov.remove_last {b : Link μ} (h : Markov ν x (l ++ [b]))
    {f : Λ → ℂ} (hf : Measurable[past x l.length] f) (hi : AllLp ν f)
    (g : H μ) :
    (∫ ω, f ω * (b.w (x l.length ω) : ℂ) * g (x (l.length+1) ω) ∂ν) =
      ∫ ω, f ω * b.op g (x l.length ω) ∂ν := by
  let n := l.length
  let w := fun ω => f ω * (b.w (x n ω) : ℂ)
  let v := ⇑g ∘ x (n+1)
  have hg : MemLp v 2 ν := (Lp.memLp g).comp_measurePreserving (h.stationary _)
  have hw : AllLp ν w := hi.mul (b.moments.pull (h.stationary n))
  have hm : Measurable[past x n] w :=
    hf.mul (b.meas.comp (past_meas x le_rfl)).complex_ofReal
  have hsub : past x n ≤ mΛ :=
    iSup_le fun i => (h.stationary _).measurable.comap_le
  have he := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    (g := v) hm.stronglyMeasurable
    ((hw 2 (by norm_num)).integrable_mul hg) (hg.integrable (by norm_num))
  change (∫ ω, w ω * v ω ∂ν) = _
  rw [← integral_condExp hsub]
  refine integral_congr_ae (he.trans ?_)
  filter_upwards [h.step l b [] rfl g,
    (h.stationary n).quasiMeasurePreserving.ae_eq_comp (b.acts g)] with ω hs ht
  change w ω * ν[v | past x n] ω = _
  rw [hs]
  change b.op g (x n ω) = _ at ht
  change _ = f ω * b.op g (x n ω)
  rw [ht]
  exact mul_assoc _ _ _

theorem operator_append (a b : List (Link μ)) :
    operator (a ++ b) = operator a * operator b := by
  simp [operator]

theorem Markov.sew (h : Markov ν x l) (u v : H μ) (hu : AllLp μ u) :
    ⟪u,operator l v⟫_ℂ =
      ∫ ω, conj (u (x 0 ω)) * read x l ω * v (x l.length ω) ∂ν := by
  induction l using List.reverseRecOn generalizing v with
  | nil =>
    have hm : Measurable (fun s => conj (u s) * v s) :=
      (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable u).measurable).mul
        (Lp.stronglyMeasurable v).measurable
    have he := integral_map (h.stationary 0).measurable.aemeasurable
      (μ := ν) hm.aestronglyMeasurable
    rw [(h.stationary 0).map_eq] at he
    change ⟪u,v⟫_ℂ = _
    simpa only [L2.inner_def,RCLike.inner_apply',read_empty,mul_one,List.length_nil] using he
  | append_singleton l b ih =>
    let f := fun ω => conj (u (x 0 ω)) * read x l ω
    have hm : Measurable[past x l.length] f :=
      ((Complex.continuous_conj.measurable.comp
        (Lp.stronglyMeasurable u).measurable).comp (past_meas x (Nat.zero_le _))).mul
        (read_meas x l)
    have ha : AllLp ν f := (hu.conj.pull (h.stationary 0)).mul (read_all h.stationary l)
    rw [operator_append]
    change ⟪u,operator l (b.op v)⟫_ℂ = _
    rw [ih h.initial (b.op v)]
    refine (h.remove_last hm ha v).symm.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
    simp only [f,read_append,List.length_append,List.length_singleton,mul_assoc]

end Link

end Ordered.MeridianApprox
end
