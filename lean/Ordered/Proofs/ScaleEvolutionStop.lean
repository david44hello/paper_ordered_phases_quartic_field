-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Scale
public import Ordered.Proofs.ScaleEvolutionPropagation
public import Mathlib.Topology.Order.Separable

/-! Strict first exits on the continuous half-line, including measurability
of the no-hit event. Bounds on a countable dense set suffice for the
noise law on the product sigma algebra. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

namespace Ordered.ScaleEvolution
open Scale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {q : ℝ}

/-- The controller is off at first contact and forever afterwards. -/
def active (q : ℝ) (g : ℝ → ℝ) (t : ℝ) := ∀ r ∈ Icc q t, g r < 0

lemma active_mono {g : ℝ → ℝ} {t s : ℝ} (h : active q g s) (ht : t ≤ s) :
    active q g t := fun r hr => h r ⟨hr.1,hr.2.trans ht⟩

lemma active_meas (g : ℝ → ℝ) : MeasurableSet {t | active q g t} :=
  Set.OrdConnected.measurableSet ⟨fun _ _ _ hb _ ht => active_mono hb ht.2⟩

def inside (q : ℝ) (g : ℝ → Ω → ℝ) : Set Ω := {ω | ∀ t ≥ q, g t ω < 0}

lemma dense_bound {s : Set ℝ} [Nonempty s] {f : ℝ → ℝ} (h : ContinuousOn f s) (b : ℝ) :
    (∀ t ∈ s, f t ≤ b) ↔ ∀ n, f (TopologicalSpace.denseSeq s n) ≤ b := by
  refine ⟨fun hf n => hf _ (Subtype.property _), fun hn t ht => ?_⟩
  have hclosed : IsClosed {u : s | f u ≤ b} :=
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp h) continuous_const
  exact (closure_minimal (s := range (TopologicalSpace.denseSeq s))
    (by rintro _ ⟨n,rfl⟩; exact hn n) hclosed)
    (TopologicalSpace.denseRange_denseSeq s ⟨t, ht⟩)

lemma inside_meas {g : ℝ → Ω → ℝ} (hm : ∀ t ≥ q, Measurable (g t))
    (hc : ∀ ω, ContinuousOn (fun t => g t ω) (Ici q)) : MeasurableSet (inside q g) := by
  have h (n : ℕ) : MeasurableSet {ω | active q (fun t => g t ω) (q + n)} := by
    let s := Icc q (q + n)
    have hq : q ∈ s := ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
    let : Nonempty s := ⟨⟨q,hq⟩⟩
    have he : {ω | active q (fun t => g t ω) (q + n)} =
        ⋃ z : ℚ, ⋂ k : ℕ, {ω | g (TopologicalSpace.denseSeq s k) ω ≤ (z:ℝ) ∧ (z:ℝ) < 0} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      have hcont : ContinuousOn (fun t => g t ω) s := (hc ω).mono Icc_subset_Ici_self
      constructor
      · intro ha
        obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMaxOn ⟨q,hq⟩ hcont
        obtain ⟨z,hz,hz'⟩ := exists_rat_btwn (ha t ht)
        exact ⟨z, fun k => ⟨(ht' (Subtype.property (TopologicalSpace.denseSeq s k))).trans hz.le,
          hz'⟩⟩
      · rintro ⟨z,hz⟩ t ht
        exact lt_of_le_of_lt ((dense_bound hcont _).mpr (fun k => (hz k).1) t ht) (hz 0).2
    rw [he]
    exact MeasurableSet.iUnion fun z => MeasurableSet.iInter fun k =>
      (measurableSet_le (hm _ (TopologicalSpace.denseSeq s k).property.1)
        measurable_const).inter (MeasurableSet.const _)
  have he : inside q g = ⋂ n : ℕ, {ω | active q (fun t => g t ω) (q + n)} := by
    ext ω
    rw [mem_iInter]
    refine ⟨fun hw n t ht => hw t ht.1, fun hw t ht => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (t-q)
    exact hw n t ⟨ht,by linarith⟩
  rw [he]
  exact MeasurableSet.iInter h

/-- Paths are continuous on the physical time interval. -/
structure Paths (E Ω : Type) [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Ω] (q : ℝ) where
  X : ℝ → Ω → E
  meas : ∀ t, Measurable (X t)
  cont : ∀ ω, ContinuousOn (fun t => X t ω) (Ici q)

variable [MeasurableSpace E] [BorelSpace E]

namespace Paths
variable (X : Paths E Ω q)

def ball (n : ℕ) : Set Ω := {ω | ∀ t ≥ q, ‖X.X t ω‖ < n}

omit [NormedSpace ℝ E] [BorelSpace E] in
lemma ball_mono : Monotone X.ball := by
  intro n m h ω hω t ht
  exact (hω t ht).trans_le (Nat.cast_le.mpr h)

omit [NormedSpace ℝ E] in
lemma ball_meas (n : ℕ) : MeasurableSet (X.ball n) := by
  simpa only [inside, ball, sub_neg] using inside_meas
    (g := fun t ω => ‖X.X t ω‖ - n) (q := q)
    (fun t _ => (X.meas t).norm.sub measurable_const)
    (fun ω => (X.cont ω).norm.sub continuousOn_const)

omit [NormedSpace ℝ E] [BorelSpace E] in
lemma exhaust {ω : Ω} {x : E} (h : Tendsto (fun t => X.X t ω) atTop (𝓝 x)) :
    ∃ n, ω ∈ X.ball n := by
  obtain ⟨B,hB⟩ := bounded_of_limit (X.cont ω) h
  obtain ⟨n,hn⟩ := exists_nat_gt B
  exact ⟨n,fun t ht => (hB t ht).trans_lt hn⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (J : ℝ → E →L[ℝ] H)

def size (t : ℝ) (ω : Ω) := ‖J t (X.X t ω)‖

lemma measD (hq : 0 < q) (hc : ContinuousOn (fun p : ℝ × E => ‖J p.1 p.2‖) (Ici q ×ˢ univ)) :
    MeasurableSet (noStop q (X.size J)) := by
  have hb : ContinuousOn barrier (Ici q) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (hq.trans_le ht).ne')
  simpa only [noStop, inside, sub_neg] using inside_meas
    (g := fun t ω => X.size J t ω - barrier t) (q := q)
    (fun t _ => (((J t).continuous.norm.measurable.comp (X.meas t)).sub measurable_const))
    (fun ω => (hc.comp (continuousOn_id.prodMk (X.cont ω))
      (fun t ht => ⟨ht,mem_univ _⟩)).sub hb)

lemma measG (hd : MeasurableSet (noStop q (X.size J))) :
    MeasurableSet (typical q (X.size J)) := by
  have hc : Continuous (cutoff q) := by unfold cutoff; fun_prop
  exact hd.inter (measurableSet_eq_fun
    (hc.measurable.comp ((J q).continuous.norm.measurable.comp (X.meas q))) measurable_const)

end Paths

/-- Closed test using countably many coordinates, valid on continuous paths. -/
def bounded (q : ℝ) (n : ℕ) : Set (ℝ → E) :=
  {u | ∀ k, ‖u (TopologicalSpace.denseSeq (Ici q) k)‖ ≤ n}

omit [NormedSpace ℝ E] in
lemma bounded_meas (q : ℝ) (n : ℕ) : MeasurableSet (bounded (E := E) q n) := by
  unfold bounded
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _).norm measurable_const

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma mem_bounded {u : ℝ → E} (hc : ContinuousOn u (Ici q)) (n : ℕ) :
    u ∈ bounded q n ↔ ∀ t ≥ q, ‖u t‖ ≤ n := (dense_bound hc.norm n).symm

end Ordered.ScaleEvolution
end
