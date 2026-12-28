-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Ordered.Proofs.BulkReference

/-! Finite lists determine the annular law. Construct it even if the
matching theorem gives only separate limits, with no candidate state.
Projectivity follows from uniqueness of the finite-dimensional limits. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk
open WeakSlabs

variable {U : Set Space} {p : Parameters} {R : ℝ} {P Q : State}

/-- Smear vectors include the empty list and lists with repetitions. -/
def vector (L : RingLaw) {ι : Type} (f : ι → ↥(regionTests U)) : ProbabilityMeasure (ι → ℝ) :=
  L.law.map (fun ω i => L.lift ω (f i).val)

def target (Q : State) {ι : Type} (f : ι → ↥(regionTests U)) : ProbabilityMeasure (ι → ℝ) :=
  Q.map (fun X i => X (f i).val)

theorem map_vector (L : RingLaw) {ι κ : Type} (f : ι → ↥(regionTests U)) (e : κ → ι) :
    (vector L f).map (fun y i => y (e i)) = vector L (f ∘ e) := by
  have hf : Measurable (fun ω i => L.lift ω (f i).val) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp L.measurable
  have he : Measurable (fun (y : ι → ℝ) i => y (e i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  apply Subtype.ext
  change (L.law.toMeasure.map _).map _ = L.law.toMeasure.map _
  rw [Measure.map_map he hf]
  rfl

theorem project {r : ℕ → RingLaw} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → ↥(regionTests U)} {ν : ProbabilityMeasure (ι → ℝ)}
    (h : Tendsto (fun j => vector (r j) f) atTop (𝓝 ν)) (e : κ → ι) :
    Tendsto (fun j => vector (r j) (f ∘ e)) atTop
      (𝓝 (ν.map (fun y i => y (e i)))) := by
  have he : Continuous (fun (y : ι → ℝ) i => y (e i)) :=
    continuous_pi fun i => continuous_apply _
  exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h he).congr'
    (Eventually.of_forall fun j => map_vector (r j) f e)

theorem target_marginal {ι : Type} (Q : State) (f : ι → ↥(regionTests U)) :
    (target Q f).toMeasure = (marginal Q U).map (fun y i => y (f i)) := by
  have hf : Measurable (fun (y : Inside U) i => y (f i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rw [marginal,Measure.map_map hf (measurable_observe _)]
  rfl

theorem weak_of_marginal {r : ℕ → RingLaw} (hp : WeakLists r P U)
    (he : marginal Q U = marginal P U) : WeakLists r Q U := by
  intro d f
  have ht : target Q f = target P f := by
    apply Subtype.ext
    change (target Q f).toMeasure = (target P f).toMeasure
    rw [target_marginal,target_marginal,he]
  change Tendsto _ _ (𝓝 (target Q f))
  rw [ht]
  exact hp d f

def HasLimits (r : ℕ → RingLaw) (U : Set Space) : Prop :=
  ∀ (d : ℕ) (f : Fin d → ↥(regionTests U)), ∃ ν,
    Tendsto (fun j => vector (r j) f) atTop (𝓝 ν)

variable {r t : ℕ → RingLaw}

theorem HasLimits.finset (h : HasLimits r U) (I : Finset ↥(regionTests U)) :
    ∃ ν, Tendsto (fun j => vector (r j) (fun i : ↥I => i.val)) atTop (𝓝 ν) := by
  let e := Fintype.equivFin ↥I
  obtain ⟨ν,hν⟩ := h _ (fun k => (e.symm k).val)
  exact ⟨_,by simpa only [Function.comp_def, Equiv.symm_apply_apply] using project hν e⟩

theorem HasLimits.state (h : HasLimits r U) : ∃ Q, WeakLists r Q U := by
  choose ν hν using h.finset
  let M := fun I => (ν I).toMeasure
  have hp : IsProjectiveMeasureFamily (α := fun _ : ↥(regionTests U) => ℝ) M := by
    intro I J hJI
    let e : ↥J → ↥I := fun j => ⟨j.val,hJI j.property⟩
    have he : ν J = (ν I).map (fun y j => y (e j)) :=
      tendsto_nhds_unique (hν J) (project (hν I) e)
    exact congrArg ProbabilityMeasure.toMeasure he
  have : ∀ I, IsProbabilityMeasure (M I) := fun I => (ν I).property
  let μ : ProbabilityMeasure (Inside U) :=
    ⟨projectiveLimit M hp,(isProjectiveLimit_projectiveLimit hp).isProbabilityMeasure⟩
  let Q := μ.map (pad U)
  have hQ : marginal Q U = μ.toMeasure := by
    rw [marginal, show Q = μ.map (pad U) from rfl,ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_observe _) (measurable_pad _),
      show observe U ∘ pad U = id from funext (observe_pad U), Measure.map_id]
  refine ⟨Q,fun d f => ?_⟩
  let I := Finset.univ.image f
  let e : Fin d → ↥I := fun k => ⟨f k,Finset.mem_image_of_mem f (Finset.mem_univ k)⟩
  have he : target Q f = (ν I).map (fun y j => y (e j)) := by
    apply Subtype.ext
    change (target Q f).toMeasure = (ν I).toMeasure.map (fun y j => y (e j))
    have hm : μ.toMeasure.map I.restrict = (ν I).toMeasure :=
      isProjectiveLimit_projectiveLimit hp I
    have hi : Measurable (fun (y : ↥I → ℝ) j => y (e j)) :=
      Measurable.of_eval fun j => measurable_pi_apply _
    rw [target_marginal,hQ,← hm,Measure.map_map hi I.measurable_restrict]
    rfl
  change Tendsto _ _ (𝓝 (target Q f))
  rw [he]
  exact project (hν I) e

/-- The form of joint graph / ring matching which requires no preexisting
probability measure on a space of fields. There is no common mesh index. -/
def CommonLimits (r t : ℕ → RingLaw) (U : Set Space) : Prop :=
  ∀ (d : ℕ) (f : Fin d → ↥(regionTests U)), ∃ ν,
    Tendsto (fun j => vector (r j) f) atTop (𝓝 ν) ∧
    Tendsto (fun j => vector (t j) f) atTop (𝓝 ν)

theorem CommonLimits.state (h : CommonLimits r t U) :
    ∃ Q, WeakLists r Q U ∧ WeakLists t Q U := by
  have hr : HasLimits r U := fun d f => (h d f).imp fun _ h => h.1
  obtain ⟨Q,hQ⟩ := hr.state
  refine ⟨Q,hQ,fun d f => ?_⟩
  obtain ⟨ν,hν,ht⟩ := h d f
  have he : ν = target Q f := tendsto_nhds_unique hν (hQ d f)
  rw [he] at ht
  exact ht

/-- The actual finite chart uses the lattice origin as the center. The
smear in the placed coordinates is obtained by translating the test. -/
def Sequence.placed (a : Sequence p R) (c : E) (j : ℕ) : RingLaw where
  Ω := (a.smears j).Ω
  law := (a.smears j).law
  lift := act (LinearIsometryEquiv.refl ℝ E) c ∘ (a.smears j).lift
  measurable := (measurable_act _ _).comp (a.smears j).measurable

theorem Sequence.matches_of_placed (a : Sequence p R) {c : E}
    (h : WeakLists (a.placed c) Q (annulus c R)) : a.Matches (place Q (-c)) := by
  intro d f
  let g := LinearIsometryEquiv.refl ℝ E
  have hpre : move g (-c) ⁻¹' annulus 0 R = annulus c R := by
    ext x
    simp [annulus,g,Transport.move_apply,dist_eq_norm,sub_eq_add_neg]
  let u : Fin d → ↥(regionTests (annulus c R)) := fun i =>
    ⟨pull g (-c) (f i).val, hpre ▸ Transport.pull_mem g (-c) (f i).property⟩
  have hf : Measurable (fun X : Field => fun i => X (f i).val) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have he : target (place Q (-c)) f = target Q u := by
    apply Subtype.ext
    change (Q.toMeasure.map (act g (-c))).map (fun X i => X (f i).val) = _
    rw [Measure.map_map hf (measurable_act _ _)]
    rfl
  change Tendsto _ _ (𝓝 (target (place Q (-c)) f))
  rw [he]
  apply (h d u).congr'
  refine Eventually.of_forall fun j => ?_
  have hu : (fun ω i => (a.placed c j).lift ω (u i).val) =
      (fun ω i => (a.smears j).lift ω (f i).val) := by
    funext ω i
    change act g (-c) (act g c ((a.smears j).lift ω)) (f i).val = _
    exact congrFun (Transport.inverse_act g c _) _
  exact congrArg (a.smears j).law.map hu

end Ordered.Bulk
end
