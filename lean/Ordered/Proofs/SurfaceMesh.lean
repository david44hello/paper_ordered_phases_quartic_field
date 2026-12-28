-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Statements
public import Ordered.Proofs.SurfaceCost

/-! Actual lattice fields on exhausting boxes and periodic tori.
The observation and mixing arguments are adapted from the author's earlier library,
QuarticField.ChartObservation and CompareLaws (Dave Goel, Apache-2.0). -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Surface

open Ordered.Comparison

variable {n s : ℕ} {p : Parameters} {B D : Finset Site}
  {κ b : ℝ} {F : Field → ℝ} {P T Q : State}

theorem cylinder_eq (hf : Cylinder (inner s) F) {X Y : Field}
    (he : observe (inner s) X = observe (inner s) Y) : F X = F Y := by
  obtain ⟨I,u,_,rfl⟩ := hf
  simp only [he]

theorem cylinder_reads (hf : Cylinder (inner s) F) (B : Finset Site) (n : ℕ) :
    Reads B (fun i => point n i ∈ inner s) (F ∘ boxField n B) := by
  refine ⟨hf.measurable.comp (measurable_boxField _ _),fun _ => hf.unit _,fun φ ψ h => ?_⟩
  apply cylinder_eq hf
  funext f
  unfold observe boxField
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : f.val (point n i.val) = 0
  · simp [he]
  rw [h i (f.property (subset_tsupport _ he))]

/-- An integer physical translation is an exact lattice translation for
every mesh. This avoids any covariance assumption on the continuum law. -/
def vec (v : Site) : Space := fun i => v i

def offset (n : ℕ) (v : Site) : Site := fun i => 2^(n+1) * v i

theorem point_add (n : ℕ) (v x : Site) :
    point n (x + offset n v) = point n x + vec v := by
  funext i
  simp only [point,Pi.add_apply,offset,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    vec,mesh,inv_pow,mul_add,← mul_assoc,inv_mul_cancel₀ (show (2:ℝ)^(n+1) ≠ 0 by positivity),one_mul]

theorem point_sub (n : ℕ) (v x : Site) :
    point n (x - offset n v) = point n x + -vec v := by
  have he := point_add n v (x - offset n v)
  rw [sub_add_cancel] at he
  rw [he,add_neg_cancel_right]

theorem observable_translate (hf : Cylinder (inner s) F) (z : Space) :
    ContinuousObservable (F ∘ translateField z) := by
  refine ⟨hf.measurable.comp (measurable_translateField z), ⟨1,fun _ => hf.abs_le _⟩, ?_⟩
  intro X Y hx hy h
  obtain ⟨I, u, _, rfl⟩ := hf
  apply (u.continuous.tendsto _).comp
    (f := fun j => I.restrict (observe (inner s) (translateField z (X j))))
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_smear hx hy h (translateTest z i.val.val)

theorem box_read (hm : Middle n s B) (p : Parameters) (v : Site)
    (r : Box.Room B D (offset n v)) (η : Pins D)
    (hf : Cylinder (inner s) F) (φ : ↥D → ℝ) :
    F (translateField (vec v) (boxField n D φ)) =
      F (boxField n B ((Box.chart p n η r).read φ)) := by
  let e : ↥B → ↥D := fun i => (Box.sites r i).val
  have hi : Function.Injective e :=
    fun _ _ he => (Box.sites r).injective (Subtype.ext he)
  apply cylinder_eq hf
  funext f
  unfold observe translateField boxField
  congr 1
  symm
  refine Fintype.sum_of_injective e hi _ _ ?_ ?_
  · intro i he
    change f.val (point n i.val + -vec v) * φ i = 0
    rw [← point_sub]
    by_cases hz : f.val (point n (i.val - offset n v)) = 0
    · rw [hz,zero_mul]
    exact False.elim (he ⟨⟨_,hm.inner_subset (f.property (subset_tsupport _ hz))⟩,
      Subtype.ext (sub_add_cancel i.val (offset n v))⟩)
  · intro i
    change _ = f.val (point n (i.val + offset n v) + -vec v) * φ (e i)
    rw [point_add,add_neg_cancel_right]
    rfl

theorem torus_read (hm : Middle n s B) (p : Parameters) (r : Periodic.Fits n s B)
    (hf : Cylinder (inner s) F) (φ : Spins n s) :
    F (torusField n s φ) = F (boxField n B ((Periodic.chart p r).read φ)) := by
  apply cylinder_eq hf
  funext f
  let g := fun x : Site => f.val (point n x) * φ (residue n s x)
  change mesh n^3 * (∑' x, g x) = _
  have he (x) (hx : x ∉ B) : g x = 0 := by
    have h0 : f.val (point n x) = 0 := by
      by_contra hz
      exact hx (hm.inner_subset (f.property (subset_tsupport _ hz)))
    simp only [g,h0,zero_mul]
  rw [tsum_eq_sum he, ← Finset.sum_coe_sort]
  rfl

def Within (C ε a b : ℝ) := a ≤ C*b + ε ∧ b ≤ C*a + ε

theorem average {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C ε b : ℝ} {f : Ω → ℝ} (hi : Integrable f μ)
    (h : ∀ᵐ x ∂μ, Within C ε (f x) b) : Within C ε (∫ x, f x ∂μ) b := by
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae hi (integrable_const (C*b+ε)) (h.mono fun _ h => h.1)
  · have hu := integral_mono_ae (integrable_const b) ((hi.const_mul C).add (integrable_const ε))
      (h.mono fun _ h => h.2)
    simp only [Pi.add_apply,integral_add (hi.const_mul _) (integrable_const _),
      integral_const,probReal_univ,one_smul,integral_const_mul] at hu
    exact hu

theorem periodic_eq (p : Parameters) (n s : ℕ) :
    (periodic p n s).toMeasure = full p n (interaction n adj) (bulk p n (Torus n s)) := by
  change full p n (interaction n adj) (fun _ : Torus n s => mesh n^3 * p.field + 0) = _
  simp only [add_zero]
  rfl

/-- Both comparisons on the actual uncut mixture and torus. The ε term
is uniform over tests, box sizes and the law of the remote pins. -/
theorem mesh_compare (v : Site) (hs : 8 ≤ (side s : ℝ)) (hn : mesh n ≤ 1/8)
    (hD : ∀ x, ‖point n x‖ ≤ (side s : ℝ)/2 + ‖vec v‖ → x ∈ D)
    (ht : Tail n κ (periodic p n s).toMeasure)
    (hp : ∀ η : Pins D, admissible n η → Tail n κ (pinned p n D η).toMeasure)
    (hb : 0 ≤ b) (hd : AtQuarter p n s b)
    (hq : Mixture p n D Q) (hf : Cylinder (inner s) F) :
    let C := Real.exp ((24*b)*(side s : ℝ)^2)
    Within C ((1+C)*cutError κ n s) (∫ X, (F ∘ translateField (vec v)) X ∂Q.toMeasure)
      (∫ X, F X ∂(torusState p n s).toMeasure) := by
  obtain ⟨B,hm⟩ := exists_middle n s
  have hfree (x) (hx : x ∈ B ∪ exteriorSites B) : x + offset n v ∈ D := by
    apply hD
    rw [point_add]
    exact (norm_add_le _ _).trans (add_le_add (hm.buffer hs hn hx).le le_rfl)
  have r : Box.Room B D (offset n v) := ⟨fun i hi => hfree i (Finset.mem_union_left _ hi),
    fun j hj => hfree j (Finset.mem_union_right _ hj)⟩
  have fit : Periodic.Fits n s B := fun _ => hm.buffer hs hn
  obtain ⟨ν,ha,hi,he⟩ := MixIntegral.average hq (observable_translate hf (vec v)).1
    (fun _ => hf.unit _)
  have he' : (∫ X, F X ∂(torusState p n s).toMeasure) =
      ∫ φ, F (torusField n s φ) ∂(periodic p n s).toMeasure :=
    integral_map (measurable_torusField n s).aemeasurable hf.measurable.aestronglyMeasurable
  rw [he,he']
  refine average hi ?_
  filter_upwards [ha] with η hη
  simp only [Function.comp_apply]
  simp_rw [box_read hm p v r η hf,torus_read hm p fit hf]
  rw [periodic_eq] at ht ⊢
  have hp' : Tail n κ (full p n (bonds n D) (field p n D η)) := hp η hη
  have hsym : ∀ i j, bonds n D i j = bonds n D j i := fun _ _ => symmetric _ _ _
  have hr := cylinder_reads hf B n
  exact ⟨(Box.chart p n η r).compare (Periodic.chart p fit) hsym (symmetric _)
      hm hs hn hp' ht hb hd hr,
    (Periodic.chart p fit).compare (Box.chart p n η r) (symmetric _) hsym
      hm hs hn ht hp' hb hd hr⟩

/-- Pass to the common mesh subsequence chosen by the box limit. -/
theorem translated_cylinders (v : Site) (hs : 8 ≤ (side s : ℝ)) (hκ : 0 < κ) (ht : Cutoff p κ)
    (hb : 0 ≤ b) (hd : Surface.FixedDistance p b)
    (hp : BoxLimit p P) (hr : Reference p s T)
    (hf : Cylinder (inner s) F) :
    let C := Real.exp ((24*b)*(side s : ℝ)^2)
    (∫ X, F X ∂(P.map (translateField (vec v))).toMeasure) ≤ C * (∫ X, F X ∂T.toMeasure) ∧
    (∫ X, F X ∂T.toMeasure) ≤ C * (∫ X, F X ∂(P.map (translateField (vec v))).toMeasure) := by
  obtain ⟨m,D,Q,hex,hq,hl⟩ := hp
  let C := Real.exp ((24*b)*(side s : ℝ)^2)
  have he : ∀ᶠ j in atTop, Within C ((1+C)*cutError κ (m j) s)
      (∫ X, (F ∘ translateField (vec v)) X ∂(Q j).toMeasure) (∫ X, F X ∂(torusState p (m j) s).toMeasure) := by
    filter_upwards [hex.1.eventually fine,hex.1.eventually (ht s),hex.1.eventually (hd s),
      hex.2.2 ((side s : ℝ)/2 + ‖vec v‖)] with j hn ht' hd' he'
    exact mesh_compare v hs hn he' ht'.1 (ht'.2 (D j) (hex.2.1 j)) hb hd' (hq j) hf
  have hP := hl.2.2 _ (observable_translate hf (vec v))
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_translateField _).aemeasurable hf.measurable.aestronglyMeasurable]
  have hT := (hr.2.2.2 _ hf.observable).comp hex.1
  have hδ := ((cutError_tendsto hκ s).comp hex.1).const_mul (1+C)
  rw [mul_zero] at hδ
  have h₁ := le_of_tendsto_of_tendsto hP ((hT.const_mul C).add hδ) (he.mono fun _ h => h.1)
  have h₂ := le_of_tendsto_of_tendsto hT ((hP.const_mul C).add hδ) (he.mono fun _ h => h.2)
  rw [add_zero] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem zero_map (P : State) : P.map (translateField (vec 0)) = P := by
  have he : translateField (vec 0) = id := by
    funext X f
    apply congrArg X
    apply TestFunction.ext
    intro x
    change f (x + -vec 0) = f x
    rw [show vec 0 = 0 by funext i; simp [vec],neg_zero,add_zero]
  rw [he]
  apply Subtype.ext
  exact Measure.map_id

theorem cylinders (hs : 8 ≤ (side s : ℝ)) (hκ : 0 < κ) (ht : Cutoff p κ)
    (hb : 0 ≤ b) (hd : Surface.FixedDistance p b)
    (hp : BoxLimit p P) (hr : Reference p s T)
    (hf : Cylinder (inner s) F) :
    let C := Real.exp ((24*b)*(side s : ℝ)^2)
    (∫ X, F X ∂P.toMeasure) ≤ C * (∫ X, F X ∂T.toMeasure) ∧
    (∫ X, F X ∂T.toMeasure) ≤ C * (∫ X, F X ∂P.toMeasure) := by
  have h := translated_cylinders 0 hs hκ ht hb hd hp hr hf
  rwa [zero_map] at h

end Ordered.Surface
end
