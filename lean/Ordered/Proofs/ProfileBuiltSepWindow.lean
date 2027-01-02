-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame
public import Ordered.Proofs.SurfaceInputs

/-! The pinned cut law on a finite set of lattice sites. Tests of the inner sites are resampled and read the outer neighbours only, where the pinned estimate on the torus applies. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Ordered.Surface Ordered.Surface.Split Ordered.Comparison

variable {n s : ℕ} {κ : ℝ} {D : Finset QuarticField.Site} {p : QuarticField.Parameters}
  {S : QuarticField.Site → Prop} {η ζ : QuarticField.Pins D} {F : (↥D → ℝ) → ℝ}

/-- The inner sites and all their neighbours are in D. -/
structure SepInside (S : QuarticField.Site → Prop) (D : Finset QuarticField.Site) : Prop where
  member : ∀ i, S i → i ∈ D
  step : ∀ i j, S i → QuarticField.adj i j → j ∈ D

/-- The outer neighbours of the inner sites. -/
def SepOuter (S : QuarticField.Site → Prop) (j : QuarticField.Site) : Prop :=
  ¬S j ∧ ∃ i, S i ∧ QuarticField.adj i j

def sepIn (S : QuarticField.Site → Prop) (D : Finset QuarticField.Site) (i : ↥D) : Prop := S i.val

def sepRefresh (p : QuarticField.Parameters) (n : ℕ) (S : QuarticField.Site → Prop)
    (D : Finset QuarticField.Site) (η : QuarticField.Pins D) (F : (↥D → ℝ) → ℝ) : (↥D → ℝ) → ℝ :=
  conditional (sepIn S D) (bonds n D) (field p n D η) (quad p n _) (quart p n _)
    (clip n (In (sepIn S D))) F ∘ right (sepIn S D)

theorem sepRefresh_integral (p : QuarticField.Parameters) (η : QuarticField.Pins D)
    (hf : Surface.Reads D S F) :
    (∫ x, F x ∂cut p n D η) = ∫ x, sepRefresh p n S D η F x ∂cut p n D η := by
  let A := sepIn S D
  unfold cut
  rw [show QuarticField.cutEvent n D = clip n ↥D from rfl,clip_split n A]
  exact cut_resample A (bonds n D) (field p n D η) (quad p n _) (quart p n _)
    (fun _ _ => symmetric _ _ _) (qp p n) (clip_meas _ _) (clip_meas _ _)
    (fun y => clip_pos p n (Jl A (bonds n D)) (source A (bonds n D) (field p n D η) y))
    hf.1 hf.bound

theorem sepInside_field (w : SepInside S D) (p : QuarticField.Parameters)
    (η : QuarticField.Pins D) (i : In (sepIn S D)) :
    field p n D η i.val = QuarticField.mesh n ^ 3 * p.field := by
  unfold field
  rw [Finset.sum_eq_zero,add_zero]
  intro j _
  have ha : ¬QuarticField.adj i.val.val j.val := fun he =>
    (Finset.mem_sdiff.mp j.property).2 (w.step _ _ i.property he)
  exact mul_eq_zero.mpr (.inl (ite_eq_right ha))

theorem sepRefresh_local (w : SepInside S D) (p : QuarticField.Parameters)
    (η ζ : QuarticField.Pins D) (hf : Surface.Reads D S F) (φ ψ : ↥D → ℝ)
    (he : ∀ i : ↥D, SepOuter S i.val → φ i = ψ i) :
    sepRefresh p n S D η F φ = sepRefresh p n S D ζ F ψ := by
  let A := sepIn S D
  have hs : source A (bonds n D) (field p n D η) (right A φ) =
      source A (bonds n D) (field p n D ζ) (right A ψ) := by
    funext i
    rw [source,source,sepInside_field w,sepInside_field w]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : QuarticField.adj i.val.val j.val.val
    · exact congrArg (bonds n D i.val j.val * ·)
        (he j.val ⟨j.property,i.val.val,i.property,hj⟩)
    · simp [bonds,QuarticField.interaction,hj]
  have ht (x : In A → ℝ) : F (Split.join A x (right A φ)) =
      F (Split.join A x (right A ψ)) := by
    refine hf.2.2 _ _ fun i hi => ?_
    exact (join_left A x (right A φ) ⟨i,hi⟩).trans (join_left A x (right A ψ) ⟨i,hi⟩).symm
  simp only [sepRefresh,Function.comp_apply,conditional,Split.law]
  rw [hs]
  exact integral_congr_ae (ae_of_all _ ht)

theorem sepRefresh_reads (w : SepInside S D) (p : QuarticField.Parameters)
    (η : QuarticField.Pins D) (hf : Surface.Reads D S F) :
    Surface.Reads D (SepOuter S) (sepRefresh p n S D η F) := by
  let A := sepIn S D
  refine ⟨(conditional_measurable A (bonds n D) (field p n D η) (quad p n _) (quart p n _)
    (qp p n) (clip_meas _ _) hf.1).comp (right_measurable A),fun x => ⟨?_,?_⟩,
    sepRefresh_local w p η η hf⟩
  · exact integral_nonneg fun _ => (hf.2.1 _).1
  · exact le_of_abs_le (conditional_bound A (bonds n D) (field p n D η)
      (quad p n _) (quart p n _) (qp p n)
      (fun y => clip_pos p n (Jl A (bonds n D)) (source A (bonds n D) (field p n D η) y))
      hf.bound (right A x))

/-- Centers of cubes which cover the outer neighbours. All sites near them are in D. -/
structure SepCenters (n : ℕ) (S : QuarticField.Site → Prop) (D : Finset QuarticField.Site)
    (C : Finset QuarticField.Space) : Prop where
  cover : ∀ i, SepOuter S i → ∃ c ∈ C, dist (QuarticField.point n i) c ≤ 1/8
  free : ∀ c ∈ C, ∀ i, dist (QuarticField.point n i) c ≤ 3/8 → i ∈ D

theorem sep_layers (fit : Periodic.Fits n s D) (hd : AtQuarter p n s κ)
    {C : Finset QuarticField.Space} (hC : SepCenters n S D C)
    (hf : Surface.Reads D (SepOuter S) F)
    (ha : QuarticField.admissible n η) (ha' : QuarticField.admissible n ζ) :
    (∫ x, F x ∂cut p n D η) ≤ Real.exp (κ*C.card) * ∫ x, F x ∂cut p n D ζ := by
  let d := Periodic.chart p fit
  obtain ⟨y,hy,ey⟩ := d.extend ha
  obtain ⟨z,hz,ez⟩ := d.extend ha'
  have hs : ∀ c ∈ C, ∀ x ∈ Metric.closedBall c (1/8),
      ∀ i, ¬ d.A (residue n s i) → 1/4 ≤ dist (QuarticField.point n i) x := by
    intro c h x hx i hi
    by_contra! hlt
    have hle : dist (QuarticField.point n i) c ≤ 3/8 := by
      linarith [Metric.mem_closedBall.mp hx,dist_triangle (QuarticField.point n i) x c]
    exact hi ⟨⟨i,hC.free c h i hle⟩,rfl⟩
  have hh := hd d.A C hs (F ∘ d.read) (hf.1.comp d.measurable) (fun _ => hf.2.1 _)
    (fun φ ψ he => hf.2.2 _ _ fun i hi => he i.val (hC.cover _ hi)) y hy z hz
  change d.given F y ≤ _ * d.given F z at hh
  rw [d.transport,d.transport,ey,ez] at hh
  exact hh

/-- Restrict the periodic cut law to the sites of D and condition on the outside. -/
theorem sep_torus_average (fit : Periodic.Fits n s D) (hf : Measurable F) (hb : ∀ x, |F x| ≤ 1) :
    let d := Periodic.chart p fit
    (∫ φ, F (d.read φ) ∂cutLaw p n s) =
      (∫ φ, (∫ x, F x ∂cut p n D (right d.A φ ∘ d.layer)) ∂cutLaw p n s) ∧
    Integrable (fun φ => ∫ x, F x ∂cut p n D (right d.A φ ∘ d.layer)) (cutLaw p n s) ∧
    ∀ᵐ φ ∂cutLaw p n s, QuarticField.admissible n (B := D) (right d.A φ ∘ d.layer) := by
  intro d
  obtain ⟨h1,h2⟩ := averageOutside_eq p d.A (hf.comp d.measurable) (fun x => hb (d.read x))
  have he : averageOutside p d.A (F ∘ d.read) =
      fun φ => ∫ x, F x ∂cut p n D (right d.A φ ∘ d.layer) := by
    funext φ
    rw [← d.transport F]
    rfl
  rw [he] at h1 h2
  refine ⟨h1,h2,?_⟩
  filter_upwards [outside_admissible p d.A] with φ hφ
  exact fun j => hφ (d.layer j)

/-- The law with fixed admissible pins against the periodic cut law. -/
theorem sep_compare (fit : Periodic.Fits n s D) (hd : AtQuarter p n s κ)
    {C : Finset QuarticField.Space} (hC : SepCenters n S D C)
    (hf : Surface.Reads D (SepOuter S) F) (ha : QuarticField.admissible n η) :
    (∫ x, F x ∂cut p n D η) ≤
      Real.exp (κ*C.card) * ∫ φ, F ((Periodic.chart p fit).read φ) ∂cutLaw p n s := by
  have := cutLaw_prob p n s
  obtain ⟨h1,h2,h3⟩ := sep_torus_average (p := p) fit hf.1 hf.bound
  rw [h1]
  have h := integral_mono_ae (integrable_const (∫ x, F x ∂cut p n D η))
    (h2.const_mul (Real.exp (κ*C.card))) (h3.mono fun φ hφ => sep_layers fit hd hC hf ha hφ)
  rwa [integral_const,probReal_univ,one_smul,integral_const_mul] at h

end Ordered.Profile.Built
end
