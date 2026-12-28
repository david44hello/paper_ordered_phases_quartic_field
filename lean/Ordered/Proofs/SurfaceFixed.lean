-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Extremal
public import Ordered.Proofs.SurfaceChart

/-! Fixed-width comparison on the layer, followed by exact resampling
of the core. Only the former step uses the estimate of [G]. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Surface

open Split Ordered.Comparison

variable {n s : ℕ} {p : Parameters} {B : Finset Site}
  {b : ℝ} {η ζ : Pins B} {F : (↥B → ℝ) → ℝ}

/-- [G] Proposition 2.2 at w = 1/4, only for the periodic cut law at the
given parameters. All sites outside A are conditioned. Each closed covering cube
must be at distance at least 1/4 from every lift of the conditioned spins.
The normalized integral is the specified version even at cut endpoints. -/
def AtQuarter (p : Parameters) (n s : ℕ) (b : ℝ) : Prop :=
  ∀ (A : Torus n s → Prop) (C : Finset Space),
    (∀ c ∈ C, ∀ x ∈ Metric.closedBall c (1/8), ∀ z, ¬ A (residue n s z) →
      1/4 ≤ dist (point n z) x) →
    ∀ G : Spins n s → ℝ, Measurable G → (∀ x, G x ∈ Icc (0:ℝ) 1) →
    (∀ φ ψ, (∀ z, (∃ c ∈ C, dist (point n z) c ≤ 1/8) →
       φ (residue n s z) = ψ (residue n s z)) → G φ = G ψ) →
    ∀ y ∈ clip n (Out A), ∀ y' ∈ clip n (Out A),
      let H := conditional A (interaction n adj) (bulk p n _)
        (quad p n _) (quart p n _) (clip n (In A)) G
      H y ≤ Real.exp (b*C.card) * H y'

def FixedDistance (p : Parameters) (b : ℝ) : Prop :=
  ∀ s, ∀ᶠ n in atTop, AtQuarter p n s b

def Reads (B : Finset Site) (U : Site → Prop) (F : (↥B → ℝ) → ℝ) : Prop :=
  Measurable F ∧ (∀ φ, F φ ∈ Icc (0:ℝ) 1) ∧
    ∀ φ ψ, (∀ i : ↥B, U i.val → φ i = ψ i) → F φ = F ψ

theorem Reads.bound {U : Site → Prop} (h : Reads B U F) (x : ↥B → ℝ) : |F x| ≤ 1 :=
  (abs_of_nonneg (h.2.1 x).1).trans_le (h.2.1 x).2

/-- Apply the fixed-distance comparison to any two pinned laws in the
intermediate cube, on tests reading only the shell of the inner cube. -/
theorem compare_layer (h : Middle n s B) (hs : 8 ≤ (side s : ℝ)) (hn : mesh n ≤ 1/8)
    (hb : 0 ≤ b) (hd : AtQuarter p n s b) (hf : Reads B (Layer n s) F)
    (ha : admissible n η) (ha' : admissible n ζ) :
    (∫ x, F x ∂cut p n B η) ≤ Real.exp ((24*b)*(side s : ℝ)^2) * ∫ x, F x ∂cut p n B ζ := by
  have r : Periodic.Fits n s B := fun _ => h.buffer hs hn
  let d := Periodic.chart p r
  obtain ⟨y,hy,ey⟩ := d.extend ha
  obtain ⟨z,hz,ez⟩ := d.extend ha'
  have hc : ∀ c ∈ faces (side s), ∀ x ∈ Metric.closedBall c (1/8),
      ∀ i, ¬ d.A (residue n s i) → 1/4 ≤ dist (point n i) x := by
    intro c hc x hx i hi
    by_contra! hlt
    have hle : dist (point n i) c ≤ 3/8 := by
      linarith [Metric.mem_closedBall.mp hx,dist_triangle (point n i) x c]
    exact hi ⟨⟨i,faces_buffer h hs c hc i hle⟩,rfl⟩
  have hh := hd d.A _ hc (F ∘ d.read) (hf.1.comp d.measurable) (fun _ => hf.2.1 _)
    (fun φ ψ he => hf.2.2 _ _ fun i hi => he i.val (faces_cover hs hn hi)) y hy z hz
  change d.given F y ≤ _ * d.given F z at hh
  rw [d.transport,d.transport,ey,ez] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (faces_card _) hb).trans_eq (by ring)))
    (integral_nonneg fun x => (hf.2.1 x).1))

def coreSet (n s : ℕ) (B : Finset Site) (i : ↥B) := Core n s i.val

def resampled (p : Parameters) (n s : ℕ) (B : Finset Site) (η : Pins B)
    (F : (↥B → ℝ) → ℝ) :=
  let A := coreSet n s B
  conditional A (bonds n B) (field p n B η) (quad p n _) (quart p n _)
    (clip n (In A)) F ∘ right A

theorem clip_split {I : Type} (n : ℕ) (A : I → Prop) :
    clip n I = joint A (clip n (In A)) (clip n (Out A)) := by
  ext φ
  refine ⟨fun hf => ⟨fun i => hf i.val,fun i => hf i.val⟩, fun h i => ?_⟩
  by_cases hi : A i
  · exact h.1 ⟨i,hi⟩
  · exact h.2 ⟨i,hi⟩

theorem replace_core (p : Parameters) (η : Pins B)
    (hf : Reads B (fun i => point n i ∈ inner s) F) :
    (∫ x, F x ∂cut p n B η) = ∫ x, resampled p n s B η F x ∂cut p n B η := by
  let A := coreSet n s B
  unfold cut
  rw [show cutEvent n B = clip n ↥B from rfl,clip_split n A]
  exact cut_resample A (bonds n B) (field p n B η) (quad p n _) (quart p n _)
    (fun _ _ => symmetric _ _ _) (qp p n) (clip_meas _ _) (clip_meas _ _)
    (fun y => clip_pos p n (Jl A (bonds n B)) (source A (bonds n B) (field p n B η) y))
    hf.1 hf.bound

theorem core_field (h : Middle n s B) (p : Parameters) (η : Pins B)
    (i : In (coreSet n s B)) : field p n B η i.val = mesh n ^ 3 * p.field := by
  unfold field
  rw [Finset.sum_eq_zero,add_zero]
  intro j _
  have ha : ¬adj i.val.val j.val := fun he =>
    (Finset.mem_sdiff.mp j.property).2 (h.inner_subset (core_step i.property he))
  exact mul_eq_zero.mpr (.inl (ite_eq_right ha))

/-- The conditional test is independent of the remote pins, and of every
spin outside the shell. This statement is pointwise for all spin values. -/
theorem local_core (h : Middle n s B) (p : Parameters) (η ζ : Pins B)
    (hf : Reads B (fun i => point n i ∈ inner s) F)
    (φ ψ : ↥B → ℝ) (he : ∀ i : ↥B, Layer n s i.val → φ i = ψ i) :
    resampled p n s B η F φ = resampled p n s B ζ F ψ := by
  let A := coreSet n s B
  have hs : source A (bonds n B) (field p n B η) (right A φ) =
      source A (bonds n B) (field p n B ζ) (right A ψ) := by
    funext i
    rw [source,source,core_field h,core_field h]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : adj i.val.val j.val.val
    · exact congrArg (bonds n B i.val j.val * ·)
        (he j.val ⟨core_step i.property hj,j.property⟩)
    · simp [bonds,interaction,hj]
  have ht (x : In A → ℝ) : F (Split.join A x (right A φ)) =
      F (Split.join A x (right A ψ)) := by
    refine hf.2.2 _ _ fun i hi => ?_
    by_cases hc : A i
    · exact (join_left A x (right A φ) ⟨i,hc⟩).trans (join_left A x (right A ψ) ⟨i,hc⟩).symm
    · exact (join_right A x (right A φ) ⟨i,hc⟩).trans
        ((he i ⟨hi,hc⟩).trans (join_right A x (right A ψ) ⟨i,hc⟩).symm)
  simp only [resampled,Function.comp_apply,conditional,Split.law]
  rw [hs]
  exact integral_congr_ae (ae_of_all _ ht)

theorem reads_layer (h : Middle n s B) (p : Parameters) (η : Pins B)
    (hf : Reads B (fun i => point n i ∈ inner s) F) :
    Reads B (Layer n s) (resampled p n s B η F) := by
  let A := coreSet n s B
  refine ⟨(conditional_measurable A (bonds n B) (field p n B η) (quad p n _) (quart p n _)
    (qp p n) (clip_meas _ _) hf.1).comp (right_measurable A),fun x => ⟨?_,?_⟩,
    local_core h p η η hf⟩
  · exact integral_nonneg fun _ => (hf.2.1 _).1
  · exact le_of_abs_le (conditional_bound A (bonds n B) (field p n B η)
      (quad p n _) (quart p n _) (qp p n)
      (fun y => clip_pos p n (Jl A (bonds n B)) (source A (bonds n B) (field p n B η) y))
      hf.bound (right A x))

theorem compare_cut (h : Middle n s B) (hs : 8 ≤ (side s : ℝ)) (hn : mesh n ≤ 1/8)
    (hb : 0 ≤ b) (hd : AtQuarter p n s b) (hf : Reads B (fun i => point n i ∈ inner s) F)
    (ha : admissible n η) (ha' : admissible n ζ) :
    (∫ x, F x ∂cut p n B η) ≤ Real.exp ((24*b)*(side s : ℝ)^2) * ∫ x, F x ∂cut p n B ζ := by
  have he : resampled p n s B ζ F = resampled p n s B η F :=
    funext fun x => local_core h p ζ η hf x x (fun _ _ => rfl)
  rw [replace_core p η hf,replace_core p ζ hf,he]
  exact compare_layer h hs hn hb hd (reads_layer h p η hf) ha ha'

end Ordered.Surface
end
