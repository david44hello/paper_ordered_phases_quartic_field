-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkGeometry
public import Ordered.Proofs.SurfaceFixed

/-! Annular version of the resampling argument of SurfaceFixed. Upon
resampling all observed sites, the conditional test is independent of
the distant pins and reads just the two exterior layers. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

open Ordered.Comparison Ordered.Surface Ordered.Surface.Split

variable {n s : ℕ} {R b : ℝ} {D : Finset Site} {p : Parameters}
  {η ζ : Pins D} {F : (↥D → ℝ) → ℝ}

theorem on_layers (w : Window n R D) (hR : 4 ≤ R) (hn : mesh n ≤ 1/32)
    (fit : Periodic.Fits n s D) (hb : 0 ≤ b) (hd : AtQuarter p n s b)
    (hf : Reads D (Separators n R) F) (ha : admissible n η) (ha' : admissible n ζ) :
    (∫ x, F x ∂cut p n D η) ≤ Real.exp (b*area*R^2) * ∫ x, F x ∂cut p n D ζ := by
  let d := Periodic.chart p fit
  obtain ⟨C,card,hc,hfree⟩ := layer_cover w hR hn
  obtain ⟨y,hy,ey⟩ := d.extend ha
  obtain ⟨z,hz,ez⟩ := d.extend ha'
  have hs : ∀ c ∈ C, ∀ x ∈ Metric.closedBall c (1/8),
      ∀ i, ¬ d.A (residue n s i) → 1/4 ≤ dist (point n i) x := by
    intro c h x hx i hi
    by_contra! hlt
    have hle : dist (point n i) c ≤ 3/8 := by
      linarith [Metric.mem_closedBall.mp hx,dist_triangle (point n i) x c]
    exact hi ⟨⟨i,hfree c h i hle⟩,rfl⟩
  have hh := hd d.A C hs (F ∘ d.read) (hf.1.comp d.measurable) (fun _ => hf.2.1 _)
    (fun φ ψ he => hf.2.2 _ _ fun i hi => he i.val (hc _ hi)) y hy z hz
  change d.given F y ≤ _ * d.given F z at hh
  rw [d.transport,d.transport,ey,ez] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left card hb).trans_eq (by ring)))
    (integral_nonneg fun x => (hf.2.1 x).1))

def inside (n : ℕ) (R : ℝ) (D : Finset Site) (i : ↥D) := Seen n R i.val

def refresh (p : Parameters) (n : ℕ) (R : ℝ) (D : Finset Site) (η : Pins D)
    (F : (↥D → ℝ) → ℝ) :=
  let A := inside n R D
  conditional A (bonds n D) (field p n D η) (quad p n _) (quart p n _)
    (clip n (In A)) F ∘ right A

theorem refresh_integral (p : Parameters) (η : Pins D) (hf : Reads D (Seen n R) F) :
    (∫ x, F x ∂cut p n D η) = ∫ x, refresh p n R D η F x ∂cut p n D η := by
  let A := inside n R D
  unfold cut
  rw [show cutEvent n D = clip n ↥D from rfl,clip_split n A]
  exact cut_resample A (bonds n D) (field p n D η) (quad p n _) (quart p n _)
    (fun _ _ => symmetric _ _ _) (qp p n) (clip_meas _ _) (clip_meas _ _)
    (fun y => clip_pos p n (Jl A (bonds n D)) (source A (bonds n D) (field p n D η) y))
    hf.1 hf.bound

theorem inside_field (w : Window n R D) (hR : 4 ≤ R) (hn : mesh n ≤ 1/32)
    (p : Parameters) (η : Pins D) (i : In (inside n R D)) :
    field p n D η i.val = mesh n ^ 3 * p.field := by
  unfold field
  rw [Finset.sum_eq_zero,add_zero]
  intro j _
  have ha : ¬adj i.val.val j.val := fun he =>
    (Finset.mem_sdiff.mp j.property).2 (w.neighbor hR hn i.property he)
  exact mul_eq_zero.mpr (.inl (ite_eq_right ha))

theorem refresh_local (w : Window n R D) (hR : 4 ≤ R) (hn : mesh n ≤ 1/32)
    (p : Parameters) (η ζ : Pins D) (hf : Reads D (Seen n R) F)
    (φ ψ : ↥D → ℝ) (he : ∀ i : ↥D, Separators n R i.val → φ i = ψ i) :
    refresh p n R D η F φ = refresh p n R D ζ F ψ := by
  let A := inside n R D
  have hs : source A (bonds n D) (field p n D η) (right A φ) =
      source A (bonds n D) (field p n D ζ) (right A ψ) := by
    funext i
    rw [source,source,inside_field w hR hn,inside_field w hR hn]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : adj i.val.val j.val.val
    · exact congrArg (bonds n D i.val j.val * ·)
        (he j.val ⟨j.property,i.val.val,i.property,hj⟩)
    · simp [bonds,interaction,hj]
  have ht (x : In A → ℝ) : F (Split.join A x (right A φ)) =
      F (Split.join A x (right A ψ)) := by
    refine hf.2.2 _ _ fun i hi => ?_
    exact (join_left A x (right A φ) ⟨i,hi⟩).trans (join_left A x (right A ψ) ⟨i,hi⟩).symm
  simp only [refresh,Function.comp_apply,conditional,Split.law]
  rw [hs]
  exact integral_congr_ae (ae_of_all _ ht)

theorem refresh_reads (w : Window n R D) (hR : 4 ≤ R) (hn : mesh n ≤ 1/32)
    (p : Parameters) (η : Pins D) (hf : Reads D (Seen n R) F) :
    Reads D (Separators n R) (refresh p n R D η F) := by
  let A := inside n R D
  refine ⟨(conditional_measurable A (bonds n D) (field p n D η) (quad p n _) (quart p n _)
    (qp p n) (clip_meas _ _) hf.1).comp (right_measurable A),fun x => ⟨?_,?_⟩,
    refresh_local w hR hn p η η hf⟩
  · exact integral_nonneg fun _ => (hf.2.1 _).1
  · exact le_of_abs_le (conditional_bound A (bonds n D) (field p n D η)
      (quad p n _) (quart p n _) (qp p n)
      (fun y => clip_pos p n (Jl A (bonds n D)) (source A (bonds n D) (field p n D η) y))
      hf.bound (right A x))

/-- The [G] estimate on the two separating layers now controls all
observations, uniformly in both choices of admissible pins. -/
theorem pinned_comparison (w : Window n R D) (hR : 4 ≤ R) (hn : mesh n ≤ 1/32)
    (fit : Periodic.Fits n s D) (hb : 0 ≤ b) (hd : AtQuarter p n s b)
    (hf : Reads D (Seen n R) F) (ha : admissible n η) (ha' : admissible n ζ) :
    (∫ x, F x ∂cut p n D η) ≤ Real.exp (b*area*R^2) * ∫ x, F x ∂cut p n D ζ := by
  have he : refresh p n R D ζ F = refresh p n R D η F :=
    funext fun x => refresh_local w hR hn p ζ η hf x x (fun _ _ => rfl)
  rw [refresh_integral p η hf,refresh_integral p ζ hf,he]
  exact on_layers w hR hn fit hb hd (refresh_reads w hR hn p η hf) ha ha'

end Ordered.Bulk
end
