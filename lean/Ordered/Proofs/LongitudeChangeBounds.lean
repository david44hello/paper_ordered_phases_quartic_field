-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeChange
public import Ordered.Proofs.LongitudeBoundCross
public import Ordered.Proofs.LongitudeBoundRows
public import Ordered.Proofs.LongitudeImages

/-! The covariance estimate and the image tail are unchanged by
a varying coefficient. Only a single upper coefficient bound enters
the fourth-degree compensation. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology
namespace Ordered.Longitude.Rings.Realizes.Change

variable {T ι E : Type} [MeasurableSpace T] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Rings T ι E} {M : Meridian E}
    {b R P : ℝ} {ν : Measure T} [IsProbabilityMeasure ν] {U : ℕ → Interaction}
    {Y : Interaction} {g : ℕ → Grid b R} {W : G.Realizes M ν g P U Y}
    (Q : Change W) (hm : Tendsto (fun i => (g i).m) atTop atTop) (hp : 0 < P)
include hm hp

theorem images :
    ∃ B, ∀ n m : ℕ, n ≤ m →
      (∀ i, (Q.grid m i).ImageBounds (Q.grid n i) ((1/2:ℝ)^n) B) ∧
      (Q.limit m).ImageBounds (Q.limit n) ((1/2:ℝ)^n) B := by
  obtain ⟨a,ha⟩ := Set.finite_range (fun r => M.imageConstant P R (G.x r)) |>.bddAbove
  let C := max (max Q.cap (Coefficients.cap Q.cap)) |a|
  have hC : 0 ≤ C := le_max_of_le_right (abs_nonneg _)
  have h₁ (r : ι) : M.imageConstant P R (G.x r) ≤ C :=
    le_max_of_le_right ((ha (Set.mem_range_self r)).trans (le_abs_self a))
  have he (i k : ℕ) (t : T) :
      (Q.grid k i).K t t - (Q.grid k i).v t =
        ∑ j ∈ low k, M.imageTerm (g i) P (G.x (G.ring t)) j := by
    change (W.grid k i).K t t - (W.grid k i).v t = _
    rw [(W.grid_data k i).K, sub_self, sub_self, (W.grid_data k i).v, M.diagonal]
  have h₂ (i k : ℕ) (t : T) : |(Q.grid k i).K t t - (Q.grid k i).v t| ≤ C := by
    rw [he]
    have ht := M.image_sum_bound (g i) hp (G.x (G.ring t)) (low k)
      (show (0:ℝ) ≤ 1 by norm_num) (fun j _ => by simp [Cube.width])
    rw [mul_one] at ht
    exact ht.trans (h₁ _)
  refine ⟨GaussianSites.imageSize C,fun n m hn => ?_⟩
  have hi (i : ℕ) : (Q.grid m i).ImageBounds (Q.grid n i) ((1/2:ℝ)^n)
      (GaussianSites.imageSize C) := by
    refine GaussianSites.ImageBounds.of_variances (by positivity) hC rfl rfl rfl
      ?_ ?_ (h₂ i m) (h₂ i n) ?_
    · intro t
      have ht := (Q.grid_bound i t).1
      exact le_max_of_le_left (le_max_of_le_left
        ((abs_of_pos (Q.pos.trans_le ht.1)).le.trans ht.2))
    · intro t
      exact le_max_of_le_left (le_max_of_le_right ((Q.A i).quad (Q.grid_bound i) Q.pos t))
    · intro t
      rw [he,he]
      exact (M.image_sum_tail (g i) hp _ hn).trans
        (mul_le_mul_of_nonneg_right (h₁ _) (by positivity))
  exact ⟨hi,(Q.fixed hm hp m).conv.images (Q.fixed hm hp n).conv hi⟩

variable (ht : Row.Time ν G.time P)
    (hg : ∀ i n, 1 ≤ n → ∀ m, n ≤ m → (W.grid m i).IncrementIndependent (W.grid n i))
    (hc : ∀ n, 1 ≤ n → ∀ m, n ≤ m → (W.limit m).IncrementIndependent (W.limit n))
include ht hg hc

theorem rows :
    ∃ B H, (∀ i, GaussianSites.RowBounds ν (fun n => Q.grid n i) B H) ∧
      GaussianSites.RowBounds ν Q.limit B H := by
  obtain ⟨B,hb⟩ := Q.images hm hp
  obtain ⟨H,hh⟩ := Row.uniform_rows W hm ht
  refine ⟨B,H,fun i => ?_,?_⟩
  · exact ⟨fun n hn m hnm => (Q.grid m i).coupled_of_increment (Q.grid n i) (hg i n hn m hnm),
      fun n _ m hnm => (hb n m hnm).1 i,fun n hn m hnm =>
        let u := (hh n hn m hnm).1 i
        ⟨u.integrable,u.estimate⟩⟩
  · exact ⟨fun n hn m hnm => (Q.limit m).coupled_of_increment (Q.limit n) (hc n hn m hnm),
      fun n _ m hnm => (hb n m hnm).2,fun n hn m hnm =>
        let u := (hh n hn m hnm).2
        ⟨u.integrable,u.estimate⟩⟩

end Ordered.Longitude.Rings.Realizes.Change
end
