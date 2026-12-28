-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Latitude
public import Ordered.Proofs.SlabRectangles

/-! Reading each retained interval using the same physical observation
as on the full outward arc. The rotation is applied only to the first
member of each pair. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Real Topology
namespace Ordered.Latitude
open Pressure SlabTimes WeakSlabs Cells

variable {v c : E} {R : ℝ} {n k : ℕ} {a : Motion.Axes v} {D : Cells k}
  {L : RingLaw} {S : Type} [MeasurableSpace S] {σ : Measure S}
  {j : Fin (n+1)} {x : L.Ω → S} {T : S → S}

/-- The cutoffs are on the longitude variable only. The field on
a restriction agrees with the full field on the retained time interval.
The cutoff may equally be a subsequence with pointwise convergence. -/
structure Coordinates (D : Cells k) (a : Motion.Axes v) (c : E) (R : ℝ)
    (L : RingLaw) (j : Fin (n+1)) (σ : Measure S) (x : L.Ω → S) (T : S → S) where
  full : L.Ω → ℕ → Values k
  piece : S → ℕ → Values k
  measurable : ∀ (f : Test) (m : ℕ),
    Measurable (fun y => D.level a c R f (piece y m))
  periodic : ∀ᵐ y ∂σ, ∀ m i t, Function.Periodic (piece y m i t) (2*π)
  rotate : ∀ᵐ y ∂σ, ∀ m, ∀ᵐ t : ℝ, ∀ i θ,
    piece (T y) m i t θ = piece y m i t (θ - angle n)
  agree : ∀ᵐ ω ∂L.law.toMeasure, ∀ m, ∀ᵐ t : ℝ, ∀ i θ, t ∈ Ioo (start R j) (stop R j) →
    piece (x ω) m i t θ = full ω m i t θ
  limit : ∀ f : Test, f ∈ regionTests (annulus c R) → ∀ᵐ ω ∂L.law.toMeasure,
    Tendsto (fun m => D.level a c R f (full ω m)) atTop (𝓝 (L.lift ω f))

/-- A reading is an integral over time, so almost every time suffices. -/
theorem level_restrict_ae (hR : 0 < R) (f : ↥(regionTests (slab c R n j))) {Z W : Values k}
    (h : ∀ᵐ t : ℝ, ∀ i θ, t ∈ Ioo (start R j) (stop R j) → Z i t θ = W i t θ) :
    D.level a c R f.val Z = D.level a c R f.val W := by
  unfold level
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with t h
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ht : t ∈ Ioo (start R j) (stop R j)
  · simp only [h i _ ht]
  · simp only [D.support hR a j f ht,zero_mul]

theorem level_rotate_ae (α : ℝ) (f : Test) {Z W : Values k}
    (hp : ∀ i t, Function.Periodic (Z i t) (2*π))
    (h : ∀ᵐ t : ℝ, ∀ i θ, W i t θ = Z i t (θ-α)) :
    D.level a c R f W = D.level a c R (pull (a.rotation α) (c-a.rotation α c) f) Z := by
  refine Eq.trans ?_ (D.level_rotate a c R α f hp (W := fun i t θ => Z i t (θ-α))
    fun _ _ _ => rfl)
  unfold level
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with t h
  simp only [h]

namespace Coordinates
variable (p : Coordinates D a c R L j σ x T)

def read (y : S) (f : Test) := limUnder atTop (fun m => D.level a c R f (p.piece y m))

theorem read_measurable (f : Test) : Measurable (fun y => p.read y f) :=
  (StronglyMeasurable.limUnder (l := atTop)
    (fun m => (p.measurable f m).stronglyMeasurable)).measurable

theorem read_full (hR : 0 < R) (hn : 0 < n) (f : ↥(regionTests (slab c R n j))) :
    ∀ᵐ ω ∂L.law.toMeasure, p.read (x ω) f.val = L.lift ω f.val := by
  have h := p.limit f.val (f.property.trans (slab_subset hR hn (Nat.le_of_lt_succ j.isLt)))
  filter_upwards [p.agree,h] with ω he hl
  refine Tendsto.limUnder_eq (hl.congr' (Eventually.of_forall fun m => ?_))
  exact (level_restrict_ae hR f (he m)).symm

theorem read_rotate (f : Test) :
    ∀ᵐ y ∂σ, p.read (T y) f =
      p.read y (pull (a.rotation (angle n)) (c-a.rotation (angle n) c) f) := by
  filter_upwards [p.periodic,p.rotate] with y hp hr
  exact congrArg (limUnder atTop) (funext fun m =>
    level_rotate_ae (angle n) f (hp m) (hr m))

def localRead (hR : 0 < R) (hn : 0 < n) :
    SlabReadings.Local L c (a.rotation (angle n)) R n j.val σ x T where
  Y y f := p.read y f.val
  measurable := Measurable.of_eval fun f => p.read_measurable f.val
  restriction := p.read_full hR hn
  transport f := p.read_rotate f.val

end Coordinates

end Ordered.Latitude
end
