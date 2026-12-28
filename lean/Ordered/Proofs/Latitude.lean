-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTimes
public import Ordered.Proofs.SlabReadings
public import Ordered.Proofs.Motion

/-! Physical observations on the rising arc. The meridian and the
latitude weights may depend on the placement and on the number of rings.
The physical test is pulled back with the factor p^(5/2). -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Set Filter
open scoped Real Topology
namespace Ordered.Latitude
open Pressure SlabTimes WeakSlabs

variable {v c : E} {R : ℝ} {n k : ℕ} {a : Motion.Axes v}

structure Cells (k : ℕ) where
  meridian : ℝ → E
  unit : ∀ s, ‖meridian s‖ = 1
  cell : Fin k → Measure ℝ

namespace Cells
variable (D : Cells k)

def point (a : Motion.Axes v) (c : E) (R t θ s : ℝ) : Space :=
  coord (c + (R * rise R t) • a.rotation θ (D.meridian s))

theorem radius (hR : 0 < R) (a : Motion.Axes v) (t θ s : ℝ) :
    dist (coord.symm (D.point a c R t θ s)) c = R * rise R t := by
  rw [point,coord.symm_apply_apply,dist_eq_norm,add_sub_cancel_left,norm_smul,
    LinearIsometryEquiv.norm_map,D.unit,mul_one,rise,Real.norm_of_nonneg
      (mul_nonneg hR.le (Real.exp_pos _).le)]

theorem shifted (a : Motion.Axes v) (c : E) (R t θ s α : ℝ) :
    move (a.rotation α) (c - a.rotation α c) (D.point a c R t θ s) =
      D.point a c R t (θ + α) s := by
  rw [point,point,Transport.move_apply,coord.symm_apply_apply,map_add (a.rotation α),map_smul,
    add_comm θ α,a.rotation_add]
  congr 1
  abel

theorem periodic (a : Motion.Axes v) (c : E) (R t θ s : ℝ) :
    D.point a c R t (θ + 2*π) s = D.point a c R t θ s := by
  simp only [point,Motion.Axes.rotation_apply,Motion.Axes.matrix_apply,
    Real.cos_add_two_pi,Real.sin_add_two_pi]

def ringTest (a : Motion.Axes v) (c : E) (R : ℝ) (f : Test)
    (i : Fin k) (t θ : ℝ) : ℝ :=
  (rise R t) ^ ((5:ℝ)/2) * ∫ s, f (D.point a c R t θ s) ∂D.cell i

theorem ring_rotate (a : Motion.Axes v) (c : E) (R : ℝ) (f : Test)
    (i : Fin k) (t θ α : ℝ) :
    D.ringTest a c R (pull (a.rotation α) (c-a.rotation α c) f) i t θ =
      D.ringTest a c R f i t (θ + α) := by
  simp only [ringTest,pull]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s => congrArg f (D.shifted a c R t θ s α)

theorem ring_period (a : Motion.Axes v) (c : E) (R : ℝ) (f : Test)
    (i : Fin k) (t θ : ℝ) :
    D.ringTest a c R f i t (θ + 2*π) = D.ringTest a c R f i t θ := by
  simp only [ringTest,D.periodic]

theorem time_mem (hR : 0 < R) (a : Motion.Axes v) {t θ s : ℝ} (i : Fin (n+1))
    (h : D.point a c R t θ s ∈ slab c R n i.val) :
    t ∈ Ioo (start R i) (stop R i) := by
  have he : cylinderTime R (dist (coord.symm (D.point a c R t θ s)) c) = t := by
    rw [D.radius hR, cylinderTime, mul_div_cancel_left₀ _ hR.ne', rise, Real.log_exp]
    field_simp
  rw [← he]
  have hp : 0 < dist (coord.symm (D.point a c R t θ s)) c := by
    rw [D.radius hR]; exact mul_pos hR (Real.exp_pos _)
  exact ⟨mul_lt_mul_of_pos_left (Real.log_lt_log (by unfold sphereRadius; positivity)
    (div_lt_div_of_pos_right h.1 hR)) hR,
    mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hp hR)
    (div_lt_div_of_pos_right h.2 hR)) hR⟩

theorem support (hR : 0 < R) (a : Motion.Axes v) {t : ℝ} (i : Fin (n+1))
    (f : ↥(regionTests (slab c R n i.val))) (ht : t ∉ Ioo (start R i) (stop R i))
    (l : Fin k) (θ : ℝ) : D.ringTest a c R f.val l t θ = 0 := by
  have hzero (s : ℝ) : f.val (D.point a c R t θ s) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := (f.val : Space → ℝ))
      (fun h => ht (D.time_mem hR a i (f.property h)))
  simp only [ringTest,hzero,integral_zero,mul_zero]

abbrev Values (k : ℕ) := Fin k → ℝ → ℝ → ℝ

def level (a : Motion.Axes v) (c : E) (R : ℝ) (f : Test)
    (Z : Values k) : ℝ :=
  ∫ t in Ioo 0 (halfTime R), ∑ i : Fin k, ∫ θ in (0:ℝ)..2*π,
    D.ringTest a c R f i t θ * Z i t θ

theorem level_restrict (hR : 0 < R) (a : Motion.Axes v) (j : Fin (n+1))
    (f : ↥(regionTests (slab c R n j.val))) {Z W : Values k}
    (h : ∀ i t θ, t ∈ Ioo (start R j) (stop R j) → Z i t θ = W i t θ) :
    D.level a c R f.val Z = D.level a c R f.val W := by
  unfold level
  apply integral_congr_ae
  refine ae_of_all _ fun t => Finset.sum_congr rfl fun i _ => ?_
  by_cases ht : t ∈ Ioo (start R j) (stop R j)
  · simp only [h i t _ ht]
  · simp only [D.support hR a j f ht,zero_mul]

theorem level_rotate (a : Motion.Axes v) (c : E) (R α : ℝ) (f : Test) {Z W : Values k}
    (hp : ∀ i t, Function.Periodic (Z i t) (2*π)) (he : ∀ i t θ, W i t θ = Z i t (θ-α)) :
    D.level a c R f W = D.level a c R (pull (a.rotation α) (c-a.rotation α c) f) Z := by
  unfold level
  apply integral_congr_ae
  refine ae_of_all _ fun t => Finset.sum_congr rfl fun i _ => ?_
  let g := fun θ => D.ringTest a c R f i t (θ+α) * Z i t θ
  have hg : Function.Periodic g (2*π) := by
    intro θ
    dsimp only [g]
    rw [add_right_comm,D.ring_period,hp i t θ]
  have hs := intervalIntegral.integral_comp_sub_right (a := 0) (b := 2*π) g α
  rw [show 2*π-α = 0-α+2*π by ring,hg.intervalIntegral_add_eq _ 0,zero_add] at hs
  simp only [g,sub_add_cancel] at hs
  simpa only [he,D.ring_rotate] using hs

end Cells

end Ordered.Latitude
end
