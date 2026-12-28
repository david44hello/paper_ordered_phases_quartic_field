-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderResolution

/-! Strong continuity and the Hölder remainder for the diagonal
subtraction in Section 19. -/
@[expose] public section
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace Ordered.FiniteParts.Flux.Resolution
open Ordered.Curvature

variable {R : ℝ} (K : Resolution R)

theorem shift (a b c : Cyl R) : K.C (recenter a b) (recenter a c) = K.C b c := by
  rw [K.stationary (recenter a b),K.stationary b]
  have he : recenter (recenter a b) (recenter a c) = recenter b c := by
    apply Prod.ext
    · change c.1 + -a.1 + -(b.1 + -a.1) = c.1 + -b.1
      ring
    rfl
  rw [he]
  rfl

theorem diff_bound (p q : Cyl R) :
    (∫ y, (K.C q y - K.C p y)^2 ∂cylMeasure R) ≤ rowConstant * chord p q := by
  let f := fun y => (K.C (recenter p q) y - K.C (0,p.2) y)^2
  have he : (∫ y, (K.C q y - K.C p y)^2 ∂cylMeasure R) = ∫ y, f y ∂cylMeasure R := by
    rw [← (preserves p).integral_comp' f]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [f,K.shift p q,K.stationary p y]
  rw [he,centered]
  exact (K.diff p.2 (recenter p q)).2

theorem strong (p : Cyl R) :
    Tendsto (fun q => ∫ y, (K.C q y - K.C p y)^2 ∂cylMeasure R) (𝓝 p) (𝓝 0) := by
  have he : Continuous (fun q => rowConstant * chord p q) := by
    unfold chord cylDist cylDistSq
    fun_prop
  have hh := he.tendsto p
  rw [chord_self,mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun q => integral_nonneg fun _ => sq_nonneg _) (K.diff_bound p)

def physical : Homogeneous R where
  C := K.C
  meas := K.meas
  sym := K.sym
  rot := K.rot
  sq p := (K.norm p).1
  harmonics p := (K.norm p).2.le
  strong := K.strong
  away := K.away
  source x p hp := Cap.identity (zero_lt_one.trans_le K.radius) hp (K.inverse p)
    (K.meas p) (K.norm p).1 (K.away p _ hp)
  radius := K.radius
  stationary := K.stationary
  positive := K.positive
  joint := K.joint

theorem near (x : Sphere3 R) (p : Cyl R) (hp : 0 < chord (0,x) p) :
    |yukawaG (chord (0,x) p) - K.C (0,x) p - K.physical.diagonal x| ≤
      √rowConstant * R⁻¹^2 * √(chord (0,x) p) := by
  have hr := zero_lt_one.trans_le K.radius
  have hn : p ≠ (0,x) := by intro h; rw [h,chord_self] at hp; exact lt_irrefl _ hp
  have he : chord (0,x) p = distance x p := by rw [chord,sub_zero]; rfl
  rw [he] at hp ⊢
  let W := K.physical.green
  let E := fun q : Cyl R => FError R q.1 (x:E3) (q.2:E3)
  have hg (y : Cyl R) : Integrable (fun q => K.C y q * E q) (cylMeasure R) :=
    ((memLp_two_iff_integrable_sq (K.meas y).aestronglyMeasurable).mpr
      (K.norm y).1).integrable_mul
      ((memLp_two_iff_integrable_sq (measurable_ferror_cyl x).aestronglyMeasurable).mpr
        (ferror_sq_integrable_and_le hr x).1)
  have h₀ : yukawaG (distance x p) - K.C (0,x) p =
      ∫ q, K.C p q * E q ∂cylMeasure R := W.ukernel_sub_eq_resolvent_ferror x p hn
  have h₁ : K.physical.diagonal x = ∫ q, K.C (0,x) q * E q ∂cylMeasure R := by
    rw [Homogeneous.diagonal,cylDiagFinitePart,sub_self,zero_div,add_zero]
    rfl
  rw [h₀,h₁,← integral_sub (hg p) (hg (0,x))]
  simp_rw [← sub_mul]
  have hrc : 0 < rowConstant := by unfold rowConstant; positivity
  have hA : 0 < √rowConstant * √(distance x p) := by positivity
  have hB : 0 < R⁻¹^2 := by positivity
  have hs : 1 / (π * R^4) ≤ (R⁻¹^2)^2 := by
    rw [show (R⁻¹^2)^2 = 1 / R^4 by ring]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity)
      (by linarith [pi_gt_three]))
  have ht := K.diff x p
  have hv := integrable_and_abs_integral_mul_le_of_sq_le hA hB
    ((K.meas p).sub (K.meas (0,x))).aestronglyMeasurable
    (measurable_ferror_cyl x).aestronglyMeasurable ht.1
    (ferror_sq_integrable_and_le hr x).1 (ht.2.trans_eq (by
      rw [mul_pow,sq_sqrt hrc.le,sq_sqrt hp.le]))
    ((ferror_sq_integrable_and_le hr x).2.trans hs)
  exact hv.2.trans_eq (mul_right_comm _ _ _)

end Ordered.FiniteParts.Flux.Resolution
end
