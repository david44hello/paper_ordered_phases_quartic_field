-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderParseval
public import Ordered.Proofs.CylinderModesSum
public import Ordered.Proofs.CylinderRowsPhysical
public import Ordered.Proofs.CylinderCapWeak
public import Ordered.Proofs.CylinderCharacterResolve

/-! Sections 10 and 19. Inversion on regular test functions and the
orthonormal spherical harmonics determine both the line resolvent in
each Fourier channel and the point-source coefficient. -/
@[expose] public section
noncomputable section
open Real Filter MeasureTheory Finset
open scoped Topology
namespace Ordered.FiniteParts.Flux

variable {R : ℝ}

structure Resolution (R : ℝ) where
  radius : 1 ≤ R
  C : Cyl R → Cyl R → ℝ
  joint : Measurable (Function.uncurry C)
  sym : ∀ p q, C p q = C q p
  rot : ∀ (L : E3 ≃ₗᵢ[ℝ] E3) (p q : Cyl R),
    C (p.1, linearIsometrySphereEquiv R L p.2)
      (q.1, linearIsometrySphereEquiv R L q.2) = C p q
  stationary : ∀ a b, C a b = C (0,a.2) (recenter a b)
  positive : ∀ a b, 0 ≤ C a b
  H : Harmonics R
  complete : H.Complete
  continuous : ∀ j i, Continuous (fun x => H.Y j x i)
  integrable : ∀ p, Integrable (C p) (cylMeasure R)
  separated : ∀ p, Spectrum.Separated H (C p) p
  away : ∀ p y, p ≠ y → ContinuousAt (C p) y
  inverse : ∀ p, Cap.Inverse p (C p)

namespace Resolution
variable (K : Resolution R)

theorem lp (j : ℕ) (i : Fin (2*j+1)) :
    MemLp (fun y => K.H.Y j y i) 2 (sphereMeasure R) :=
  Spectrum.harmonic_lp j i (K.continuous j i)

theorem modes (p : Cyl R) : ∀ᵐ t ∂volume,
    MemLp (fun y => K.C p (t,y)) 2 (sphereMeasure R) ∧
    ∀ j i, K.H.coord (fun y => K.C p (t,y)) j i = K.H.wave p j t i :=
  Spectrum.coefficients (K.away p) (K.integrable p) K.continuous (K.separated p)

theorem meas (p : Cyl R) : Measurable (K.C p) := by
  have h : Measurable (fun q : Cyl R => (p,q)) := measurable_const.prodMk measurable_id
  exact K.joint.comp h

theorem norm (p : Cyl R) :
    Integrable (fun q => (K.C p q)^2) (cylMeasure R) ∧
    (∫ q, (K.C p q)^2 ∂cylMeasure R) = (1/(16*π*R^2)) *
      ∑' j : ℕ, (2*(j:ℝ)+1)/(1+(j:ℝ)*(j+1)/R^2)^((3:ℝ)/2) := by
  have hs : Summable (fun j => ∫ t, ∑ i, K.H.wave p j t i ^ 2) := by
    simp_rw [(K.H.single p _).2]
    exact (summable_resolvent_row_spectral K.radius).mul_left _
  have h := integrate_modes (K.meas p)
    (fun j t => sum_nonneg fun i _ => sq_nonneg (K.H.wave p j t i)) (fun j => (K.H.single p j).1)
    hs
  have he : ∀ᵐ t ∂volume,
      Integrable (fun y => K.C p (t,y)^2) (sphereMeasure R) ∧
      HasSum (fun j => ∑ i, K.H.wave p j t i ^ 2) (∫ y, K.C p (t,y)^2 ∂sphereMeasure R) := by
    filter_upwards [K.modes p] with t ht
    have hh := K.complete _ ht.1
    simp_rw [ht.2] at hh
    exact ⟨ht.1.integrable_sq,hh⟩
  obtain ⟨hi,hv⟩ := h he
  refine ⟨hi,hv.trans ?_⟩
  rw [← tsum_mul_left]
  exact tsum_congr fun j => (K.H.single p j).2

theorem diff (x : Sphere3 R) (p : Cyl R) :
    Integrable (fun q => (K.C p q - K.C (0,x) q)^2) (cylMeasure R) ∧
    (∫ q, (K.C p q - K.C (0,x) q)^2 ∂cylMeasure R) ≤ rowConstant * distance x p := by
  obtain ⟨hs,hb⟩ := K.H.series K.radius x p
  have h := integrate_modes ((K.meas p).sub (K.meas (0,x)))
    (f := K.H.value p (0,x)) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (K.H.difference p (0,x)) hs
  refine (h ?_).imp id (fun e => e.trans_le hb)
  filter_upwards [K.modes p,K.modes (0,x)] with t hp hx
  have hm := hp.1.sub hx.1
  have hh (j) (i) : K.H.coord
      ((fun y => K.C p (t,y)) - (fun y => K.C (0,x) (t,y))) j i =
      K.H.wave p j t i - K.H.wave (0,x) j t i := by
    rw [← hp.2,← hx.2]
    simp only [Harmonics.coord,Pi.sub_apply,sub_mul]
    exact integral_sub (hp.1.integrable_mul (K.lp j i)) (hx.1.integrable_mul (K.lp j i))
  have hv := K.complete _ hm
  simp_rw [hh] at hv
  exact ⟨hm.integrable_sq,hv⟩

end Resolution
end Ordered.FiniteParts.Flux
end
