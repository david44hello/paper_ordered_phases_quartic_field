-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinMaximum
public import Ordered.Proofs.PhysicalSpinMonotone
public import Ordered.Proofs.TruePairMotion
public import Ordered.Proofs.TruePairTilt

/-! Mass derivatives and finite-dimensional integration by parts.
For an insertion P the vector ⟨XᵢP⟩ satisfies a first-order equation
with source hᵢ⟨P⟩ + ⟨∂ᵢP⟩. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic
open scoped Classical ENNReal Topology
open Ordered.TruePair
namespace Mass

variable {I : Type} [Fintype I]
open Ordered.TruePair.Field Bulk.Pair

namespace System
variable (g : System I)

def law (h q : I → ℝ) := gibbsMeasure g.J h q g.l
def avg (h q : I → ℝ) (P : (I → ℝ) → ℝ) := ∫ x, P x ∂g.law h q
def diag (h q : I → ℝ) (i : I) := e g.J q g.l h i i
def mean (h q : I → ℝ) (i : I) := m g.J q g.l h i
def green (y : I) (q : I → ℝ) (i : I) := e g.J q g.l 0 i y
def pair (h : I → ℝ) (y : I) (q : I → ℝ) (i : I) := e g.J q g.l h i y
def mix (h : I → ℝ) (y : I) (q : I → ℝ) (i : I) :=
  g.avg h q (fun x => x i * (x y * x y))

instance prob (h q : I → ℝ) : IsProbabilityMeasure (g.law h q) :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ g.pos

theorem int (h q : I → ℝ) {f : (I → ℝ) → ℝ} (hf : TruePair.Tilt.Poly f) :
    Integrable f (g.law h q) :=
  integrable_gibbsMeasure g.J h q g.l g.pos (hf.integrable _ _ _ _ g.pos)

def along (h q : I → ℝ) (i : I) : Tilt.Family I where
  J := g.J
  h _ := h
  r := g.step q i
  l := g.l
  pos := g.pos
  L x := -4 * g.l i * (x i * x i)
  poly := (TruePair.Tilt.Poly.const _).mul ((TruePair.Tilt.Poly.x i).mul (TruePair.Tilt.Poly.x i))
  affine t x := by
    rw [step_zero]
    simp only [logWeight,← add_assoc]
    rw [add_left_inj]
    have he : t * (-4*g.l i*(x i*x i)) =
        ∑ j, delta i j * (t * (-4*g.l j*(x j*x j))) := by simp [delta,ite_mul]
    rw [he,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold step; ring

theorem differential (h q : I → ℝ) (i : I) {P : (I → ℝ) → ℝ} (hp : TruePair.Tilt.Poly P) :
    HasDerivAt (fun t => g.avg h (g.step q i t) P)
      (-4*g.l i*(g.avg h q (fun x => x i*x i*P x) - g.diag h q i * g.avg h q P)) (0:ℝ) := by
  let a := g.along h q i
  have hd := a.deriv hp 0
  have ha : a.law 0 = g.law h q := by
    change gibbsMeasure g.J h (g.step q i 0) g.l = _
    rw [step_zero]
    rfl
  convert! hd using 1
  unfold Tilt.Family.mean
  rw [ha]
  change -4*g.l i*((∫ x, x i*x i*P x ∂g.law h q) -
    (∫ x, x i*x i ∂g.law h q)*(∫ x, P x ∂g.law h q)) =
    (∫ x, -4*g.l i*(x i*x i)*P x ∂g.law h q) -
      (∫ x, -4*g.l i*(x i*x i) ∂g.law h q) * (∫ x, P x ∂g.law h q)
  simp_rw [mul_assoc (-4*g.l i),integral_const_mul]
  ring

theorem times_density (h q : I → ℝ) {P : (I → ℝ) → ℝ} (hi : Integrable P (g.law h q)) :
    Integrable (fun x => density g.J h q g.l x * P x) := by
  rw [law,gibbsMeasure,integrable_withDensity_iff_integrable_smul'
    (measurable_density _ _ _ _) (by simp)] at hi
  simp only [toReal_density g.J h q g.l g.pos,smul_eq_mul] at hi
  exact hi

theorem density_avg (h q : I → ℝ) (P : (I → ℝ) → ℝ) :
    (∫ x, density g.J h q g.l x * P x) = g.avg h q P := by
  rw [avg,law,gibbsMeasure,integral_withDensity_eq_integral_toReal_smul
    (measurable_density _ _ _ _) (by simp)]
  simp only [toReal_density g.J h q g.l g.pos,smul_eq_mul]
  rfl

theorem ibp (h q : I → ℝ) (i : I) {P D : (I → ℝ) → ℝ} (hp : TruePair.Tilt.Poly P) (hd : TruePair.Tilt.Poly D)
    (hder : ∀ x, HasLineDerivAt ℝ P (D x) x (delta i)) :
    q i * g.avg h q (fun x => x i * P x) +
    4*g.l i * g.avg h q (fun x => x i * x i * (x i * P x)) -
    (∑ j, g.J i j * g.avg h q (fun x => x j * P x)) =
      h i * g.avg h q P + g.avg h q D := by
  let A := fun x => (h i - force g.J q g.l i x) * P x
  have hA (x) : A x =
      h i * P x - (q i * (x i * P x) + 4*g.l i * (x i*x i*(x i*P x)) -
        ∑ j, g.J i j * (x j * P x)) := by
    unfold A force
    simp only [Finset.sum_mul,sub_mul]
    simp_rw [mul_assoc (g.J _ _)]
    ring
  have h₁ (j : I) := g.int h q ((TruePair.Tilt.Poly.x j).mul hp)
  have h₂ := g.int h q (((TruePair.Tilt.Poly.x i).mul (TruePair.Tilt.Poly.x i)).mul ((TruePair.Tilt.Poly.x i).mul hp))
  have hs : Integrable (fun x => ∑ j, g.J i j * (x j * P x)) (g.law h q) :=
    integrable_finsetSum _ fun j _ => (h₁ j).const_mul _
  have hi : Integrable A (g.law h q) := by
    rw [funext hA]
    exact ((g.int h q hp).const_mul _).sub
      ((((h₁ i).const_mul _).add (h₂.const_mul _)).sub hs)
  have hz : g.avg h q D = -g.avg h q A := by
    have he : Integrable (fun x => density g.J h q g.l x * (h i - force g.J q g.l i x) * P x) := by
      simp_rw [mul_assoc (density _ _ _ _ _)]
      exact g.times_density h q hi
    have hu := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := density g.J h q g.l)
      (f' := fun x => density g.J h q g.l x * (h i - force g.J q g.l i x))
      (g := P) (g' := D) (v := delta i)
      he (g.times_density h q (g.int h q hd)) (g.times_density h q (g.int h q hp))
      (fun x _ => TruePair.Motion.density_line g.J q g.l h g.sym x i) (fun x _ => hder x)
    rw [← density_avg,← density_avg]
    simp_rw [show ∀ x, density g.J h q g.l x * A x =
      density g.J h q g.l x * (h i - force g.J q g.l i x) * P x from fun _ => (mul_assoc ..).symm]
    exact hu
  have hsum : (∫ x, ∑ j, g.J i j * (x j * P x) ∂g.law h q) =
      ∑ j, g.J i j * g.avg h q (fun x => x j * P x) := by
    rw [integral_finsetSum _ (fun j _ => (h₁ j).const_mul _)]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have hadd : Integrable (fun x => q i * (x i * P x) + 4*g.l i * (x i*x i*(x i*P x)))
      (g.law h q) := ((h₁ i).const_mul _).add (h₂.const_mul _)
  have hsub : Integrable (fun x => (q i * (x i * P x) + 4*g.l i * (x i*x i*(x i*P x))) - ∑ j, g.J i j * (x j * P x)) (g.law h q) := hadd.sub hs
  unfold avg at hz
  rw [funext hA, integral_sub ((g.int h q hp).const_mul _) hsub,integral_sub hadd hs,
    integral_add ((h₁ i).const_mul _) (h₂.const_mul _),hsum,
    integral_const_mul,integral_const_mul,integral_const_mul] at hz
  unfold avg at *
  linarith only [hz]

end System
end Mass
end Ordered.PhysicalSpin
end
