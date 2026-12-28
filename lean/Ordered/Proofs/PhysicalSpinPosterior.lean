-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinNoise
public import Ordered.Proofs.TruePairMean
public import Ordered.Proofs.ThermalObservation
public import Ordered.Proofs.TruePairMass
public import Ordered.Proofs.TruePairTilt

/-! Gaussian observations of the centered spin vector. Observing the
decremented model restores the original quadratic coefficient, while
the linear coefficient can have either sign. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.TruePair ProbabilityTheory

variable {I : Type} [Fintype I]

/-- All coefficients except w are in counting-measure convention.
The source and the quadratic coefficient describe the prior before
the mass decrement, with the given nonnegative external field. -/
structure Channel (I : Type) [Fintype I] where
  w : I → ℝ
  J : I → I → ℝ
  r : I → ℝ
  l : I → ℝ
  h : I → ℝ
  a : ℝ
  volume_pos : ∀ i, 0 < w i
  bond_pos : ∀ i j, 0 ≤ J i j
  quartic : ∀ i, 0 < l i
  amount : 0 ≤ a

namespace Channel
variable (d : Channel I)

def low := Interpolate.coeff d.r d.w d.a
def prior := gibbsMeasure d.J d.h d.low d.l
def mean := Field.m d.J d.low d.l d.h
def covariance := Field.c d.J d.low d.l d.h
def joint := d.prior.prod (Noise.law d.w)
instance prior_prob : IsProbabilityMeasure d.prior :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ d.quartic
instance joint_prob : IsProbabilityMeasure d.joint := by
  have := Noise.prob d.volume_pos
  unfold joint
  infer_instance

abbrev Space (I : Type) := (I → ℝ) × (I → ℝ)

def X (i : I) (z : Space I) := z.1 i - d.mean i
def Z (i : I) (z : Space I) := z.2 i

def offset (x : I → ℝ) : I → ℝ := fun i => Real.sqrt d.a * (x i - d.mean i)
def Y (z : Space I) := d.offset z.1 + z.2
def relabel (z : Space I) := (d.Y z,z.1)

def base (y : I → ℝ) := y + Real.sqrt d.a • d.mean
def source (y : I → ℝ) := fun i => d.h i + Real.sqrt d.a * d.w i * d.base y i
def regression (i : I) (y : I → ℝ) := Field.m d.J d.r d.l (d.source y) i - d.mean i
def K (y : I → ℝ) := Field.c d.J d.r d.l (d.source y)

theorem offset_meas : Measurable d.offset := by unfold offset; fun_prop
theorem Y_meas : Measurable d.Y := (d.offset_meas.comp measurable_fst).add measurable_snd
theorem relabel_meas : Measurable d.relabel := d.Y_meas.prodMk measurable_fst
theorem source_meas : Measurable d.source := by unfold source base; fun_prop

/-- Density as a function of the data and posterior spin. -/
def den (y x : I → ℝ) := density d.J (d.source y) d.r d.l x

theorem den_meas : Measurable (Function.uncurry d.den) := by
  have hw : Continuous (fun z : Space I => weight d.J (d.source z.1) d.r d.l z.2) := by
    unfold source base weight logWeight
    fun_prop
  have hp : Measurable (fun y => partitionFn d.J (d.source y) d.r d.l) :=
    hw.stronglyMeasurable.integral_prod_right'.measurable
  exact ((hp.comp measurable_fst).inv).mul hw.measurable

def posterior : Kernel (I → ℝ) (I → ℝ) where
  toFun y := gibbsMeasure d.J (d.source y) d.r d.l
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [gibbsMeasure,withDensity_apply _ hs]
    exact d.den_meas.ennreal_ofReal.lintegral_prod_right'

instance markov : IsMarkovKernel d.posterior := by
  constructor
  intro y
  exact isProbabilityMeasure_gibbsMeasure _ _ _ _ d.quartic

def linear (u v : I → ℝ) : Tilt.Family I where
  J := d.J
  h t := d.source (fun i => u i + t*v i)
  r _ := d.r
  l := d.l
  pos := d.quartic
  L x := ∑ i, (Real.sqrt d.a * d.w i * v i) * x i
  poly := Tilt.Poly.sum (f := fun i x => (Real.sqrt d.a * d.w i * v i) * x i)
    (fun i => (Tilt.Poly.const _).mul (Tilt.Poly.x _))
  affine t x := by
    simp only [logWeight,source,base,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_mul,add_zero,
      ← add_assoc]
    rw [add_left_inj,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem derivative (i : I) (u v : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s => d.regression i (fun j => u j + s*v j))
      (∑ j, Real.sqrt d.a * d.w j * d.K (fun k => u k + t*v k) i j * v j) t := by
  let a := d.linear u v
  let y := fun j => u j + t*v j
  let f := fun j => Real.sqrt d.a * d.w j * v j
  have hi (j) : Integrable (fun x => x j) (a.law t) := by
    simpa using! integrable_eval d.J (d.source y) d.r d.l d.quartic (MvPolynomial.X j)
  have hj (j) : Integrable (fun x => x i * x j) (a.law t) :=
    integrable_pair _ _ _ _ d.quartic _ _
  have hm : a.mean a.L t = ∑ j, f j * Field.m d.J d.r d.l (d.source y) j := by
    change (∫ x, ∑ j, f j * x j ∂a.law t) = _
    rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (f j))]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have he : a.mean (fun x => a.L x * x i) t =
      ∑ j, f j * Field.e d.J d.r d.l (d.source y) i j := by
    have hx (x) : a.L x * x i = ∑ j, f j * (x i * x j) := by
      change (∑ j, f j * x j) * x i = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    unfold Tilt.Family.mean
    simp_rw [hx]
    rw [integral_finsetSum _ (fun j _ => (hj j).const_mul (f j))]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have hd := (a.deriv (Tilt.Poly.x i) t).sub_const (d.mean i)
  rw [he,hm,Finset.sum_mul,← Finset.sum_sub_distrib] at hd
  convert! hd using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change Real.sqrt d.a * d.w j * d.K y i j * v j =
    f j * Field.e d.J d.r d.l (d.source y) i j -
      f j * Field.m d.J d.r d.l (d.source y) j * Field.m d.J d.r d.l (d.source y) i
  unfold K Field.c f
  ring

end Channel
end Ordered.PhysicalSpin
end
