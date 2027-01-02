-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlow
public import Ordered.Proofs.ProfileBuiltRoughMoment

/-! The interacting law of a finite graph as a ferromagnetic quartic law. The
Wick constants and the mass terms go into the quadratic coefficients. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory LatticeGibbs.Quartic
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.RoughPath
open Collars Thermal

variable {k : ℕ} (G : Collars.Grid (Fin k)) (J : Fin k → Fin k → ℝ) (κ β : Fin k → ℝ)

def linearCoef (i : Fin k) := β i + 48*κ i*G.cube κ i
def quarticCoef (i : Fin k) := G.w i * κ i
def quadraticCoef (i : Fin k) :=
  G.w i + (∑ j, J i j) + 2*G.w i*(linearCoef G κ β i - 6*κ i*G.C i i)
def constantCoef := -∑ i, G.w i * (3*κ i*G.C i i^2 - linearCoef G κ β i*G.C i i)

theorem exponent (hs : ∀ i j, J j i = J i j) (x : Fin k → ℝ) :
    -quadratic G.w J x - G.action κ β x =
      constantCoef G κ β + logWeight J 0 (quadraticCoef G J κ β) (quarticCoef G κ) x := by
  have h₁ : (∑ i, ∑ j, J i j * (x i-x j)^2) =
      2*(∑ i, (∑ j, J i j) * x i^2) - 2*∑ i, ∑ j, J i j * x i * x j := by
    have e₁ : (∑ i, ∑ j, J i j * x j^2) = ∑ i, (∑ j, J i j) * x i^2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs i j]
    have e₂ : (∑ i, ∑ j, J i j * x i^2) = ∑ i, (∑ j, J i j) * x i^2 :=
      Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    have e₃ : (∑ i, ∑ j, J i j * (x i-x j)^2) =
        (∑ i, ∑ j, J i j * x i^2) + (∑ i, ∑ j, J i j * x j^2) - 2*∑ i, ∑ j, J i j * x i * x j := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e₃,e₁,e₂]
    ring
  have h₂ : (∑ i, G.w i * x i^2)/2 + (∑ i, (∑ j, J i j) * x i^2)/2 + G.action κ β x =
      (∑ i, G.w i * (3*κ i*G.C i i^2 - linearCoef G κ β i*G.C i i)) -
        ∑ i, ((0 : Fin k → ℝ) i * x i - (quadraticCoef G J κ β i / 2) * x i ^ 2 -
          quarticCoef G κ i * x i ^ 4) := by
    unfold Grid.action Scale.single
    simp only [Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Scale.wick,ite_true,Bool.false_eq_true,ite_false,quadraticCoef,quarticCoef,linearCoef,
      Pi.zero_apply]
    ring
  unfold quadratic logWeight constantCoef
  rw [h₁]
  linarith

variable {G J κ β}

theorem quartic_pos (hJ : Free G J) (hk : ∀ i, 0 < κ i) (i : Fin k) : 0 < quarticCoef G κ i :=
  mul_pos (hJ.positive i) (hk i)

theorem gibbs_integral (hJ : Free G J) (hk : ∀ i, 0 < κ i) (f : (Fin k → ℝ) → ℝ) :
    (∫ x, G.weightFn κ β x * f x ∂G.μ) / G.Z κ β =
      ∫ x, f x ∂gibbsMeasure J 0 (quadraticCoef G J κ β) (quarticCoef G κ) := by
  have := hJ.prob
  obtain ⟨z,hz⟩ := hJ.density
  let e := z.toReal * Real.exp (constantCoef G κ β)
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-quadratic G.w J x))) := by
    unfold quadratic
    fun_prop
  have hi (u : (Fin k → ℝ) → ℝ) : (∫ x, G.weightFn κ β x * u x ∂G.μ) =
      e * ∫ x, weight J 0 (quadraticCoef G J κ β) (quarticCoef G κ) x * u x := by
    rw [hz,integral_smul_measure,integral_withDensity_eq_integral_toReal_smul hm (by simp),
      smul_eq_mul]
    unfold e
    rw [mul_assoc]
    refine congrArg _ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,Grid.weightFn,weight,← mul_assoc,
      ← mul_assoc,← Real.exp_add,← Real.exp_add,← sub_eq_add_neg,exponent G J κ β hJ.symm]
  have hZ : G.Z κ β = e * partitionFn J 0 (quadraticCoef G J κ β) (quarticCoef G κ) := by
    have h := hi (fun _ => 1)
    simp only [mul_one] at h
    exact h
  have he : e ≠ 0 := fun he => by
    have h := G.partition_pos κ β hk
    rw [hZ,he,zero_mul] at h
    exact h.ne rfl
  rw [integral_gibbsMeasure _ _ _ _ (quartic_pos hJ hk),gibbsMean,hi,hZ,mul_div_mul_left _ _ he]

variable {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {A₀ : ℝ}
  {h : MarkovHeatSemigroup G.w L T A₀} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem field_law (hJ : Free G J) (hk : ∀ i, 0 < κ i) (F : Flow G h κ β Ω P) :
    P.map F.Φ = gibbsMeasure J 0 (quadraticCoef G J κ β) (quarticCoef G κ) := by
  have := F.prob
  have := isProbabilityMeasure_gibbsMeasure J 0 (quadraticCoef G J κ β) _ (quartic_pos hJ hk)
  refine Measure.ext fun S hS => ?_
  have hf : Measurable (S.indicator (1 : (Fin k → ℝ) → ℝ)) := measurable_one.indicator hS
  have hg := F.gibbs _ hf
  rw [gibbs_integral hJ hk,integral_indicator_one hS] at hg
  have he : (fun x => S.indicator (1 : (Fin k → ℝ) → ℝ) (F.Φ x)) = (F.Φ ⁻¹' S).indicator 1 := rfl
  rw [he,integral_indicator_one (F.measurable hS)] at hg
  rw [Measure.map_apply F.measurable hS]
  exact (measureReal_eq_measureReal_iff).mp hg

end Ordered.Profile.Built.RoughPath
end
