-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinJoint
public import Ordered.Proofs.PhysicalSpinMoments
public import Ordered.Proofs.PhysicalSpinField
public import Ordered.Proofs.ThermalObservation

/-! Posterior expectation identities. Conditioning restores the original
mass exactly. The only covariance estimate used in constructing the
observation is the upper bound for the signed posterior source. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open ProbabilityTheory Ordered.TruePair

namespace Channel
variable {I : Type} [Fintype I] (d : Channel I)

theorem average {f : Space I → ℝ} (hf : Measurable f)
    (hi : Integrable (f ∘ d.relabel) d.joint) :
    let R := fun y => ∫ x, f (y,x) ∂d.posterior y
    Integrable (R ∘ d.Y) d.joint ∧
      (∫ z, f (d.relabel z) ∂d.joint) = ∫ z, R (d.Y z) ∂d.joint := by
  let R := fun y => ∫ x, f (y,x) ∂d.posterior y
  have hm : StronglyMeasurable R :=
    hf.stronglyMeasurable.integral_kernel_prod_right' (κ := d.posterior)
  have hl : Integrable f (d.observed ⊗ₘ d.posterior) := by
    rw [← d.disintegrate,integrable_map_measure hf.aestronglyMeasurable d.relabel_meas.aemeasurable]
    exact hi
  have hr : Integrable R d.observed := by
    have hu := (Measure.integrable_compProd_iff hl.aestronglyMeasurable).mp hl
    exact hu.2.mono' hm.aestronglyMeasurable (ae_of_all _ fun y => norm_integral_le_integral_norm _)
  refine ⟨hr.comp_measurable d.Y_meas,?_⟩
  rw [← integral_map d.relabel_meas.aemeasurable hf.aestronglyMeasurable,d.disintegrate,
    Measure.integral_compProd hl]
  exact integral_map d.Y_meas.aemeasurable hm.aestronglyMeasurable

lemma posterior_lp (y : I → ℝ) (i : I) :
    MemLp (fun x => x i) 2 (d.posterior y) := coordinate_lp d.quartic i

lemma posterior_mean (y : I → ℝ) (i : I) :
    (∫ x, d.center i x ∂d.posterior y) = d.regression i y := by
  unfold center
  rw [integral_sub ((d.posterior_lp y i).integrable (by norm_num)) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  rfl

lemma regression_meas (i : I) : Measurable (d.regression i) := by
  rw [show d.regression i = fun y => ∫ x, d.center i x ∂d.posterior y from
    funext fun y => (d.posterior_mean y i).symm]
  exact ((d.center_meas i).stronglyMeasurable.integral_kernel (κ := d.posterior)).measurable

lemma regression_lp (i : I) : MemLp (fun z => d.regression i (d.Y z)) 2 d.joint := by
  have hm : Measurable (fun z => d.regression i (d.Y z)) :=
    (d.regression_meas i).comp d.Y_meas
  let f : Space I → ℝ := fun u => d.center i u.2 ^ 2
  have hf : Measurable f := ((d.center_meas i).comp measurable_snd).pow_const _
  have hi : Integrable (f ∘ d.relabel) d.joint := (d.Xlp i).integrable_sq
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  refine (d.average hf hi).1.mono' (hm.pow_const _).aestronglyMeasurable ?_
  filter_upwards with z
  let y := d.Y z
  have hx : MemLp (d.center i) 2 (d.posterior y) :=
    (d.posterior_lp y i).sub (memLp_const _)
  have h := (show Even 2 by decide).convexOn_pow (𝕜 := ℝ)
  change ‖d.regression i y ^ 2‖ ≤ ∫ x, d.center i x ^ 2 ∂d.posterior y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← d.posterior_mean]
  exact h.map_integral_le (continuous_id.pow _).continuousOn isClosed_univ
    (ae_of_all _ fun x => mem_univ _) (hx.integrable (by norm_num)) hx.integrable_sq

theorem posterior_cov (y : I → ℝ) (i j : I) :
    (∫ x, (d.center i x - d.regression i y) * d.center j x ∂d.posterior y) = d.K y i j := by
  let m := fun k => Field.m d.J d.r d.l (d.source y) k
  let ν := d.posterior y
  have hp : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (d.posterior y))
  have hi (k) : Integrable (fun x => x k) ν := (d.posterior_lp y k).integrable (by norm_num)
  have hc : Integrable (fun x => x i - m i) ν := (hi i).sub (integrable_const _)
  have hz : (∫ x, x i - m i ∂ν) = 0 := by
    rw [integral_sub (hi i) (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have he (x : I → ℝ) :
      (d.center i x - d.regression i y) * d.center j x =
        (x i * x j - m i * x j) - (x i - m i) * d.mean j := by
    unfold center regression m; ring
  have hl : Integrable (fun x => x i * x j) ν := (d.posterior_lp y i).integrable_mul (d.posterior_lp y j)
  have ht : Integrable (fun x => x i * x j - m i * x j) ν := hl.sub ((hi j).const_mul _)
  simp_rw [he]
  rw [integral_sub ht (hc.mul_const _), integral_mul_const, hz,zero_mul,sub_zero,
    integral_sub hl ((hi j).const_mul _),integral_const_mul]
  rfl

theorem residual (i j : I) :
    Integrable (fun z => d.K (d.Y z) i j) d.joint ∧
    (∫ z, (d.X i z - d.regression i (d.Y z)) * d.X j z ∂d.joint) =
      ∫ z, d.K (d.Y z) i j ∂d.joint := by
  let f : Space I → ℝ := fun u => (d.center i u.2 - d.regression i u.1) * d.center j u.2
  have hf : Measurable f :=
    (((d.center_meas i).comp measurable_snd).sub ((d.regression_meas i).comp measurable_fst)).mul
      ((d.center_meas j).comp measurable_snd)
  have hi : Integrable (f ∘ d.relabel) d.joint :=
    ((d.Xlp i).sub (d.regression_lp i)).integrable_mul (d.Xlp j)
  have he : (fun y => ∫ x, f (y,x) ∂d.posterior y) = fun y => d.K y i j :=
    funext fun y => d.posterior_cov y i j
  obtain ⟨ha,hb⟩ := d.average hf hi
  change Integrable ((fun y => ∫ x, f (y,x) ∂d.posterior y) ∘ d.Y) d.joint at ha
  rw [he] at ha
  exact ⟨ha,hb.trans (integral_congr_ae (ae_of_all _ fun z => d.posterior_cov _ i j))⟩

/-- The signed-source domination of the posterior covariance by the
zero-field pair at the restored mass. -/
def DSS : Prop := ∀ h : I → ℝ, ∀ i j,
  Field.c d.J d.r d.l h i j ≤ Field.e d.J d.r d.l 0 i j

/-- The exact remaining condition on the kernel of this observation. -/
def Upper : Prop := ∀ y i j, d.K y i j ≤ Field.e d.J d.r d.l 0 i j

def ofUpper (h : d.Upper) : Observation d.w d.a (Field.e d.J d.r d.l 0) d.covariance where
  Ω := Space I
  μ := ⟨d.joint,d.joint_prob⟩
  X := d.X
  Z := Z
  field := d.Xlp
  noise := d.Zlp
  zero := d.noise_zero
  indep := d.independent
  cov := d.centered_cov
  assoc := d.association
  f := d.regression
  K := d.K
  upper := h
  deriv := d.derivative
  regress := d.regression_lp
  cond i j := (d.residual i j).1
  residual i j := (d.residual i j).2

def observation (h : d.DSS) : Observation d.w d.a (Field.e d.J d.r d.l 0) d.covariance :=
  d.ofUpper fun y => h (d.source y)

end Channel
end Ordered.PhysicalSpin
end
