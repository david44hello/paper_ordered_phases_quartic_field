-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinPosterior

/-! Exact Gaussian disintegration by completing the square. The
joint law of (observation, uncentered sample) is a composition product
of the observation marginal and the restored-mass Gibbs kernel. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open ProbabilityTheory

namespace Channel
variable {I : Type} [Fintype I] (d : Channel I)

theorem shear : MeasurePreserving d.relabel volume volume := by
  let m := (volume : Measure (I → ℝ))
  have hs : MeasurePreserving (fun z : Space I => (z.1,d.offset z.1 + z.2))
      (m.prod m) (m.prod m) :=
    (MeasurePreserving.id m).skew_product (g := fun x y => d.offset x + y)
      d.Y_meas (ae_of_all _ fun x => map_add_left_eq_self m (d.offset x))
  exact Measure.measurePreserving_swap.comp hs

theorem complete (x z : I → ℝ) :
    logWeight d.J d.h d.low d.l x - Noise.energy d.w z =
      logWeight d.J (d.source (d.Y (x,z))) d.r d.l x -
        Noise.energy d.w (d.base (d.Y (x,z))) := by
  simp only [logWeight,Noise.energy,add_sub_right_comm (∑ _ : I, _) (_ * _) (∑ _ : I, _)]
  rw [add_left_inj,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [source,base,Y,offset,low,TruePair.Interpolate.coeff,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -(d.w i * (x i)^2 / 2) * Real.sq_sqrt d.amount

def prefactor (y : I → ℝ) :=
  (partitionFn d.J d.h d.low d.l)⁻¹ * Noise.pdf d.w (d.base y) *
    partitionFn d.J (d.source y) d.r d.l

theorem prefactor_meas : Measurable d.prefactor := by
  have hw : Continuous (fun z : Space I => weight d.J (d.source z.1) d.r d.l z.2) := by
    unfold source base weight logWeight
    fun_prop
  have hp : Measurable (fun y => partitionFn d.J (d.source y) d.r d.l) :=
    hw.stronglyMeasurable.integral_prod_right'.measurable
  exact (measurable_const.mul ((Noise.pdf_cont _).measurable.comp
    (show Measurable d.base by unfold base; fun_prop))).mul hp

theorem prefactor_pos (y : I → ℝ) : 0 < d.prefactor y :=
  mul_pos (mul_pos (inv_pos.mpr (partitionFn_pos _ _ _ _ d.quartic))
    (Noise.pdf_pos d.volume_pos _)) (partitionFn_pos _ _ _ _ d.quartic)

theorem factor (x z : I → ℝ) :
    density d.J d.h d.low d.l x * Noise.pdf d.w z =
      d.prefactor (d.Y (x,z)) * d.den (d.Y (x,z)) x := by
  have hc : weight d.J d.h d.low d.l x * Noise.raw d.w z =
      weight d.J (d.source (d.Y (x,z))) d.r d.l x * Noise.raw d.w (d.base (d.Y (x,z))) := by
    rw [weight,weight,Noise.raw,Noise.raw,← Real.exp_add,← Real.exp_add,
      ← sub_eq_add_neg,← sub_eq_add_neg,d.complete]
  unfold prefactor den density Noise.pdf
  rw [mul_assoc _ (partitionFn d.J (d.source _) d.r d.l),← mul_assoc (partitionFn d.J (d.source _) d.r d.l),
    mul_inv_cancel₀ (partitionFn_pos _ _ _ _ d.quartic).ne',one_mul]
  linear_combination (partitionFn d.J d.h d.low d.l)⁻¹ * (Noise.norm d.w)⁻¹ * hc

def priorPDF (x : I → ℝ) := ENNReal.ofReal (density d.J d.h d.low d.l x)
def noisePDF (x : I → ℝ) := ENNReal.ofReal (Noise.pdf d.w x)
def jointPDF (z : Space I) := d.priorPDF z.1 * d.noisePDF z.2
def marginalPDF (y : I → ℝ) := ENNReal.ofReal (d.prefactor y)
def newPDF (z : Space I) := d.marginalPDF z.1 * ENNReal.ofReal (d.den z.1 z.2)

theorem new_meas : Measurable d.newPDF :=
  (d.prefactor_meas.ennreal_ofReal.comp measurable_fst).mul d.den_meas.ennreal_ofReal

theorem joint_eq : d.joint = volume.withDensity d.jointPDF := by
  rw [joint,prior,gibbsMeasure,Noise.law,prod_withDensity (measurable_density _ _ _ _)
    (Noise.pdf_cont d.w).measurable.ennreal_ofReal,Measure.volume_eq_prod]
  rfl

theorem new_eq (z : Space I) : d.jointPDF z = d.newPDF (d.relabel z) := by
  obtain ⟨x,z⟩ := z
  change ENNReal.ofReal _ * ENNReal.ofReal _ =
    ENNReal.ofReal (d.prefactor (d.Y (x,z))) * ENNReal.ofReal (d.den (d.Y (x,z)) x)
  rw [← ENNReal.ofReal_mul (density_pos d.J d.h d.low d.l d.quartic x).le,
    ← ENNReal.ofReal_mul (d.prefactor_pos _).le,d.factor]

theorem relabel_law : d.joint.map d.relabel = volume.withDensity d.newPDF := by
  ext S hS
  rw [Measure.map_apply d.relabel_meas hS,joint_eq,withDensity_apply _ (d.relabel_meas hS),
    withDensity_apply _ hS]
  have he := setLIntegral_map (μ := volume) hS d.new_meas d.relabel_meas
  rw [d.shear.map_eq] at he
  simp_rw [d.new_eq]
  exact he.symm

theorem posterior_eq (y : I → ℝ) : d.posterior y =
    volume.withDensity (fun x => ENNReal.ofReal (d.den y x)) := rfl

private theorem split_integral {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) (n : Measure β) [SFinite n] (q : α → ℝ≥0∞)
    (k : α → β → ℝ≥0∞) {f : α × β → ℝ≥0∞} (hf : Measurable f)
    (hk : ∀ y, Measurable (k y))
    (hm : Measurable (fun z : α × β => q z.1 * k z.1 z.2)) :
    (∫⁻ z, f z ∂(m.prod n).withDensity (fun z => q z.1 * k z.1 z.2)) =
      ∫⁻ y, q y * (∫⁻ x, f (y,x) ∂n.withDensity (k y)) ∂m := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf,lintegral_prod _ (hm.mul hf).aemeasurable]
  refine lintegral_congr fun y => ?_
  have hy : Measurable (fun x => f (y,x)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ (hk y) hy,← lintegral_const_mul _ ((hk y).mul hy)]
  simp only [Pi.mul_apply,mul_assoc]

theorem product_lintegral {F : Space I → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ u, F u ∂d.joint.map d.relabel) =
      ∫⁻ y, d.marginalPDF y * (∫⁻ x, F (y,x) ∂d.posterior y) := by
  rw [d.relabel_law]
  exact split_integral volume volume d.marginalPDF (fun y x => ENNReal.ofReal (d.den y x))
    hf (fun y => measurable_density _ _ _ _) d.new_meas

def observed := d.joint.map d.Y
instance observed_prob : IsProbabilityMeasure d.observed := by
  constructor
  rw [observed,Measure.map_apply d.Y_meas MeasurableSet.univ,preimage_univ,measure_univ]

theorem observation_lintegral {f : (I → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂d.observed) = ∫⁻ y, d.marginalPDF y * f y := by
  have he := d.product_lintegral (hf.comp measurable_fst)
  rw [lintegral_map (hf.comp measurable_fst) d.relabel_meas] at he
  simp only [Function.comp_apply,lintegral_const,measure_univ,mul_one] at he
  rw [observed,lintegral_map hf d.Y_meas]
  exact he

theorem disintegrate : d.joint.map d.relabel = d.observed ⊗ₘ d.posterior := by
  ext S hS
  have hs : Measurable (S.indicator (1 : Space I → ℝ≥0∞)) := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS,d.product_lintegral hs,
    Measure.compProd_apply hS]
  have hm := Kernel.measurable_kernel_prodMk_left (κ := d.posterior) hS
  rw [d.observation_lintegral hm]
  refine lintegral_congr fun y => ?_
  congr 1
  have hu : MeasurableSet (Prod.mk y ⁻¹' S) := (measurable_const.prodMk measurable_id) hS
  rw [← lintegral_indicator_one hu]
  refine lintegral_congr fun x => ?_
  simp only [Set.indicator,mem_preimage,Pi.one_apply]

end Channel
end Ordered.PhysicalSpin
end
