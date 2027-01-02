-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinAssociation
public import Ordered.Proofs.PhysicalSpinPosterior

/-! Centered sample and independent noise. Association is applied
after fixing the noise variable, including for unbounded monotone tests. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open ProbabilityTheory Ordered.TruePair

namespace Channel
variable {I : Type} [Fintype I] (d : Channel I)

def center (i : I) (x : I → ℝ) := x i - d.mean i

lemma coordinate_lp {J : I → I → ℝ} {h r l : I → ℝ} (hl : ∀ i, 0 < l i) (i : I) :
    MemLp (fun x => x i) 2 (gibbsMeasure J h r l) := by
  refine (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr ?_
  simp only [sq]
  exact integrable_pair _ _ _ _ hl i i

lemma center_meas (i : I) : Measurable (d.center i) :=
  (measurable_pi_apply _).sub measurable_const

lemma prior_lp (i : I) : MemLp (fun x => x i) 2 d.prior :=
  coordinate_lp d.quartic i

lemma center_lp (i : I) : MemLp (d.center i) 2 d.prior :=
  (d.prior_lp i).sub (memLp_const _)

lemma center_zero (i : I) : (∫ x, d.center i x ∂d.prior) = 0 := by
  have hi : Integrable (fun x => x i) d.prior :=
    (d.prior_lp i).integrable (by norm_num)
  unfold center
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  exact sub_self _

lemma Xlp (i : I) : MemLp (d.X i) 2 d.joint := by
  have := Noise.prob d.volume_pos
  exact (d.center_lp i).comp_fst (Noise.law d.w)

lemma Zlp (i : I) : MemLp (Z i) 2 d.joint := by
  have := Noise.prob d.volume_pos
  exact (Noise.coord d.volume_pos i).comp_snd d.prior

lemma noise_zero (i : I) : (∫ z, Z i z ∂d.joint) = 0 := by
  have := Noise.prob d.volume_pos
  unfold joint Z
  rw [integral_fun_snd (fun x : I → ℝ => x i),Noise.zero,smul_zero]

lemma independent (i j : I) : IndepFun (Z i) (d.X j) d.joint := by
  have := Noise.prob d.volume_pos
  exact (indepFun_prod (d.center_meas j) (measurable_pi_apply i)).symm

lemma centered_cov (i j : I) :
    (∫ z, d.X i z * d.X j z ∂d.joint) = d.covariance i j := by
  have := Noise.prob d.volume_pos
  change (∫ z, d.center i z.1 * d.center j z.1 ∂d.prior.prod (Noise.law d.w)) = _
  rw [integral_fun_fst (fun x => d.center i x * d.center j x),probReal_univ,one_smul]
  have he (x : I → ℝ) : d.center i x * d.center j x =
      x i * x j - d.mean i * x j - d.center i x * d.mean j := by unfold center; ring
  have hi : Integrable (fun x => x i * x j) d.prior := integrable_pair _ _ _ _ d.quartic i j
  have hj : Integrable (fun x => x j) d.prior :=
    (d.prior_lp j).integrable (by norm_num)
  have hc := (d.center_lp i).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  simp_rw [he]
  have ht : Integrable (fun x => x i * x j - d.mean i * x j) d.prior :=
    hi.sub (hj.const_mul _)
  rw [integral_sub ht (hc.mul_const _),integral_mul_const,
    d.center_zero,zero_mul,sub_zero,integral_sub hi (hj.const_mul _),integral_const_mul]
  rfl

lemma association (F : Space I → ℝ) (hm : Monotone F) (j : I)
    (hi : Integrable (fun u => F (fun i => d.X i u,fun i => Z i u) * d.X j u) d.joint) :
    0 ≤ ∫ u, F (fun i => d.X i u,fun i => Z i u) * d.X j u ∂d.joint := by
  have := Noise.prob d.volume_pos
  let f := fun x z => F (fun i => d.center i x,z) * d.center j x
  change Integrable (Function.uncurry f) (d.prior.prod (Noise.law d.w)) at hi
  change 0 ≤ ∫ u, Function.uncurry f u ∂d.prior.prod (Noise.law d.w)
  rw [integral_prod_symm _ hi]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hi.prod_left_ae] with z hz
  exact Association.full d.J d.h d.low d.l d.bond_pos d.quartic
    (fun x => F (fun i => d.center i x,z))
    (fun x y h => hm ⟨fun i => sub_le_sub (h i) le_rfl,le_rfl⟩)
    j (d.mean j) (d.center_zero j) hz

end Channel
end Ordered.PhysicalSpin
end
