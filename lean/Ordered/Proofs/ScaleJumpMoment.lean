-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGaussianPower

/-! Dominate each increment separately by the doubled-scale root field. This preserves the small heat-time factor after the graph average. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Charts Real
open scoped RealInnerProductSpace
variable {X A : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {a b s : ℝ}

namespace Grid
variable (G : ℕ → Grid ν d a b) (F : Realization G)

theorem jump_variance (H : Grid ν d a b) (hq : 1 ≤ q) (i j : H.I) :
    ∑ k, (H.coeff q i k-H.coeff q j k)^2 ≤
      jVar (H.mesh.concrete hq).a.model (H.system.root q) q i j := by
  have hp := zero_le_one.trans hq
  let f := fun k => H.system.root q i k - H.system.root q j k
  change _ ≤ 2*q * TruePair.square H.mesh.G.w f
  rw [← Modes.parseval H.ortho f,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have he : smear H.mesh.G.w f (H.system.b k) =
      H.system.rootCoeff q k * (H.system.b k i - H.system.b k j) := by
    rw [mul_sub,← Modes.smear_root H.ortho,← Modes.smear_root H.ortho]
    simp only [smear,f,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [he,coeff,coeff,← mul_sub,mul_pow,mul_pow]
  have hk := IncGaussian.low_le H.system hp k
  rw [mul_pow,sq_sqrt (by positivity : 0 ≤ 2*q)] at hk
  exact (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans_eq (by ring)

theorem jump_moment (hq : 1 ≤ q) (n : ℕ) (i j : (G n).I) :
    (∫ z, (noise G n 0 q z i-noise G n 0 q z j) ^ 128 ∂F.prob.toMeasure) ≤
      jNormal ((G n).mesh.concrete hq).a.model ((G n).system.root q) q i j := by
  let u := fun k => (G n).coeff q i k - (G n).coeff q j k
  have he (z : Sample G) :
      noise G n 0 q z i - noise G n 0 q z j = Site.read 0 u (CommonWhite.draw n z) := by
    simp only [noise,read_site,Site.read,u,zero_add,sub_mul,Finset.sum_sub_distrib]
  simp_rw [he]
  have hv := (moment_coord G F n 64 u).2
  change (∫ z, Site.read 0 u (CommonWhite.draw n z) ^ 128 ∂F.prob.toMeasure) =
    normalMoment * (∑ k, u k ^ 2)^64 at hv
  rw [hv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (jump_variance (G n) hq i j) _) normal_nonneg

def weightedJump (n : ℕ) (q t : ℝ) (z : Sample G) :=
  TruePair.Block.avg (G n).mesh.G.w ((G n).mesh.G.kernel t)
    (fun i j => (noise G n 0 q z i-noise G n 0 q z j)^128)

def jumpCap (a d q : ℝ) :=
  let D := Physical.allowance a d
  normalMoment * (4*(2*freeConst D))^63 * (12*D*freeConst D) * q^32 * √q

theorem trace_bound (hq : 1 ≤ q) (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 q⁻¹) :
    (∫ z, weightedJump G n q t z ∂F.prob.toMeasure) ≤ jumpCap a d q * √t := by
  let H := (G n).mesh.concrete hq
  have hr := regular H.path H.a.heat rfl rfl
  have hv := RootEstimate.rows hr ((G n).mesh.actual hq).equation H.ortho H.massOne rfl
    H.a.heat.sizes.volume hq
  have hx := hv.inc (zero_lt_one.trans_le hq) (mul_nonneg (by norm_num) hr.nonneg) ht
  refine le_trans ?_ hx
  let w := fun i j => (G n).mesh.G.w i * (G n).mesh.G.w j * (G n).mesh.G.kernel t i j
  have hi (i j : (G n).I) := (moment_diff G F hq n 64 i j).1.const_mul (w i j)
  unfold weightedJump TruePair.Block.avg
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (jump_moment G F hq n i j)
    (mul_nonneg (mul_nonneg ((G n).mesh.valid.pos i).le ((G n).mesh.valid.pos j).le)
      ((G n).mesh.heat.nonneg t ht.1.le i j))

end Grid

end Ordered.ScaleEvolution
end
