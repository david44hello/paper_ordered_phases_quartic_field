-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairIncrements

/-! The heat part of the 128th power of M_s. Integrate the finitely
many off-diagonal entries first. This gives a finite, convex observable
even on every exceptional sample path. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
variable {I : Type} [Fintype I] {g : Model I} {a s : ℝ}

structure Heat (g : Model I) where
  H : ℝ → I → I → ℝ
  nonneg : ∀ u ≥ 0, ∀ i j, 0 ≤ H u i j
  stochastic : ∀ u ≥ 0, ∀ i, row g.w (H u i) = 1
  sym : ∀ u ≥ 0, ∀ i j, H u i j = H u j i
  start : ∀ i j, i ≠ j → H 0 i j = 0
  diff : ∀ i j, Differentiable ℝ (fun t => H t i j)

namespace Heat

variable (p : Heat g)

def rate (u : ℝ) (i j : I) : ℝ :=
  if i = j then 0 else u ^ (-(5:ℝ)/4) * p.H u i j

def W (a : ℝ) (i j : I) := a ^ (-(1:ℝ)/4) * ∫ u in Ioc 0 a⁻¹, p.rate u i j

lemma rate_nonneg (i j : I) (hu : 0 ≤ s) : 0 ≤ p.rate s i j := by
  unfold rate
  split
  · exact le_rfl
  exact mul_nonneg (Real.rpow_nonneg hu _) (p.nonneg s hu _ _)

theorem integrable_rate (i j : I) (_ha : 0 < a) :
    IntegrableOn (fun u => p.rate u i j) (Ioc 0 a⁻¹) := by
  by_cases he : i = j
  · simp [rate,he]
  let f := fun u => p.H u i j
  have hc : Continuous (dslope f 0) := continuous_iff_continuousAt.mpr fun t => by
    by_cases h : t = 0
    · subst t
      exact continuousAt_dslope_same.mpr (p.diff i j _)
    · exact (continuousAt_dslope_of_ne h).mpr (p.diff i j).continuous.continuousAt
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a⁻¹)
    (by norm_num : (-1:ℝ) < -1/4)).mul_continuousOn hc.continuousOn
  refine hi.1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  change u ^ (-(1:ℝ)/4) * dslope f 0 u = p.rate u i j
  rw [dslope_of_ne _ hu.1.ne',slope_def_field,sub_zero,
    show f 0 = 0 from p.start i j he,sub_zero,rate,ite_eq_right he]
  rw [div_eq_mul_inv (f u) u,mul_comm (f u),← mul_assoc,← Real.rpow_neg_one,← Real.rpow_add hu.1,
    show -(1:ℝ)/4 + -1 = -5/4 by norm_num]

theorem w_nonneg (ha : 0 < a) (i j : I) : 0 ≤ p.W a i j :=
  mul_nonneg (Real.rpow_nonneg ha.le _) (setIntegral_nonneg measurableSet_Ioc
    (fun _ hu => p.rate_nonneg _ _ hu.1.le))

theorem w_mono (ha : 0 < a) (hs : a ≤ s) (i j : I) :
    p.W s i j ≤ p.W a i j := by
  have hs0 := ha.trans_le hs
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos ha hs (by norm_num)) ?_
    (setIntegral_nonneg measurableSet_Ioc (fun _ hu => p.rate_nonneg _ _ hu.1.le))
    (Real.rpow_nonneg ha.le _)
  exact setIntegral_mono_set (p.integrable_rate i j ha)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact p.rate_nonneg _ _ hu.1.le)
    (Eventually.of_forall (fun u hu => Ioc_subset_Ioc_right (by simpa using one_div_le_one_div_of_le ha hs) hu))

theorem weighted (ha : 0 < a) {f : I → I → ℝ} (hf : ∀ i, f i i = 0) :
    IntegrableOn (fun u => u ^ (-(5:ℝ)/4) * avg g.w (p.H u) f) (Ioc 0 a⁻¹) ∧
    avg g.w (p.W a) f =
      a ^ (-(1:ℝ)/4) * ∫ u in Ioc 0 a⁻¹, u ^ (-(5:ℝ)/4) * avg g.w (p.H u) f := by
  have he (u : ℝ) : u ^ (-(5:ℝ)/4) * avg g.w (p.H u) f =
      ∑ i, ∑ j, (g.w i * g.w j * f i j) * p.rate u i j := by
    simp only [avg,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold rate
    split
    · subst j; simp [hf]
    · ring
  have hi (i j : I) := (p.integrable_rate i j ha).const_mul (g.w i * g.w j * f i j)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j,?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,W]
  ring

theorem integrate (ha : 0 < a) {f : I → I → ℝ} (hf : ∀ i, f i i = 0)
    {K : ℝ} (h : ∀ u ∈ Ioc 0 a⁻¹, avg g.w (p.H u) f ≤ K * Real.sqrt a * Real.sqrt u) :
    avg g.w (p.W a) f ≤ 4*K := by
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a⁻¹)
    (by norm_num : (-1:ℝ) < -3/4)).1.const_mul (K * Real.sqrt a)
  obtain ⟨hint,hw⟩ := p.weighted ha hf
  rw [hw]
  have hle : (∫ u in Ioc 0 a⁻¹, u ^ (-(5:ℝ)/4) * avg g.w (p.H u) f) ≤
      ∫ u in Ioc 0 a⁻¹, (K * Real.sqrt a) * u ^ (-(3:ℝ)/4) := by
    refine setIntegral_mono_on hint hi measurableSet_Ioc fun u hu => ?_
    refine (mul_le_mul_of_nonneg_left (h u hu) (Real.rpow_nonneg hu.1.le _)).trans_eq ?_
    rw [mul_left_comm,Real.sqrt_eq_rpow u,← Real.rpow_add hu.1]
    norm_num
  refine (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ha.le _)).trans_eq ?_
  rw [integral_const_mul,← intervalIntegral.integral_of_le (inv_nonneg.mpr ha.le),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -3/4)),show -(3:ℝ)/4 + 1 = 1/4 by norm_num,
    Real.zero_rpow (by norm_num),sub_zero,Real.inv_rpow ha.le,← Real.rpow_neg ha.le,
    Real.sqrt_eq_rpow]
  have he : a ^ (-(1:ℝ)/4) * a ^ (1/2:ℝ) * a ^ (-(1/4:ℝ)) = 1 := by
    rw [← Real.rpow_add ha,← Real.rpow_add ha]
    norm_num
  linear_combination 4 * K * he

end Heat
end Block
end Ordered.TruePair
end
