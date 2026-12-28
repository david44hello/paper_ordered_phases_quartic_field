-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Profile
public import Ordered.Proofs.ThermalAll
public import Ordered.Proofs.ProfileAssembly

/-! Sections 9 and 23. The constant traces use the same physical
finite parts as the varying profiles. A single mass budget applies
to the whole range of radii, ring counts and constant dilations. -/
@[expose] public section
noncomputable section
open Filter Set Real
namespace Ordered.Thermal

open Pressure Curvature Longitude

structure Laws : Prop where
  prediction : Geometry.Prediction
  signed : ThermalInfo.Signed
  gaussian : GaussianSites.DegreeFour

def residualBound (lam mu B : ℝ) :=
  flatResidualMassBound lam mu 1 5 +
    (1/4 + (12 * |lam| * 5 + 96*lam^2*5^2)*B)

def areaBound (lam mu B : ℝ) :=
  max 0 ((RingModes.Model.budget lam (lam*5) (residualBound lam mu B)).cost * 4 * π)

variable {n : ℕ} {R lam mu x : ℝ} {B : Profile.Budget} (K : Profile.Kernel R B)

theorem residual {x : ℝ} (hx : x ∈ Icc (1:ℝ) 5) :
    |Profile.mass R lam mu K.K.BR1 K.K.JR1 x| ≤ residualBound lam mu B.fp := by
  have hf := K.K.hfp_bound.trans (mul_le_mul_of_nonneg_right K.fp (sq_nonneg _))
  have hp := K.K.hcfp_nonneg.trans K.fp
  have hr : R⁻¹ ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans K.K.hR))
      (inv_le_one_of_one_le₀ K.K.hR) 2).trans_eq (one_pow _)
  have ha := abs_flatResidualMass_le (lam := lam) (mu := mu) one_pos hx.1 hx.2
  have he := cylinderResidualMass_sub_flat_bound (lam := lam) (mu := mu)
    (zero_le_one.trans hx.1) hx.2 hf
  let u := Profile.mass R lam mu K.K.BR1 K.K.JR1 x
  let v := flatResidualMass lam mu x
  calc
    |u| = |v + (u-v)| := by congr 1; ring
    _ ≤ |v| + |u-v| := abs_add_le _ _
    _ ≤ _ := add_le_add ha (he.trans (mul_le_of_le_one_right (by positivity) hr))

theorem half_long (hr : 1 ≤ R) : 1 ≤ halfTime R := by
  have hl : 1 ≤ log 5 := (le_log_iff_exp_le (by norm_num : (0:ℝ) < 5)).mpr
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  exact one_le_mul_of_one_le_of_one_le hr hl

def profileModel (hn : 2 ≤ n) (hl : 0 < lam) (mu : ℝ) (hx : x ∈ Icc (1:ℝ) 5) :
    RingModes.Model n R (halfTime R) where
  rings := hn
  radius := K.K.hR
  period := zero_lt_one.trans_le (half_long K.K.hR)
  L _ := lam*x
  d _ := Profile.mass R lam mu K.K.BR1 K.K.JR1 x
  lower := lam
  upper := lam*5
  positive := hl
  bounds _ := ⟨le_mul_of_one_le_right hl.le hx.1,mul_le_mul_of_nonneg_left hx.2 hl.le⟩

/-- Exact interpretation of the two constant traces of Section 23.
The variable trace is treated in the chart and transfer arguments. -/
def ConstantTraces (hl : 0 < lam) (mu : ℝ) (D : Traces) : Prop :=
  ∃ (n : ℕ) (hn : 2 ≤ n), ∀ x, ∀ hx : x ∈ Icc (1:ℝ) 5,
    let P := profileModel K hn hl mu hx
    D.short x = circleZ P.M.band (halfTime R) P.firstLoop.Y ∧
    D.full x = circleZ P.M.band (2*halfTime R) P.secondLoop.Y

variable {K} {D : Traces} {hl : 0 < lam}

theorem ConstantTraces.thermal (h : ConstantTraces K hl mu D) (a : Laws) :
    D.ThermalBound (areaBound lam mu B.fp * R^2) := by
  obtain ⟨n,hn,eq⟩ := h
  intro x hx
  let P := profileModel K hn hl mu hx
  have hd : ∀ i, |P.d i| ≤ residualBound lam mu B.fp := fun _ => residual K hx
  have ht := P.all_periods (half_long K.K.hR) hd a.prediction a.signed a.gaussian
  have he : D.thermal x = P.logPair := by
    rw [Traces.thermal,Traces.logL,Traces.logT,(eq x hx).1,(eq x hx).2]
    rfl
  rw [he]
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R))⟩

end Ordered.Thermal
end
