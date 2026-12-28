-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoOrbit
public import Ordered.Proofs.ThermalTrace

/-! The interacting spin law is the actual product-graph Gibbs
law. Its pair interactions are ferromagnetic and its first moments vanish. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

variable {I : Type} [Fintype I] [DecidableEq I]
  {N : ℕ} [NeZero N] {ε : ℝ} {w lam : I → ℝ} {L : I → I → ℝ}

namespace Gibbs
variable (a : TimeAction N ε w lam L) (d r : I → ℝ) (s : ℝ)

abbrev law := (probability a d r s).toMeasure

def density (x : Spin (ZMod N × I)) :=
  a.model.weight (TimeAction.segment N d r s) x / a.Z d r s

theorem meas : Measurable (density a d r s) :=
  (a.model.continuous_weight _).measurable.div_const _

theorem pos (x) : 0 < density a d r s x := div_pos (Real.exp_pos _) (a.pos d r s)

theorem law_eq :
    law a d r s = volume.withDensity (fun x => ENNReal.ofReal (density a d r s x)) := by
  change (ENNReal.ofReal (a.Z d r s))⁻¹ • gibbs a d r s = _
  rw [gibbs, ← withDensity_smul _ (a.model.continuous_weight _).measurable.ennreal_ofReal]
  apply withDensity_congr_ae
  exact ae_of_all _ fun x => by
    simp only [density,Pi.smul_apply,smul_eq_mul, ENNReal.ofReal_div_of_pos (a.pos d r s)]
    rw [div_eq_mul_inv,mul_comm]

theorem expectation (f : Spin (ZMod N × I) → ℝ) :
    (∫ x, f x ∂law a d r s) =
      (∫ x, f x * a.model.weight (TimeAction.segment N d r s) x) / a.Z d r s := by
  rw [law_eq, integral_withDensity_eq_integral_toReal_smul (meas a d r s).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [ENNReal.toReal_ofReal (pos a d r s x).le, smul_eq_mul]
  unfold density
  ring

theorem two (i : ZMod N × I) : MemLp (fun x => x i) 2 (law a d r s) := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable,
    law_eq,integrable_withDensity_iff_integrable_smul' (meas a d r s).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (((a.model.integrable_weight_and_sq (TimeAction.segment N d r s)).2 i).div_const
    (a.Z d r s)).congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (pos a d r s x).le,smul_eq_mul]
  unfold density
  ring

theorem even (x : Spin (ZMod N × I)) :
    a.model.weight (TimeAction.segment N d r s) (-x) =
      a.model.weight (TimeAction.segment N d r s) x := by
  have h : a.model.E_kin (-x) = a.model.E_kin x := by
    unfold TimeAction.model Kinetic.gas
    simp only [Kinetic.energy,Pi.neg_apply,neg_sub_neg]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [QuarticGibbsModel.weight,h,Pi.neg_apply,neg_sq,Even.neg_pow (by decide : Even 4)]

theorem mean_zero (i : ZMod N × I) :
    (∫ x, x i ∂law a d r s) = 0 := by
  rw [expectation]
  let f := fun x : Spin (ZMod N × I) => x i * a.model.weight (TimeAction.segment N d r s) x
  have he : (fun x => f (-x)) = -f := by
    funext x
    simp only [f,even,Pi.neg_apply,neg_mul]
  have h : (∫ x, f (-x)) = ∫ x, f x := integral_neg_eq_self f volume
  rw [he,integral_neg'] at h
  have hf : (∫ x, f x) = 0 := by linarith
  exact div_eq_zero_iff.mpr (.inl hf)

theorem second (i j : ZMod N × I) :
    (∫ x, x i * x j ∂law a d r s) = a.G d r s i j :=
  expectation a d r s (fun x => x i * x j)

def interaction (i j : ZMod N × I) :=
  -(prodWeight N ε w i * prodLapMat N ε L i j)

def potential (i : ZMod N × I) (z : ℝ) :=
  prodWeight N ε w i * (lam i.2 * z^4 + TimeAction.segment N d r s i * z^2 / 2)

include a in
theorem attractive (i j : ZMod N × I) (hne : i ≠ j) :
    0 ≤ interaction (ε := ε) (w := w) (L := L) i j :=
  neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (prodWeight_pos a.step a.vol i).le
    ((prodLapMat_is_GraphLaplacian a.length a.spatial).off_diag_nonpos i j hne))

theorem ferro (x : Spin (ZMod N × I)) :
    density a d r s x = (a.Z d r s)⁻¹ * Real.exp
      ((1/2) * (∑ p : (ZMod N × I) × (ZMod N × I),
        interaction (ε := ε) (w := w) (L := L) p.1 p.2 * x p.1 * x p.2) -
       ∑ i, potential (ε := ε) (w := w) (lam := lam) d r s i (x i)) := by
  have h : (∑ p : (ZMod N × I) × (ZMod N × I),
      interaction (ε := ε) (w := w) (L := L) p.1 p.2 * x p.1 * x p.2) =
      -(∑ i, prodWeight N ε w i * x i * matAct (prodLapMat N ε L) x i) := by
    rw [Fintype.sum_prod_type,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matAct,Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold interaction; ring
  rw [h,density,div_eq_inv_mul]
  congr 2
  unfold QuarticGibbsModel.weight
  congr 1
  simp only [TimeAction.model,Kinetic.gas]
  rw [Kinetic.quadratic (prodLapMat_is_GraphLaplacian a.length a.spatial)]
  unfold potential
  ring

end Gibbs
end Ordered.ThermalInfo
end
