-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesNormalization
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
public import Ordered.Proofs.ThermalAction

/-!
# Finite free law and bare-action identity
The physical thermal
integral is in unscaled coordinates. Normalize its free density explicitly.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory
open scoped ENNReal

variable {I : Type} [Fintype I]

def normalizer (w : I → ℝ) (L : I → I → ℝ) := ∫ x, freeDensity w L x

def freeLaw (w : I → ℝ) (L : I → I → ℝ) : Measure (I → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (freeDensity w L x / normalizer w L))

theorem free_positive (w : I → ℝ) (L : I → I → ℝ) (x : I → ℝ) :
    0 < freeDensity w L x := exp_pos _

theorem free_continuous (w : I → ℝ) (L : I → I → ℝ) :
    Continuous (freeDensity w L) := by
  unfold freeDensity freeEnergy matAct
  fun_prop

variable {w : I → ℝ} {L : I → I → ℝ}

theorem probability (hz : 0 < normalizer w L) : IsProbabilityMeasure (freeLaw w L) := by
  have hi : Integrable (freeDensity w L) volume := by
    by_contra hn
    exact hz.ne' (integral_undef hn)
  have hp (x) : 0 ≤ freeDensity w L x / normalizer w L :=
    div_nonneg (free_positive ..).le hz.le
  constructor
  rw [freeLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (ae_of_all _ hp), integral_div]
  change ENNReal.ofReal (normalizer w L / normalizer w L) = _
  rw [div_self hz.ne', ENNReal.ofReal_one]

theorem normalized_integral (hz : 0 < normalizer w L) (f : (I → ℝ) → ℝ) :
    normalizer w L * (∫ x, f x ∂freeLaw w L) =
      ∫ x, freeDensity w L x * f x := by
  have hm : Measurable (fun x => ENNReal.ofReal (freeDensity w L x / normalizer w L)) :=
    ((free_continuous w L).div_const _).measurable.ennreal_ofReal
  rw [freeLaw, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (div_nonneg (free_positive ..).le hz.le), smul_eq_mul]
  field_simp

variable [DecidableEq I] {N : ℕ} [NeZero N] {e : ℝ} {lam : I → ℝ}

def readField (X : ZMod N × I → ℝ) (t : Fin N) (i : I) : ℝ :=
  X (ZMod.finEquiv N t,i)

omit [DecidableEq I] in
theorem sum_read (f : ZMod N × I → ℝ) :
    ∑ z, f z = ∑ t : Fin N, ∑ i, f (ZMod.finEquiv N t,i) := by
  rw [Fintype.sum_prod_type]
  exact ((ZMod.finEquiv N).toEquiv.sum_comp (fun t => ∑ i, f (t,i))).symm

omit [DecidableEq I] in
theorem bare_sum (S : Slice I) (X : ZMod N × I → ℝ) :
    S.bareAction e (readField X) =
      ∑ z, prodWeight N e S.weight z * bare (S.L z.2)
        (Longitude.mass (S.L z.2) (S.v z.2) (S.J z.2) (S.d z.2)) (X z) := by
  rw [sum_read]
  simp only [Slice.bareAction,readField,prodWeight,Finset.mul_sum,mul_assoc]

theorem endpoint_weight (S : Slice I) (A : TimeAction N e S.weight lam L)
    (start r : I → ℝ) (hl : lam = S.L)
    (hr : ∀ i, r i = Longitude.mass (S.L i) (S.v i) (S.J i) (S.d i))
    (X : ZMod N × I → ℝ) :
    A.model.weight (TimeAction.segment N start r 1) X =
      freeDensity (prodWeight N e S.weight) (prodLapMat N e L) X *
        exp (-S.bareAction e (readField X)) := by
  change exp (-Kinetic.energy (prodWeight N e S.weight) (prodLapMat N e L) X -
    ∑ z, prodWeight N e S.weight z *
      (lam z.2 * X z^4 + TimeAction.segment N start r 1 z * X z^2 / 2)) = _
  rw [Kinetic.quadratic (prodLapMat_is_GraphLaplacian A.length A.spatial),
    freeDensity,freeEnergy,bare_sum,← exp_add]
  congr 1
  simp only [TimeAction.segment,hl,hr,sub_self,zero_mul,one_mul,zero_add,
    Finset.sum_div,← sum_neg_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  unfold bare
  ring

theorem endpoint_Z (S : Slice I) (A : TimeAction N e S.weight lam L)
    (start r : I → ℝ) (hl : lam = S.L)
    (hr : ∀ i, r i = Longitude.mass (S.L i) (S.v i) (S.J i) (S.d i))
    (hz : 0 < normalizer (prodWeight N e S.weight) (prodLapMat N e L)) :
    A.Z start r 1 = normalizer (prodWeight N e S.weight) (prodLapMat N e L) *
      ∫ X, exp (-S.bareAction e (readField X))
        ∂freeLaw (prodWeight N e S.weight) (prodLapMat N e L) := by
  rw [normalized_integral hz]
  exact integral_congr_ae (ae_of_all _ (endpoint_weight S A start r hl hr))

namespace Model

variable {n : ℕ} {b R B : ℝ} (P : Model n R b) (g : Grid b R)

theorem normalizer_pos (hB : spatialConstant ≤ B) (N : ℕ) [NeZero N] :
    0 < normalizer (prodWeight N g.e (P.S g).weight) (prodLapMat N g.e (P.space g hB).lap) := by
  rw [normalizer,P.free_integral g hB]
  exact mul_pos (pow_pos (P.factor_pos g) _) (freeGrid_pos _ _ (NeZero.pos _))

def law (N : ℕ) [NeZero N] : Measure (ZMod N × Site n g.m → ℝ) :=
  freeLaw (prodWeight N g.e (P.S g).weight)
    (prodLapMat N g.e (P.space g (le_refl spatialConstant)).lap)

instance law_probability (N : ℕ) [NeZero N] : IsProbabilityMeasure (P.law g N) :=
  probability (P.normalizer_pos g (le_refl spatialConstant) N)

theorem law_endpoint (hB : spatialConstant ≤ B)
    {l r : Site n g.m → ℝ} (A : TimeAction N g.e (P.S g).weight l (P.space g hB).lap)
    (start : Site n g.m → ℝ) (hl : l = (P.S g).L) (hr : r = P.bareMass g) :
    A.Z start r 1 =
      (P.factor g ^ N * freeGrid P.M.band g N) *
        ∫ X, exp (-(P.S g).bareAction g.e (readField X)) ∂P.law g N := by
  rw [endpoint_Z (P.S g) A start r hl (by rw [hr]; exact P.mass_match g)
    (P.normalizer_pos g hB N), normalizer, P.free_integral g hB]
  rfl

end Model

end Ordered.RingModes
