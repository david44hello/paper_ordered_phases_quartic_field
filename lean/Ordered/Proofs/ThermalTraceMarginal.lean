-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTraceLaw
public import Ordered.Proofs.Thermal.ReplicaTrace

/-! Normalized antipodal densities, their marginals and
square-root tests for the finite transfer estimate. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace
open Thermal FiniteParts

namespace Action
variable {I : Type} [Fintype I] (D : Action I) (m : ℕ)

theorem trace_pos : 0 < D.trace m := by
  rw [trace, integral_pos_iff_support_of_nonneg (fun p => (D.square_pos m p).le) (D.B_sq m)]
  have he : Function.support (D.square m) = univ := by
    ext p
    simp [Function.mem_support,(D.square_pos m p).ne']
  rw [he]
  change 0 < (volume.prod volume : Measure (Pair I)) univ
  rw [← univ_prod_univ, Measure.prod_prod]
  simp [D.vol_ne]

def p (q : Pair I) := D.square m q / D.trace m
def marginal (x : Slice I) := ∫ z, D.p m (x,z)
def amp (x : Slice I) := Real.sqrt (D.marginal m x)
def vec (x : Slice I) := ∫ z, D.B m x z * D.amp m z

theorem p_meas : Measurable (D.p m) := (D.square_meas m).div_const _

theorem p_int : Integrable (D.p m) volume := (D.B_sq m).div_const _

theorem p_pos (q : Pair I) : 0 < D.p m q := div_pos (D.square_pos _ _) (D.trace_pos _)

theorem p_prob : (∫ q, D.p m q) = 1 := by
  unfold p
  rw [integral_div]
  exact div_self (D.trace_pos m).ne'

theorem p_symm (x y : Slice I) : D.p m (x,y) = D.p m (y,x) := by
  simp only [p,square,D.B_symm m x y]

theorem p_row (x : Slice I) : Integrable (fun y => D.p m (x,y)) volume :=
  (D.B_row m x).div_const _

theorem second (y : Slice I) : (∫ x, D.p m (x,y)) = D.marginal m y :=
  integral_congr_ae (ae_of_all _ fun x => D.p_symm m x y)

theorem marginal_pos (x : Slice I) : 0 < D.marginal m x := by
  rw [marginal,integral_pos_iff_support_of_nonneg
    (fun y => (D.p_pos m (x,y)).le) (D.p_row m x)]
  simp [Function.support, (D.p_pos _ _).ne', D.vol_ne]

theorem marginal_meas : Measurable (D.marginal m) :=
  ((D.p_meas m).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem marginal_int : Integrable (D.marginal m) volume :=
  (D.p_int m).integral_prod_left

theorem marginal_prob : (∫ x, D.marginal m x) = 1 :=
  (integral_prod _ (D.p_int m)).symm.trans (D.p_prob m)

theorem amp_meas : Measurable (D.amp m) := (D.marginal_meas m).sqrt

theorem amp_nn (x) : 0 ≤ D.amp m x := Real.sqrt_nonneg _

theorem amp_sq (x) : D.amp m x ^ 2 = D.marginal m x := Real.sq_sqrt (D.marginal_pos _ _).le

theorem amp_mem : MemLp (D.amp m) 2 volume := by
  rw [memLp_two_iff_integrable_sq (D.amp_meas m).aestronglyMeasurable]
  simp_rw [D.amp_sq]
  exact D.marginal_int m

def amps (q : Pair I) := D.amp m q.1 * D.amp m q.2

theorem amps_mem : MemLp (D.amps m) 2 volume := by
  have hm : Measurable (D.amps m) :=
    ((D.amp_meas m).comp measurable_fst).mul ((D.amp_meas m).comp measurable_snd)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp only [amps,mul_pow,D.amp_sq]
  exact (D.marginal_int m).mul_prod (D.marginal_int m)

theorem amps_unit : (∫ q, D.amps m q ^ 2) = 1 := by
  change (∫ q, D.amps m q ^ 2 ∂volume.prod volume) = 1
  simp only [amps,mul_pow,D.amp_sq]
  rw [integral_prod_mul (D.marginal m) (D.marginal m),D.marginal_prob,one_mul]

theorem B_mem : MemLp (Function.uncurry (D.B m)) 2 volume :=
  (memLp_two_iff_integrable_sq (D.B_meas m).aestronglyMeasurable).mpr (D.B_sq m)

theorem amplitude_integrable :
    Integrable (fun q : Pair I => D.amp m q.1 * D.B m q.1 q.2 * D.amp m q.2) volume := by
  refine ((D.amps_mem m).integrable_mul (D.B_mem m)).congr (ae_of_all _ fun q => ?_)
  simp only [Pi.mul_apply,amps,Function.uncurry]
  ring

theorem B_amp_int (x : Slice I) :
    Integrable (fun y => D.B m x y * D.amp m y) volume :=
  ((memLp_two_iff_integrable_sq (D.row_meas m x).aestronglyMeasurable).mpr
    (D.B_row m x)).integrable_mul (D.amp_mem m)

theorem vec_meas : Measurable (D.vec m) :=
  (((D.B_meas m).mul ((D.amp_meas m).comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem vec_sq : Integrable (fun x => D.vec m x ^ 2) volume := by
  refine (D.B_sq m).integral_prod_left.mono'
    ((D.vec_meas m).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have h := integral_mul_sq_le_sq_mul_sq volume (D.B_row m x)
    (D.amp_mem m).integrable_sq (D.B_amp_int m x)
  simp_rw [D.amp_sq,D.marginal_prob,mul_one] at h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h

def comp (q : Pair I) := ∫ z, D.B m q.1 z * D.B m z q.2

theorem comp_eq : D.comp m = Function.uncurry (D.B (m+m+1)) :=
  funext fun q => (D.B_add m m q.1 q.2).symm

theorem comp_mem : MemLp (D.comp m) 2 volume := by rw [D.comp_eq]; exact D.B_mem _

def rows (x : Slice I) := ∫ u, D.B m x u ^ 2

theorem rows_int : Integrable (D.rows m) volume := (D.B_sq m).integral_prod_left

theorem rows_total : (∫ q : Pair I, D.rows m q.1 * D.rows m q.2) = (D.trace m)^2 := by
  change (∫ q : Pair I, D.rows m q.1 * D.rows m q.2 ∂volume.prod volume) = _
  rw [integral_prod_mul (D.rows m) (D.rows m),pow_two]
  have h : (∫ x, D.rows m x) = D.trace m := (integral_prod _ (D.B_sq m)).symm
  rw [h]

/-- The quadratic form for the square of the bridge is the norm
square of the propagated marginal square root. -/
theorem vec_fubini :
    (∫ x, D.vec m x ^ 2) = ∫ q : Pair I, D.amps m q * D.comp m q := by
  let F := fun x (q : Pair I) =>
    (D.B m x q.1 * D.amp m q.1) * (D.B m x q.2 * D.amp m q.2)
  have hF : Measurable (Function.uncurry F) := by
    have h₁ : Measurable (fun p : Pair I => D.B m p.1 p.2) := D.B_meas m
    have h₂ := D.amp_meas m
    unfold F Function.uncurry
    fun_prop
  have he (x : Slice I) : (∫ q, F x q) = D.vec m x ^ 2 := by
    rw [pow_two]
    exact integral_prod_mul (fun y => D.B m x y * D.amp m y)
      (fun y => D.B m x y * D.amp m y)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => (D.B_amp_int m x).mul_prod (D.B_amp_int m x), ?_⟩
    refine (D.vec_sq m).congr (ae_of_all _ fun x => ?_)
    change D.vec m x ^ 2 = ∫ q, ‖F x q‖
    rw [← he]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (D.B_pos _ _ _).le (D.amp_nn _ _))
      (mul_nonneg (D.B_pos _ _ _).le (D.amp_nn _ _)))).symm
  simp_rw [← he]
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  change (∫ x, F x q) = D.amps m q * D.comp m q
  rw [comp,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [F,amps]
  rw [D.B_symm m x q.1]
  ring

end Action
end Ordered.ThermalTrace
end
