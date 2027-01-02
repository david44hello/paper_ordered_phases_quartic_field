-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTraceAction

/-! The integrated positive bridge. Its two exterior factors
give uniform control of all rows and products used in sewing. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalTrace
open Thermal FiniteParts

variable {I : Type} [Fintype I]

namespace Action
variable (D : Action I)

def gas : QuarticGibbsModel I where
  ω i := D.ε * D.w i / 2
  k := D.lam
  γ := 0
  E_kin x := D.ε * Kinetic.energy D.w D.L x / 2
  hω_pos i := half_pos (mul_pos D.step (D.vol i))
  hk_pos := D.coupling
  hE_cont := by unfold Kinetic.energy; fun_prop
  hE_nn x := div_nonneg (mul_nonneg D.step.le (Kinetic.nonneg D.vol D.spatial x)) zero_le_two

def ψ := D.gas.weight D.r

theorem ψ_eq (x : Slice I) : D.ψ x = Real.exp (-(D.localEnergy x / 2)) := by
  unfold ψ gas QuarticGibbsModel.weight localEnergy
  congr 1
  dsimp only
  rw [add_div,Finset.sum_div]
  simp_rw [div_mul_eq_mul_div]
  ring

theorem ψ_pos (x : Slice I) : 0 < D.ψ x := Real.exp_pos _

theorem ψ_meas : Measurable D.ψ := (D.gas.continuous_weight D.r).measurable

theorem ψ_int : Integrable D.ψ volume := (D.gas.integrable_weight_and_sq D.r).1

theorem ψ_bounded : ∃ c : ℝ, 0 < c ∧ ∀ x, D.ψ x ≤ c := by
  let R := ∑ i, |D.r i|
  have hr : ∀ i, |D.r i| ≤ R :=
    fun i => Finset.single_le_sum (fun j _ => abs_nonneg (D.r j)) (Finset.mem_univ i)
  have hb (x : Slice I) : D.ψ x ≤ D.gas.domMajorant R 0 := by
    refine (D.gas.weight_and_sq_le_domMajorant hr x).1.trans ?_
    unfold QuarticGibbsModel.domMajorant
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    simp
  exact ⟨_,(D.ψ_pos 0).trans_le (hb 0),hb⟩

theorem ψ_sq : Integrable (fun x => D.ψ x ^ 2) volume := by
  obtain ⟨c,_,hc⟩ := D.ψ_bounded
  refine (D.ψ_int.mul_const c).mono' (D.ψ_meas.pow_const 2).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
    exact mul_le_mul_of_nonneg_left (hc x) (D.ψ_pos _).le

theorem kernel_le (x y : Slice I) : D.kernel x y ≤ D.ψ x * D.ψ y := by
  rw [kernel,stepEnergy,D.ψ_eq,D.ψ_eq,← Real.exp_add,Real.exp_le_exp]
  linarith [D.bond_nonneg x y]

/-- The index counts integrated interior slices. Thus the path length
in time steps is one more than the index. -/
def B : ℕ → Slice I → Slice I → ℝ
  | 0 => D.kernel
  | m+1 => fun x y => ∫ z, D.kernel x z * B m z y

theorem B_meas (m : ℕ) : Measurable (Function.uncurry (D.B m)) := by
  induction m with
  | zero => exact D.kernel_cont.measurable
  | succ m ih =>
    have h : Measurable (fun p : (Slice I × Slice I) × Slice I =>
        D.kernel p.1.1 p.2 * D.B m p.2 p.1.2) :=
      (D.kernel_cont.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (ih.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem row_meas (m : ℕ) (x : Slice I) : Measurable (D.B m x) :=
  (D.B_meas m).comp measurable_prodMk_left

theorem col_meas (m : ℕ) (y : Slice I) : Measurable (fun x => D.B m x y) :=
  (D.B_meas m).comp measurable_prodMk_right

def scale (m : ℕ) := (∫ x, D.ψ x^2) ^ m

theorem scale_nn (m : ℕ) : 0 ≤ D.scale m :=
  pow_nonneg (integral_nonneg fun _ => sq_nonneg _) _

include D in
theorem vol_ne : (volume : Measure (Slice I)) ≠ 0 := by
  intro he
  have h := D.gas.partitionZ_pos D.r
  rw [QuarticGibbsModel.partitionZ,he,integral_zero_measure] at h
  exact lt_irrefl _ h

theorem B_spec (m : ℕ) (x y : Slice I) :
    0 < D.B m x y ∧ D.B m x y ≤ D.scale m * D.ψ x * D.ψ y := by
  induction m generalizing x with
  | zero =>
    rw [B]
    exact ⟨D.kernel_pos x y,by simpa [scale] using D.kernel_le x y⟩
  | succ m ih =>
    let c := D.scale m * D.ψ x * D.ψ y
    have hg : Integrable (fun z => c * D.ψ z ^ 2) volume := D.ψ_sq.const_mul c
    have hn (z) : 0 < D.kernel x z * D.B m z y := mul_pos (D.kernel_pos _ _) (ih z).1
    have hb (z) : D.kernel x z * D.B m z y ≤ c * D.ψ z ^ 2 := by
      refine (mul_le_mul (D.kernel_le x z) (ih z).2 (ih z).1.le
        (mul_pos (D.ψ_pos _) (D.ψ_pos _)).le).trans_eq ?_
      unfold c
      ring
    have hi : Integrable (fun z => D.kernel x z * D.B m z y) volume := by
      refine hg.mono' ((D.row_meas 0 x).mul (D.col_meas m y)).aestronglyMeasurable ?_
      exact ae_of_all _ fun z => (Real.norm_of_nonneg (hn z).le).trans_le (hb z)
    rw [B]
    constructor
    · rw [integral_pos_iff_support_of_nonneg (fun z => (hn z).le) hi]
      simp [Function.support, (hn _).ne']
      exact D.vol_ne
    · refine (integral_mono hi hg hb).trans_eq ?_
      rw [integral_const_mul]
      unfold c scale
      rw [pow_succ]
      ring

theorem B_pos (m : ℕ) (x y : Slice I) : 0 < D.B m x y := (D.B_spec m x y).1

theorem B_le (m : ℕ) (x y : Slice I) : D.B m x y ≤ D.scale m * D.ψ x * D.ψ y :=
  (D.B_spec m x y).2

theorem B_row (m : ℕ) (x : Slice I) : Integrable (fun y => D.B m x y ^ 2) volume := by
  refine (D.ψ_sq.const_mul ((D.scale m * D.ψ x)^2)).mono'
    ((D.row_meas m x).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (D.B_pos _ _ _).le (D.B_le _ _ _) _

theorem B_col (m : ℕ) (y : Slice I) : Integrable (fun x => D.B m x y ^ 2) volume := by
  refine (D.ψ_sq.const_mul ((D.scale m * D.ψ y)^2)).mono'
    ((D.col_meas m y).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (D.B_pos _ _ _).le ((D.B_le _ _ _).trans_eq (mul_right_comm _ _ _)) _

theorem B_comp_int (m n : ℕ) (x y : Slice I) :
    Integrable (fun z => D.B m x z * D.B n z y) volume :=
  ((memLp_two_iff_integrable_sq (D.row_meas m x).aestronglyMeasurable).mpr (D.B_row m x)).integrable_mul
    ((memLp_two_iff_integrable_sq (D.col_meas n y).aestronglyMeasurable).mpr (D.B_col n y))

theorem B_sq (m : ℕ) :
    Integrable (fun q : Slice I × Slice I => D.B m q.1 q.2 ^ 2) volume := by
  refine ((D.ψ_sq.mul_prod D.ψ_sq).const_mul (D.scale m ^ 2)).mono'
    ((D.B_meas m).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_assoc, ← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (D.B_pos _ _ _).le (D.B_le _ _ _) _

theorem B_add (m n : ℕ) (x y : Slice I) :
    D.B (m+n+1) x y = ∫ z, D.B m x z * D.B n z y := by
  induction m generalizing x with
  | zero => rw [zero_add]; rfl
  | succ m ih =>
    let F := fun z u => D.kernel x z * (D.B m z u * D.B n u y)
    let c := D.ψ x * D.scale m * D.scale n * D.ψ y
    have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
      have hm : Measurable (Function.uncurry F) :=
        ((D.row_meas 0 x).comp measurable_fst).mul
          ((D.B_meas m).mul ((D.col_meas n y).comp measurable_snd))
      refine ((D.ψ_sq.mul_prod D.ψ_sq).const_mul c).mono' hm.aestronglyMeasurable ?_
      refine ae_of_all _ fun ⟨z,u⟩ => ?_
      change ‖D.kernel x z * (D.B m z u * D.B n u y)‖ ≤ c * (D.ψ z ^ 2 * D.ψ u ^ 2)
      have hp := mul_pos (D.B_pos m z u) (D.B_pos n u y)
      rw [Real.norm_of_nonneg (mul_pos (D.kernel_pos x z) hp).le]
      refine (mul_le_mul (D.kernel_le _ _)
        (mul_le_mul (D.B_le _ _ _) (D.B_le _ _ _) (D.B_pos _ _ _).le
          ((D.B_pos _ _ _).le.trans (D.B_le _ _ _)))
        hp.le (mul_pos (D.ψ_pos _) (D.ψ_pos _)).le).trans_eq ?_
      unfold c
      ring
    rw [show m+1+n+1 = (m+n+1)+1 by omega, B]
    simp_rw [ih,← integral_const_mul]
    refine (integral_integral_swap hi).trans ?_
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      simp only [B, ← integral_mul_const]
      simp only [F,mul_assoc]

theorem B_symm (m : ℕ) (x y : Slice I) : D.B m x y = D.B m y x := by
  induction m generalizing x y with
  | zero => exact D.kernel_symm x y
  | succ m ih =>
    rw [show m+1 = m+0+1 by omega,D.B_add m 0 x y]
    change _ = ∫ z, D.kernel y z * D.B m z x
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change D.B m x z * D.kernel z y = D.kernel y z * D.B m z x
      rw [ih,D.kernel_symm z y,mul_comm]

end Action
end Ordered.ThermalTrace
end
