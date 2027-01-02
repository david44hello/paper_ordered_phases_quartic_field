-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBackPartsFirst

/-! The tame part of the polynomial Hessian and the tails. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical InnerProductSpace
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section BackEstimate
variable {k : ℕ}

namespace BackAt
variable {G : Collars.Grid (Fin k)} {v : Fin k → ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℝ} {S : Scale.Graph (Fin k)} {H : Fin k → Fin k → ℝ} {t B : ℝ}
    {m : ℕ → ℝ} {x g : Ω → Fin k → ℝ} (h : BackAt G v P M S H t B m x g)
include h

/-- A row of the polynomial part with a bound for each pair. -/
theorem pair_row {f : Fin k → ℝ} {F : Fin k → Fin k → ℝ} {s : ℝ} (hs : 0 ≤ s) (i : Fin k)
    (hF : ∀ j, |F i j| ≤ s*(backN S t i j*(|f i| + |f j|))) :
    |∑ j, G.w j * F i j| ≤ s*(2*B*|f i| + ∑ j, G.w j * backN S t i j * |f j|) := by
  have hw (j) := (h.W.volume j).le
  calc
    _ ≤ ∑ j, s*(G.w j*backN S t i j*|f i| + G.w j*backN S t i j*|f j|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_of_nonneg (hw j)]
      linarith [mul_le_mul_of_nonneg_left (hF j) (hw j)]
    _ = s*((∑ j, G.w j*backN S t i j)*|f i| + ∑ j, G.w j * backN S t i j * |f j|) := by
      rw [Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (h.row_N i) (abs_nonneg _)) le_rfl) hs

theorem pair_meas (i j : Fin k) : AEStronglyMeasurable (fun z => backPair S H (x z) (g z) i j) P := by
  have hu (i) : AEStronglyMeasurable (fun z => backDrift S H (g z) i) P := by
    unfold backDrift
    rw [h.vol]
    exact h.drift_meas i
  have h₁ (i) : AEStronglyMeasurable (fun z => S.deriv₁ i (x z i)) P :=
    h.meas (F := S.deriv₁ i) (by unfold Scale.Graph.deriv₁; fun_prop) i
  have h₂ (i) : AEStronglyMeasurable (fun z => S.deriv₂ i (x z i)) P :=
    h.meas (F := S.deriv₂ i) (by unfold Scale.Graph.deriv₂; fun_prop) i
  have h₃ (i) : AEStronglyMeasurable (fun z => Polynomial.third S i (x z i)) P :=
    h.meas (F := Polynomial.third S i) (by unfold Polynomial.third; fun_prop) i
  unfold backPair
  exact ((((((h₃ i).mul (hu i)).mul (h₁ j)).add (((h₂ i).mul (h₂ j)).mul (hu j))).const_mul _).add
    (((((hu i).const_mul _).mul (h₂ j)).add (((h₃ i).mul (h₃ j)).mul (hu j))).const_mul _)).neg

theorem tame_meas {F : Ω → ℝ} (hF : AEStronglyMeasurable F P) (i j : Fin k) :
    AEStronglyMeasurable (fun z => if Tame t (x z i) ∧ Tame t (x z j) then F z else 0) P ∧
    AEStronglyMeasurable (fun z => if Tame t (x z i) ∧ Tame t (x z j) then 0 else F z) P := by
  have hχ : Measurable fun y : ℝ => if Tame t y then (1:ℝ) else 0 :=
    Measurable.ite measurable_tame measurable_const measurable_const
  have h₁ := (h.meas hχ i).mul (h.meas hχ j)
  constructor
  · refine (h₁.mul hF).congr (.of_forall fun z => ?_)
    simp only [Pi.mul_apply,Pi.sub_apply]
    split_ifs <;> simp_all
  · refine (((aestronglyMeasurable_const (b := (1:ℝ))).sub h₁).mul hF).congr (.of_forall fun z => ?_)
    simp only [Pi.mul_apply,Pi.sub_apply]
    split_ifs <;> simp_all

/-- The truncated polynomial part. -/
theorem poly {y : ℝ} (hy : BackSize G v P M 2 (fun z => backRest S (x z) (g z)) y) :
    BackSize G v P M 2 (fun z => backPoly S H t (x z) (g z))
      (640000*B^7*t^(-15/8:ℝ)*(t^(3/4:ℝ)+y)) := by
  have hp := h.pos
  have hB := h.B0
  have hy₀ := hy.nonneg
  have hu := h.size_drift hy
  have hs := ((hu.abs.scale (by positivity : 0 ≤ 2*B)).add h.W (by norm_num) (h.size_N hu)).scale
    (by positivity : 0 ≤ 2000*B^4*t^(1/8:ℝ))
  refine BackSize.weaken (hs.dominated h.W (fun i => ?_) fun z i => ?_) ?_
  · unfold backPoly
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (h.tame_meas (h.pair_meas i j) i j).1.const_mul _
  · refine le_trans ?_ (le_abs_self _)
    unfold backPoly
    rw [h.vol]
    refine h.pair_row (f := backDrift S H (g z)) (F := fun i j =>
      if Tame t (x z i) ∧ Tame t (x z j) then backPair S H (x z) (g z) i j else 0)
      (by positivity) i fun j => ?_
    have hN : 0 ≤ backN S t i j := by have := h.posK i j; unfold backN; positivity
    split_ifs with hT
    · refine (back_pair S H h.time h.one h.lam h.bare h.var (x z) (g z) i j (h.posK i j)).trans ?_
      have h₁ := (back_tame h.time hT.1).1
      have h₂ := (back_tame h.time hT.2).1
      calc
        _ ≤ 1000*B^4*(backN S t i j*((t^(1/8:ℝ)+t^(1/8:ℝ))*
            (|backDrift S H (g z) i| + |backDrift S H (g z) j|))) := by gcongr
        _ = _ := by ring
    · rw [abs_zero]; positivity
  · have e : t^(1/8:ℝ)*t^(-2:ℝ) = t^(-15/8:ℝ) := by rw [← Real.rpow_add hp]; norm_num
    rw [← e]
    exact le_of_eq (by ring)

/-- A bound of order four for H e. -/
theorem size_rest : BackSize G v P M 4 (fun z => Weighted.act G.w H (backRest S (x z) (g z)))
    (42*B^2) := by
  have := h.prob
  have hB := h.B0
  have hp := h.pos
  have hl := h.ell_one
  have hu : BackSize G v P M 4 (fun z => Weighted.act G.w H (g z)) B :=
    .point_one h.W h.one (by norm_num) h.drift_meas h.drift
  have h₁ := h.size_H (.inr rfl) (h.first 4 (.inr rfl))
  have h₂ := h.size_H (.inr rfl) (h.second 4 (.inr rfl))
  have hs := hu.abs.add h.W (by norm_num) (h₁.abs.add h.W (by norm_num) h₂.abs)
  have e (z i) : Weighted.act G.w H (backRest S (x z) (g z)) i = Weighted.act G.w H (g z) i -
      (Weighted.act G.w H (Polynomial.p S (x z)) i + Weighted.act G.w H (Polynomial.r S (x z)) i) := by
    unfold Weighted.act backRest
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine BackSize.weaken (hs.dominated h.W (fun i => ?_) fun z i => ?_) ?_
  · simp only [e]
    exact (hu.meas i).sub ((h₁.meas i).add (h₂.meas i))
  · rw [e]
    refine le_trans ?_ (le_abs_self _)
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  · have a₁ : t^(-2:ℝ)*t^(3/4:ℝ) ≤ 1 := (back_rpow h.time (by norm_num : (-2:ℝ)+3/4 ≤ 0)).trans_eq
      (Real.rpow_zero t)
    have a₂ := log_absorption h.time hB (by norm_num : (1/4:ℝ)+1/8 ≤ 3/4)
    have a₃ := mul_le_mul_of_nonneg_left a₂ (by positivity : 0 ≤ B*t^(-2:ℝ))
    have a₄ := mul_le_mul_of_nonneg_left a₁ (by positivity : 0 ≤ B^2)
    have a₅ : B ≤ B^2 := le_self_pow₀ h.one (by norm_num)
    linarith

/-- Both discarded tails. -/
theorem bad :
    BackSize G v P M 2 (fun z => backBad S H t (x z) (g z))
      ((2184*B^4*backZc m 808 + 64000*B^5*(backZc m 816 + B))*t^(-3:ℝ)) := by
  have := h.prob
  have hp := h.pos
  have hB := h.B0
  have hB' : 0 < B := zero_lt_one.trans_le h.one
  have hZ₁ := zero_lt_one.trans_le (backZc_one m 808)
  have hZ₂ := zero_lt_one.trans_le (backZc_one m 816)
  have hr := h.size_rest
  have hum := h.drift_meas
  have hs₁ := ((h.size_z 202 4 (by norm_num)).mul h.W hZ₁ (by positivity) hr).scale
    (by positivity : 0 ≤ 26*B^2*(t^(1/2:ℝ)*t^(-5:ℝ)))
  have h₁ : BackSize G v P M 2 (fun z i => if Tame t (x z i) then 0 else
      S.deriv₂ i (x z i) * Weighted.act S.w H (backRest S (x z) (g z)) i)
      (26*B^2*(t^(1/2:ℝ)*t^(-5:ℝ))*(backZc m 808*(42*B^2))) := by
    refine hs₁.dominated h.W (fun i => ?_) fun z i => ?_
    · rw [h.vol]
      have hF : Measurable fun y : ℝ => if Tame t y then 0 else S.deriv₂ i y :=
        Measurable.ite measurable_tame measurable_const (by unfold Scale.Graph.deriv₂; fun_prop)
      refine ((h.meas hF i).mul (hr.meas i)).congr (.of_forall fun z => ?_)
      simp only [Pi.mul_apply]
      split_ifs <;> simp
    · rw [h.vol]
      split_ifs with hT
      · rw [abs_zero]; exact abs_nonneg _
      · have hz := zero_le_one.trans (backZ_one h.time (x z i))
        rw [abs_mul,abs_mul (26*B^2*(t^(1/2:ℝ)*t^(-5:ℝ))),abs_mul (backZ t (x z i)^202),
          abs_of_nonneg (by positivity : 0 ≤ 26*B^2*(t^(1/2:ℝ)*t^(-5:ℝ))),
          abs_of_nonneg (pow_nonneg hz 202),← mul_assoc]
        refine mul_le_mul_of_nonneg_right ((h.site i (x z i)).2.1.trans ?_) (abs_nonneg _)
        have h₂ := mul_le_mul_of_nonneg_left (back_wild h.time hT)
          (by positivity : 0 ≤ 26*B^2*t^(1/2:ℝ)*backZ t (x z i)^2)
        rw [mul_one] at h₂
        exact h₂.trans_eq (by ring)
  let f := fun z i => backZ t (x z i)^408 + (Weighted.act G.w H (g z) i)^2
  have hf : BackSize G v P M 2 f (2*(backZc m 816 + B)) := by
    refine (h.size_z 408 2 (by norm_num)).add h.W (by norm_num)
      (.point_one h.W h.one (by norm_num) (fun i => (hum i).pow 2) fun i => ?_)
    have e : (fun z => |Weighted.act G.w H (g z) i^2|^2) = fun z => |Weighted.act G.w H (g z) i|^4 := by
      funext z; rw [abs_pow,← pow_mul]
    rw [e]
    exact h.drift i
  have hs₂ := ((hf.abs.scale (by positivity : 0 ≤ 2*B)).add h.W (by norm_num) (h.size_N hf)).scale
    (by positivity : 0 ≤ 2000*B^4*t^(-5:ℝ))
  have h₂ : BackSize G v P M 2 (fun z i => ∑ j, S.w j *
      if Tame t (x z i) ∧ Tame t (x z j) then 0 else backPair S H (x z) (g z) i j)
      (2000*B^4*t^(-5:ℝ)*(2*(2*B*(2*(backZc m 816 + B)) + 2*B*(2*(backZc m 816 + B))))) := by
    refine hs₂.dominated h.W (fun i => ?_) fun z i => ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (h.tame_meas (h.pair_meas i j) i j).2.const_mul _
    · refine le_trans ?_ (le_abs_self _)
      rw [h.vol]
      refine h.pair_row (f := f z) (F := fun i j =>
        if Tame t (x z i) ∧ Tame t (x z j) then 0 else backPair S H (x z) (g z) i j)
        (by positivity) i fun j => ?_
      have hN : 0 ≤ backN S t i j := by have := h.posK i j; unfold backN; positivity
      have hf₀ (i) : 0 ≤ f z i := add_nonneg
        (pow_nonneg (zero_le_one.trans (backZ_one h.time _)) _) (sq_nonneg _)
      split_ifs with hT
      · rw [abs_zero]; positivity
      · refine (back_pair S H h.time h.one h.lam h.bare h.var (x z) (g z) i j (h.posK i j)).trans ?_
        rw [abs_of_nonneg (hf₀ i),abs_of_nonneg (hf₀ j)]
        have h₃ := back_wild_pair h.time hT (backDrift S H (g z) i) (backDrift S H (g z) j)
        have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hN)
          (by positivity : 0 ≤ 1000*B^4)
        refine h₄.trans (le_of_eq ?_)
        unfold f backDrift
        rw [h.vol]
        ring
  refine (h₁.add h.W (by norm_num) h₂).weaken ?_
  have e₁ : t^(1/2:ℝ)*t^(-5:ℝ) ≤ t^(-3:ℝ) := back_rpow h.time (by norm_num)
  have e₂ : t^(-5:ℝ) ≤ t^(-3:ℝ) := Real.rpow_le_rpow_of_exponent_le h.time (by norm_num)
  have a₁ := mul_le_mul_of_nonneg_left e₁ (by positivity : 0 ≤ 2184*B^4*backZc m 808)
  have a₂ := mul_le_mul_of_nonneg_left e₂ (by positivity : 0 ≤ 64000*B^5*(backZc m 816 + B))
  linarith

end BackAt
end BackEstimate

end Ordered.Profile.Built
end
