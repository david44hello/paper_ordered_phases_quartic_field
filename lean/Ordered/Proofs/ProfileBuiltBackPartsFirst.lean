-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBackPartsSite

/-! The common hypotheses at one time and the first three parts: P''H r, the tame part of P''H e and the cube. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical InnerProductSpace
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section BackEstimate
variable {k : ℕ}

/-- Everything used at one time, with a single constant B. -/
structure BackAt (G : Collars.Grid (Fin k)) (v : Fin k → ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ) (S : Scale.Graph (Fin k)) (H : Fin k → Fin k → ℝ) (t B : ℝ)
    (m : ℕ → ℝ) (x g : Ω → Fin k → ℝ) : Prop where
  W : BackWeights G v M
  prob : IsProbabilityMeasure P
  time : 1 ≤ t
  one : 1 ≤ B
  vol : S.w = G.w
  lam : ∀ i, |S.lam i| ≤ B
  bare : ∀ i, |S.b i| ≤ B
  var : ∀ i, |S.D i| ≤ B * t^(1/2:ℝ)
  posK : ∀ i j, 0 ≤ S.K i j
  row : ∀ i, ∑ j, G.w j * S.K i j ≤ B * t^(-1:ℝ)
  col : ∀ i, ∑ j, G.w j * S.K i j * v j ≤ B * t^(-1:ℝ) * v i
  row₂ : ∀ i, ∑ j, G.w j * S.K i j^2 ≤ B * t^(-1/2:ℝ)
  col₂ : ∀ i, ∑ j, G.w j * S.K i j^2 * v j ≤ B * t^(-1/2:ℝ) * v i
  posH : ∀ i j, 0 ≤ H i j
  symH : ∀ i j, H j i = H i j
  rowH : ∀ i, ∑ j, G.w j * H i j ≤ B * t^(-2:ℝ)
  colH : ∀ i, ∑ j, G.w j * H i j * v j ≤ B * t^(-2:ℝ) * v i
  cube : ∀ i, (∀ j, S.K i j^3 ≤ S.C i j^3) ∧ ∑ j, G.w j * (S.C i j^3 - S.K i j^3) ≤ B * ell t
  increment : ∀ f : Fin k → ℝ, Weighted.energy G.w v (fun i => ∑ j, G.w j * S.K i j^3 *
      |Weighted.act G.w H f i - Weighted.act G.w H f j|) ≤ B * t^(-4:ℝ) * Weighted.energy G.w v f
  xm : ∀ i, AEStronglyMeasurable (fun z => x z i) P
  gm : ∀ i, AEStronglyMeasurable (fun z => g z i) P
  moments : ∀ (n : ℕ) i, Integrable (fun z => |x z i|^n) P ∧ ∫ z, |x z i|^n ∂P ≤ m n * t^((n:ℝ)/4)
  drift : ∀ i, Integrable (fun z => |Weighted.act G.w H (g z) i|^4) P ∧
    ∫ z, |Weighted.act G.w H (g z) i|^4 ∂P ≤ B
  first : ∀ q, q = 2 ∨ q = 4 → BackSize G v P M q (fun z => Polynomial.p S (x z)) (B*t^(3/4:ℝ))
  second : ∀ q, q = 2 ∨ q = 4 →
    BackSize G v P M q (fun z => Polynomial.r S (x z)) (B*t^(1/4:ℝ)*ell t)

namespace BackAt
variable {G : Collars.Grid (Fin k)} {v : Fin k → ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℝ} {S : Scale.Graph (Fin k)} {H : Fin k → Fin k → ℝ} {t B : ℝ}
    {m : ℕ → ℝ} {x g : Ω → Fin k → ℝ} (h : BackAt G v P M S H t B m x g)
include h

theorem pos : 0 < t := zero_lt_one.trans_le h.time
theorem B0 : 0 ≤ B := zero_le_one.trans h.one
theorem ell_one : 1 ≤ ell t := by unfold ell; linarith [Real.log_nonneg h.time]

theorem site (i : Fin k) (y : ℝ) :
    |S.deriv₁ i y| ≤ 18*B^2*t^(3/4:ℝ)*backZ t y^3 ∧
    |S.deriv₂ i y| ≤ 26*B^2*t^(1/2:ℝ)*backZ t y^2 ∧
    |Polynomial.third S i y| ≤ 24*B*t^(1/4:ℝ)*backZ t y :=
  back_site S h.time h.one i (h.lam i) (h.bare i) (h.var i) y

theorem meas {F : ℝ → ℝ} (hF : Measurable F) (i : Fin k) :
    AEStronglyMeasurable (fun z => F (x z i)) P :=
  (hF.comp_aemeasurable (h.xm i).aemeasurable).aestronglyMeasurable

omit h in
theorem measurable_tame : MeasurableSet {y : ℝ | Tame t y} := by
  unfold Tame
  exact measurableSet_le (by fun_prop) measurable_const

/-- Moments of the field in natural units. -/
theorem size_z (n q : ℕ) (hq : q ≠ 0) :
    BackSize G v P M q (fun z i => backZ t (x z i)^n) (backZc m (n*q)) := by
  have := h.prob
  have hp := h.pos
  let N := n*q
  let s := t^(-1/4:ℝ)
  have hs : 0 ≤ s := Real.rpow_nonneg hp.le _
  have hm (i) : AEStronglyMeasurable (fun z => backZ t (x z i)^n) P := by
    have hF : Measurable fun y : ℝ => backZ t y^n := by unfold backZ; fun_prop
    exact h.meas hF i
  refine .point_one h.W (backZc_one _ _) hq hm fun i => ?_
  obtain ⟨hi,hb⟩ := h.moments N i
  have hle (z) : |backZ t (x z i)^n|^q ≤ 2^N*(1+|x z i|^N*s^N) := by
    have h₀ : 0 ≤ |x z i| * s := mul_nonneg (abs_nonneg _) hs
    have h₁ : 1 + |x z i| * s ≤ 2*max 1 (|x z i| * s) := by
      linarith [le_max_left 1 (|x z i| * s),le_max_right 1 (|x z i| * s)]
    rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans (backZ_one h.time _)) _),← pow_mul]
    refine (pow_le_pow_left₀ (add_nonneg zero_le_one h₀) h₁ N).trans ?_
    rw [mul_pow,← mul_pow (|x z i|)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases max_choice 1 (|x z i| * s) with e | e <;> rw [e]
    · rw [one_pow]; exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left zero_le_one
  have hI : Integrable (fun z => 2^N*(1+|x z i|^N*s^N)) P :=
    ((integrable_const 1).add (hi.mul_const _)).const_mul _
  refine ⟨hI.mono' ((hm i).norm.pow q) (.of_forall fun z => ?_),?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact hle z
  · refine (integral_mono_of_nonneg (.of_forall fun z => pow_nonneg (abs_nonneg _) _) hI
      (.of_forall hle)).trans ?_
    rw [integral_const_mul,integral_add (integrable_const 1) (hi.mul_const _),integral_mul_const]
    simp only [integral_const,probReal_univ,one_smul]
    have e : t^((N:ℝ)/4)*s^N = 1 := by
      rw [← Real.rpow_natCast s,← Real.rpow_mul hp.le,← Real.rpow_add hp,
        show (N:ℝ)/4 + -1/4*(N:ℝ) = 0 by ring,Real.rpow_zero]
    have h₂ : (∫ z, |x z i|^N ∂P)*s^N ≤ |m N| := by
      refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hs N)).trans ?_
      rw [mul_assoc,e,mul_one]
      exact le_abs_self _
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^N)
    change _ ≤ 1+2^N*(1+|m N|)
    linarith

/-- The kernel H on fields of order two and four. -/
theorem size_H {q : ℕ} (hq : q = 2 ∨ q = 4) {f : Ω → Fin k → ℝ} {b : ℝ} (hf : BackSize G v P M q f b) :
    BackSize G v P M q (fun z => Weighted.act G.w H (f z)) (B*t^(-2:ℝ)*b) :=
  hf.act h.W h.posH h.symH (mul_nonneg h.B0 (Real.rpow_nonneg h.pos.le _)) h.rowH h.colH hq

theorem size_N {f : Ω → Fin k → ℝ} {b : ℝ} (hf : BackSize G v P M 2 f b) :
    BackSize G v P M 2 (fun z i => ∑ j, G.w j * backN S t i j * |f z j|) (2*B*b) := by
  have hp := h.pos
  have e₁ : t*t^(-1:ℝ) = 1 := by rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hp.ne'
  have e₂ : t^(1/2:ℝ)*t^(-1/2:ℝ) = 1 := by rw [← Real.rpow_add hp]; norm_num
  refine hf.kernel h.W (fun i j => ?_) (fun i j => ?_) (by linarith [h.one]) (fun i => ?_)
    (fun i => ?_) (.inl rfl)
  · have := h.posK i j
    unfold backN
    positivity
  · unfold backN; rw [S.symK i j]
  · calc
      _ = t*(∑ j, G.w j * S.K i j) + t^(1/2:ℝ)*(∑ j, G.w j * S.K i j^2) := by
        unfold backN
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ t*(B*t^(-1:ℝ)) + t^(1/2:ℝ)*(B*t^(-1/2:ℝ)) := add_le_add
        (mul_le_mul_of_nonneg_left (h.row i) hp.le)
        (mul_le_mul_of_nonneg_left (h.row₂ i) (by positivity))
      _ = _ := by linear_combination B*e₁ + B*e₂
  · calc
      _ = t*(∑ j, G.w j * S.K i j * v j) + t^(1/2:ℝ)*(∑ j, G.w j * S.K i j^2 * v j) := by
        unfold backN
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ t*(B*t^(-1:ℝ)*v i) + t^(1/2:ℝ)*(B*t^(-1/2:ℝ)*v i) := add_le_add
        (mul_le_mul_of_nonneg_left (h.col i) hp.le)
        (mul_le_mul_of_nonneg_left (h.col₂ i) (by positivity))
      _ = _ := by linear_combination B*v i*e₁ + B*v i*e₂

theorem row_N (i : Fin k) : ∑ j, G.w j * backN S t i j ≤ 2*B := by
  have hp := h.pos
  have e₁ : t*t^(-1:ℝ) = 1 := by rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hp.ne'
  have e₂ : t^(1/2:ℝ)*t^(-1/2:ℝ) = 1 := by rw [← Real.rpow_add hp]; norm_num
  calc
      _ = t*(∑ j, G.w j * S.K i j) + t^(1/2:ℝ)*(∑ j, G.w j * S.K i j^2) := by
        unfold backN
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ t*(B*t^(-1:ℝ)) + t^(1/2:ℝ)*(B*t^(-1/2:ℝ)) := add_le_add
        (mul_le_mul_of_nonneg_left (h.row i) hp.le)
        (mul_le_mul_of_nonneg_left (h.row₂ i) (by positivity))
      _ = _ := by linear_combination B*e₁ + B*e₂

theorem drift_meas (i : Fin k) : AEStronglyMeasurable (fun z => Weighted.act G.w H (g z) i) P :=
  Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h.gm j).const_mul _

/-- P''H r. -/
theorem pr : BackSize G v P M 2 (fun z => backPr S H (x z))
    (26*B^4*backZc m 8*t^(-5/4:ℝ)*ell t) := by
  have hp := h.pos
  have hB := h.B0
  have hl := h.ell_one
  have hz := h.size_z 2 4 (by norm_num)
  have hr := h.size_H (.inr rfl) (h.second 4 (.inr rfl))
  have hZ := zero_lt_one.trans_le (backZc_one m 8)
  have hB' : 0 < B := zero_lt_one.trans_le h.one
  have hs := (hz.mul h.W hZ (by positivity) hr).scale (by positivity : 0 ≤ 26*B^2*t^(1/2:ℝ))
  refine BackSize.weaken (hs.dominated h.W (fun i => ?_) fun z i => ?_) ?_
  · unfold backPr
    rw [h.vol]
    have hF : Measurable fun y : ℝ => S.deriv₂ i y := by unfold Scale.Graph.deriv₂; fun_prop
    exact (h.meas hF i).mul (hr.meas i)
  · unfold backPr
    rw [h.vol,abs_mul,abs_mul (26*B^2*t^(1/2:ℝ)),abs_mul (backZ t (x z i)^2),
      abs_of_nonneg (by positivity : 0 ≤ 26*B^2*t^(1/2:ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ backZ t (x z i)^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.site i (x z i)).2.1 (abs_nonneg _)
  · have e : t^(1/2:ℝ)*t^(-2:ℝ)*t^(1/4:ℝ) = t^(-5/4:ℝ) := by
      rw [← Real.rpow_add hp,← Real.rpow_add hp]; norm_num
    exact le_of_eq (by linear_combination 26*B^4*backZc m 8*ell t*e)

/-- The full gradient from its remainder. -/
theorem size_g {y : ℝ} (hy : BackSize G v P M 2 (fun z => backRest S (x z) (g z)) y) :
    BackSize G v P M 2 g (40*B*(t^(3/4:ℝ)+y)) := by
  have hB := h.B0
  have h₁ := hy.add h.W (by norm_num) ((h.first 2 (.inl rfl)).add h.W (by norm_num) (h.second 2 (.inl rfl)))
  have h₂ := log_absorption h.time hB (by norm_num : (1/4:ℝ)+1/8 ≤ 3/4)
  have e : (fun z i => backRest S (x z) (g z) i +
      (Polynomial.p S (x z) i + Polynomial.r S (x z) i)) = g := by
    funext z i; unfold backRest; ring
  rw [e] at h₁
  refine h₁.weaken ?_
  have h₃ : y ≤ B*y := le_mul_of_one_le_left hy.nonneg h.one
  have h₄ : 0 ≤ B*t^(3/4:ℝ) := mul_nonneg hB (Real.rpow_nonneg h.pos.le _)
  linarith [hy.nonneg]

theorem size_drift {y : ℝ} (hy : BackSize G v P M 2 (fun z => backRest S (x z) (g z)) y) :
    BackSize G v P M 2 (fun z => backDrift S H (g z)) (40*B^2*(t^(-2:ℝ)*(t^(3/4:ℝ)+y))) := by
  have h₁ := h.size_H (.inl rfl) (h.size_g hy)
  unfold backDrift
  rw [h.vol]
  exact h₁.weaken (le_of_eq (by ring))

/-- The truncated P''H e. -/
theorem pe {y : ℝ} (hy : BackSize G v P M 2 (fun z => backRest S (x z) (g z)) y) :
    BackSize G v P M 2 (fun z => backPe S H t (x z) (g z)) (26*B^3*t^(-11/8:ℝ)*y) := by
  have hp := h.pos
  have hB := h.B0
  have hr := h.size_H (.inl rfl) hy
  have hs := hr.scale (by positivity : 0 ≤ 26*B^2*(t^(1/2:ℝ)*t^(1/20:ℝ)))
  refine BackSize.weaken (hs.dominated h.W (fun i => ?_) fun z i => ?_) ?_
  · unfold backPe
    rw [h.vol]
    have hF : Measurable fun y : ℝ => if Tame t y then S.deriv₂ i y else 0 :=
      Measurable.ite measurable_tame (by unfold Scale.Graph.deriv₂; fun_prop) measurable_const
    refine ((h.meas hF i).mul (hr.meas i)).congr (.of_forall fun z => ?_)
    simp only [Pi.mul_apply]
    split_ifs <;> simp
  · unfold backPe
    rw [h.vol]
    split_ifs with hT
    · rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 26*B^2*(t^(1/2:ℝ)*t^(1/20:ℝ)))]
      refine mul_le_mul_of_nonneg_right ((h.site i (x z i)).2.1.trans ?_) (abs_nonneg _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (back_tame h.time hT).2 (by positivity)
    · rw [abs_zero]; exact abs_nonneg _
  · have e : t^(1/2:ℝ)*t^(1/20:ℝ)*t^(-2:ℝ) ≤ t^(-11/8:ℝ) := by
      rw [← Real.rpow_add hp]; exact back_rpow h.time (by norm_num)
    have := mul_le_mul_of_nonneg_left e (mul_nonneg (by positivity : 0 ≤ 26*B^3) hy.nonneg)
    linarith

/-- The deterministic part: the cube difference and the increment. -/
theorem det {y : ℝ} (hy : BackSize G v P M 2 (fun z => backRest S (x z) (g z)) y) :
    BackSize G v P M 2 (fun z => backDet S H (g z)) (15360*B^5*t^(-2:ℝ)*ell t*(t^(3/4:ℝ)+y)) := by
  have hp := h.pos
  have hB := h.B0
  have hl := h.ell_one
  have hy₀ := hy.nonneg
  have hg := h.size_g hy
  have hu := h.size_drift hy
  let I := fun z i => ∑ j, G.w j * S.K i j^3 * |backDrift S H (g z) i - backDrift S H (g z) j|
  have hI : BackSize G v P M 2 I (B*t^(-2:ℝ)*(40*B*(t^(3/4:ℝ)+y))) := by
    refine .transfer h.W (mul_nonneg (by positivity) hg.nonneg) (fun i => ?_)
      (hg.total.1.const_mul (B*t^(-4:ℝ))) (fun z => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        ((hu.meas i).sub (hu.meas j)).norm.const_mul _
    · have h₁ := h.increment (g z)
      unfold Weighted.energy at h₁
      unfold I backDrift
      rw [h.vol]
      simpa only [sq_abs] using h₁
    · rw [integral_const_mul]
      have h₁ := mul_le_mul_of_nonneg_left hg.total.2 (by positivity : 0 ≤ B*t^(-4:ℝ))
      have e : t^(-2:ℝ)*t^(-2:ℝ) = t^(-4:ℝ) := by rw [← Real.rpow_add hp]; norm_num
      calc
        _ ≤ B*t^(-4:ℝ)*(40*B*(t^(3/4:ℝ)+y))^2 := by linarith
        _ ≤ B^2*t^(-4:ℝ)*(40*B*(t^(3/4:ℝ)+y))^2 := by
          gcongr
          exact le_self_pow₀ h.one (by norm_num)
        _ = _ := by rw [← e]; ring
  have hs := ((hu.abs.scale (by positivity : 0 ≤ B*ell t)).add h.W (by norm_num) hI).scale
    (by positivity : 0 ≤ 96*B^2)
  refine BackSize.weaken (hs.dominated h.W (fun i => ?_) fun z i => ?_) ?_
  · unfold backDet Polynomial.cube
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      ((((hu.meas i).const_mul _).add (((hu.meas i).sub (hu.meas j)).const_mul _)).const_mul _).const_mul _
  · refine le_trans ?_ (le_abs_self _)
    unfold backDet I
    rw [h.vol]
    let u := backDrift S H (g z)
    have hw (j) := (h.W.volume j).le
    have hc := h.cube i
    calc
      _ ≤ ∑ j, 96*B^2*(G.w j*(S.C i j^3-S.K i j^3)*|u i| + G.w j*S.K i j^3*|u i-u j|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        have h₁ : |S.lam i*S.lam j| ≤ B^2 := by
          rw [abs_mul,sq]; exact mul_le_mul (h.lam i) (h.lam j) (abs_nonneg _) hB
        have h₂ : |Polynomial.cube S i j (u i) (u j)| ≤
            (S.C i j^3-S.K i j^3)*|u i| + S.K i j^3*|u i-u j| := by
          unfold Polynomial.cube
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hc.1 j)),
            abs_of_nonneg (pow_nonneg (h.posK i j) 3)]
        rw [show G.w j*(96*S.lam i*S.lam j*Polynomial.cube S i j (backDrift S H (g z) i)
            (backDrift S H (g z) j)) = 96*G.w j*((S.lam i*S.lam j)*Polynomial.cube S i j (u i) (u j)) by ring,
          abs_mul,abs_mul (S.lam i*S.lam j),abs_of_nonneg (by linarith [hw j] : 0 ≤ 96*G.w j)]
        have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (abs_nonneg _) (sq_nonneg B))
          (by linarith [hw j] : 0 ≤ 96*G.w j)
        linarith
      _ = 96*B^2*((∑ j, G.w j*(S.C i j^3-S.K i j^3))*|u i| + ∑ j, G.w j*S.K i j^3*|u i-u j|) := by
        rw [Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
        exact mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _)
  · have h₁ : 0 ≤ t^(-2:ℝ)*(t^(3/4:ℝ)+y) := by positivity
    have h₂ : B^4*(t^(-2:ℝ)*(t^(3/4:ℝ)+y)) ≤ B^5*(ell t*(t^(-2:ℝ)*(t^(3/4:ℝ)+y))) :=
      mul_le_mul (pow_le_pow_right₀ h.one (by norm_num)) (le_mul_of_one_le_left h₁ hl) h₁ (by positivity)
    have h₃ : 0 ≤ B^5*(ell t*(t^(-2:ℝ)*(t^(3/4:ℝ)+y))) := by positivity
    linarith

end BackAt
end BackEstimate

end Ordered.Profile.Built
end
