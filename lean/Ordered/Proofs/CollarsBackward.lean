-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsDrift

/-!
# From the conditional gradient equation to the scale path estimates

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open scoped InnerProductSpace

/-- With t = 1+s, log(2+s) ≤ 1+log(t). -/
def ell (t : ℝ) := 1 + Real.log t

theorem log_le_ell {t : ℝ} (ht : 1 ≤ t) : Real.log (1+t) ≤ ell t := by
  have hp := zero_lt_one.trans_le ht
  have h := Real.log_le_log (show 0 < 1+t by positivity) (show 1+t ≤ 2*t by linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at h
  unfold ell
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem ell_rate {t : ℝ} (ht : 1 ≤ t) : Rate t (ell t) 9 (1/8) := by
  have h₁ := Real.log_nonneg ht
  have h₂ := Real.log_le_rpow_div (zero_le_one.trans ht) (by norm_num : (0:ℝ)<1/8)
  have h₃ := Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/8)
  unfold ell
  constructor <;> linarith

theorem log_absorption {t d p q : ℝ} (ht : 1 ≤ t) (hd : 0 ≤ d) (h : p+1/8 ≤ q) :
    d*t^p*ell t ≤ (9*d)*t^q := by
  have h₁ : Rate t (d*t^p) d p := ⟨mul_nonneg hd (Real.rpow_nonneg (zero_le_one.trans ht) _),
    le_rfl⟩
  rw [mul_comm 9 d]
  exact ((h₁.mul (ell_rate ht) ht).weaken ht h).bound

/-- The finite-graph polynomial drift split in (cr:back). pr is P''H r,
pe is the truncated P''H e, det is the cube part of R''H g, poly is the
truncated polynomial part, bad contains both discarded tails. -/
structure Hessians (E : Type*) [NormedAddCommGroup E] (d : ℝ) (e : ℝ → E) where
  pr : ℝ → E
  pe : ℝ → E
  det : ℝ → E
  poly : ℝ → E
  bad : ℝ → E
  first : ∀ t, 1 ≤ t → ‖pr t‖ ≤ d*t^(-5/4:ℝ)*ell t
  second : ∀ t, 1 ≤ t → ‖pe t‖ ≤ d*t^(-11/8:ℝ)*‖e t‖
  cube : ∀ t, 1 ≤ t → ‖det t‖ ≤ d*t^(-2:ℝ)*ell t * (t^(3/4:ℝ) + ‖e t‖)
  good : ∀ t, 1 ≤ t → ‖poly t‖ ≤ d*t^(-15/8:ℝ) * (t^(3/4:ℝ) + ‖e t‖)
  tail : ∀ t, 1 ≤ t → ‖bad t‖ ≤ d*t^(-3:ℝ)

namespace Hessians

variable {E : Type*} [NormedAddCommGroup E] {d t : ℝ} {e : ℝ → E} (V : Hessians E d e)

def total (t : ℝ) := V.pr t + V.pe t + V.det t + V.poly t + V.bad t

theorem estimate (hd : 0 ≤ d) (ht : 1 ≤ t) :
    ‖V.total t‖ ≤ 32*d * source t + 32*d * t^(-11/8:ℝ) * ‖e t‖ := by
  have hp := zero_lt_one.trans_le ht
  have h₁ := (V.first t ht).trans
    (log_absorption ht hd (by norm_num : (-5/4:ℝ)+1/8 ≤ -9/8))
  have h₂ := V.second t ht
  have h₃ := (V.cube t ht).trans (mul_le_mul_of_nonneg_right
    (log_absorption ht hd (by norm_num : (-2:ℝ)+1/8 ≤ -15/8)) (by positivity))
  have h₄ := V.good t ht
  have h₅ := (V.tail t ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (-3:ℝ) ≤ -9/8)) hd)
  have h₆ := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (-15/8:ℝ) ≤ -11/8))
    (mul_nonneg hd (norm_nonneg (e t)))
  have he : t^(-15/8:ℝ) * t^(3/4:ℝ) = t^(-9/8:ℝ) := by
    rw [← Real.rpow_add hp]; norm_num
  rw [mul_add, mul_assoc (9*d), he] at h₃
  rw [mul_add, mul_assoc d, he] at h₄
  unfold total source
  refine (norm_add_le _ _).trans ?_
  apply le_trans (add_le_add_left (norm_add_le _ _) _)
  apply le_trans (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _)
  apply le_trans (add_le_add_left (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) _)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,show 0 ≤ d*t^(-9/8:ℝ) by positivity,
    show 0 ≤ d*t^(-11/8:ℝ)*‖e t‖ by positivity]

end Hessians

/-- martingale is the terminal gradient identity. The input ito gives the
conditional expectation of the propagated polynomial gradient after
subtracting its drift. The operator cond is conditional expectation in
the normalized weighted Hilbert space. -/
structure Backward (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℝ) where
  X : ℝ → E
  Y : ℝ → E
  g : ℝ → E
  p : ℝ → E
  r : ℝ → E
  dp : ℝ → E
  dr : ℝ → E
  H : ℝ → E →L[ℝ] E
  J : ℝ → ℝ → ℝ
  cond : ℝ → E →L[ℝ] E
  terminal : E
  V : Hessians E d (fun t => g t - (p t + r t))
  contraction : ∀ t, 1 ≤ t → ‖cond t‖ ≤ 1
  martingale : ∀ t, 1 ≤ t → cond t terminal = g t
  adapted : ∀ t, 1 ≤ t → cond t (p t + r t) = p t + r t
  ito : ∀ t, 1 ≤ t → cond t
    (terminal - (p t + r t) + ∫ s in Ioi t, V.total s) = 0
  sameNoise : ∀ t, 1 ≤ t → X t - Y t = -(∫ s in Ioc 1 t, H s (g s))
  continuous : Continuous V.total
  finite : IntegrableOn V.total (Ioi 1)
  coef : 0 ≤ d
  row : ∀ t, 1 ≤ t → ‖H t‖ ≤ d * t^(-2:ℝ)
  first : ∀ t, 1 ≤ t → ‖p t‖ ≤ d * t^(3/4:ℝ)
  firstDot : ∀ t, 1 ≤ t → ‖dp t‖ ≤ d * t^(3/4:ℝ)
  second : ∀ t, 1 ≤ t → ‖r t‖ ≤ d * t^(1/4:ℝ) * ell t
  secondDot : ∀ t, 1 ≤ t → ‖dr t‖ ≤ d * t^(1/4:ℝ) * ell t
  mixed : ∀ t, 1 ≤ t → J t 1 = ⟪dp t, H t (r t)⟫_ℝ + ⟪dr t, H t (p t)⟫_ℝ
  segment : ∀ t, 1 ≤ t → ContinuousOn (J t) (Icc 0 1)
  gradient : ∀ t, 1 ≤ t → ∀ u ∈ Ioo (0:ℝ) 1, ∃ v,
    HasDerivAt (J t) v u ∧ |v| ≤ d * t^(-5/4:ℝ) * ell t * ‖X t - Y t‖

namespace Backward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℝ} (B : Backward E d)

theorem equation {t : ℝ} (ht : 1 ≤ t) :
    B.g t - (B.p t + B.r t) = -B.cond t (∫ s in Ioi t, B.V.total s) := by
  have he := B.ito t ht
  rw [map_add,map_sub,B.martingale t ht,B.adapted t ht] at he
  exact eq_neg_of_add_eq_zero_left he

theorem conditional_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖B.g t - (B.p t + B.r t)‖ ≤ ∫ s in Ioi t, ‖B.V.total s‖ := by
  rw [B.equation ht,norm_neg]
  refine ((B.cond t).le_opNorm _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (B.contraction _ ht)).trans
    (norm_integral_le_integral_norm _)

def path : ScalePath E (32*d) where
  X := B.X
  Y := B.Y
  p := B.p
  r := B.r
  e t := B.g t - (B.p t + B.r t)
  dp := B.dp
  dr := B.dr
  H := B.H
  J := B.J
  residual t := ‖B.V.total t‖
  nonneg := mul_nonneg (by norm_num) B.coef
  row t ht := (B.row t ht).trans (mul_le_mul_of_nonneg_right (by linarith [B.coef])
    (Real.rpow_nonneg (zero_le_one.trans ht) _))
  first t ht := (B.first t ht).trans (mul_le_mul_of_nonneg_right (by linarith [B.coef])
    (Real.rpow_nonneg (zero_le_one.trans ht) _))
  firstDot t ht := (B.firstDot t ht).trans (mul_le_mul_of_nonneg_right (by linarith [B.coef])
    (Real.rpow_nonneg (zero_le_one.trans ht) _))
  second t ht := (B.second t ht).trans
    ((log_absorption ht B.coef (by norm_num : (1/4:ℝ)+1/8 ≤ 3/8)).trans
      (mul_le_mul_of_nonneg_right (by linarith [B.coef]) (Real.rpow_nonneg (zero_le_one.trans ht) _)))
  secondDot t ht := (B.secondDot t ht).trans
    ((log_absorption ht B.coef (by norm_num : (1/4:ℝ)+1/8 ≤ 3/8)).trans
      (mul_le_mul_of_nonneg_right (by linarith [B.coef]) (Real.rpow_nonneg (zero_le_one.trans ht) _)))
  continuous := B.continuous.norm
  integrable := B.finite.norm
  conditional _ ht := B.conditional_bound ht
  hessians _ ht := B.V.estimate B.coef ht
  sameNoise t ht := by
    rw [B.sameNoise t ht,norm_neg]
    simp only [add_sub_cancel]
    exact norm_integral_le_integral_norm _
  mixed := B.mixed
  segment := B.segment
  gradient t ht u hu := by
    obtain ⟨v,hv,he⟩ := B.gradient t ht u hu
    exact ⟨v,hv,he.trans (mul_le_mul_of_nonneg_right
      ((log_absorption ht B.coef (by norm_num : (-5/4:ℝ)+1/8 ≤ -9/8)).trans
        (mul_le_mul_of_nonneg_right (by linarith [B.coef]) (Real.rpow_nonneg (zero_le_one.trans ht) _)))
      (norm_nonneg _))⟩

end Backward
end Ordered.Collars
