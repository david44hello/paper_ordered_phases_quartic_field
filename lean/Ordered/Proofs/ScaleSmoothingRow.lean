-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionApplication
public import Mathlib.RingTheory.Etale.Weakly

/-! Apply Jensen to a normalized row and Cauchy–Schwarz to the half power. Only the first two row bounds enter. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
namespace Smoothing
variable {s u M p : ℝ} {w f x : I → ℝ} {G : Model I}

theorem cs (hw : ∀ i, 0 < w i) (hp : 2 ≤ p) :
    (∑ i, w i * f i * |x i|^(p/2))^2 ≤
      TruePair.square w f * (Volume.lp w p x)^p := by
  rw [Volume.power hw (by linarith : 0 < p),TruePair.square]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => √(w i) * f i) (fun i => √(w i) * |x i|^(p/2))
  have he (i : I) : √(w i) * f i * (√(w i) * |x i|^(p/2)) = w i * f i * |x i|^(p/2) := by
    rw [mul_mul_mul_comm,← sq,sq_sqrt (hw i).le,mul_assoc]
  have hh (i : I) : (|x i|^(p/2))^2 = |x i|^p := by
    rw [← rpow_mul_natCast (abs_nonneg _)]
    congr 1
    push_cast
    ring
  simpa only [he,mul_pow,sq_sqrt (hw _).le,hh] using h

theorem jensen (hw : ∀ i, 0 < w i) (hf : ∀ i, 0 ≤ f i) (hp : 2 ≤ p)
    (hs : 0 ≤ s) (hr : s * row w f = 1) :
    (s * |smear w f x|)^p ≤ s^2 * (TruePair.square w f * (Volume.lp w p x)^p) := by
  let b (i) := s * (w i * f i)
  have hb (i) : 0 ≤ b i := mul_nonneg hs (mul_nonneg (hw i).le (hf i))
  have he : ∑ i, b i = 1 := by rw [row,Finset.mul_sum] at hr; exact hr
  have h1 : s * |smear w f x| ≤ ∑ i, b i * |x i| := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hs).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (mul_nonneg (hw i).le (hf i)),← mul_assoc]
  have h2 := (convexOn_rpow (show 1 ≤ p/2 by linarith)).map_sum_le
    (fun i _ => hb i) he (p := fun i => |x i|) (fun i _ => abs_nonneg _)
  simp only [smul_eq_mul,b,mul_assoc,← Finset.mul_sum] at h2
  have h3 : (s * |smear w f x|)^(p/2) ≤ s * ∑ i, w i * f i * |x i|^(p/2) := by
    simp only [b,mul_assoc,← Finset.mul_sum] at h1
    simp only [mul_assoc]
    exact (rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ p/2)).trans h2
  have h4 := pow_le_pow_left₀ (rpow_nonneg (by positivity) _) h3 2
  rw [← rpow_mul_natCast (by positivity : 0 ≤ s * |smear w f x|),
    show (p/2) * ((2:ℕ):ℝ) = p by push_cast; ring, mul_pow s] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (cs hw hp) (sq_nonneg _))

def factor (M p : ℝ) := (4*M)^(p⁻¹)

theorem size (b : Path G) (h : b.Regular M) (hs : 1 ≤ s) (hp : 2 ≤ p)
    (x : I → ℝ) (i : I) :
    |TruePair.Block.act G (b.C s) x i| ≤ (factor M p * s^(3/(2*p))) * Volume.lp G.w p x / s := by
  have hs' := zero_lt_one.trans_le hs
  have hm := h.nonneg
  have hp' : 0 < p := by linarith
  have hx := Volume.nonneg G.volume p x
  have hf : 0 ≤ factor M p := by unfold factor; positivity
  have hj := jensen (x := x) G.volume (b.cpos hs i) hp (by positivity) (b.c_row hs i)
  have hk : (1+s)^2 * TruePair.square G.w (b.C s i) ≤ 4*M*s^((3:ℝ)/2) := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+s ≤ 2*s) 2)
      (h.square s hs i) (by unfold TruePair.square; exact Finset.sum_nonneg fun i _ => mul_nonneg (G.volume i).le (sq_nonneg _)) (by positivity)).trans_eq ?_
    rw [sqrt_eq_rpow,show (3:ℝ)/2 = (2:ℕ) - (1:ℝ)/2 by norm_num,
      rpow_sub hs',rpow_natCast]
    ring
  rw [le_div_iff₀' hs']
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : s ≤ 1+s) (abs_nonneg _)) ?_
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp').mp
  refine hj.trans ?_
  rw [← mul_assoc,Real.mul_rpow (by positivity : 0 ≤ factor M p * s^(3/(2*p))) hx,
    Real.mul_rpow hf (by positivity),factor,← rpow_mul (by positivity),
    inv_mul_cancel₀ hp'.ne',rpow_one,← rpow_mul hs'.le,show 3/(2*p)*p = 3/2 by field_simp]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

end Smoothing

end Ordered.ScaleEvolution
end
