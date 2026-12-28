-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeCovariance

/-! Section 22, sewing, one channel. The line and the loop covariance on
half a period have the same two interpolation coefficients and the same
bridge covariance. Across the halves the loop correlates only through the
values at the two ends. -/
@[expose] public section
noncomputable section
open Real
namespace Ordered.RingLoop.Cut

/-- Weights of the values at 0 and h in the regression at time t. -/
def left (w h t : ℝ) := sinh (w*(h-t)) / sinh (w*h)
def right (w h t : ℝ) := sinh (w*t) / sinh (w*h)

/-- Standardized covariances at distance u, on the line and on the loop of length 2h. -/
def line (w u : ℝ) := exp (-u*w)
def ring (w h u : ℝ) := cosh (w*(h-u)) / sinh (w*h)

theorem addition (a t s : ℝ) :
    sinh (a-t) * cosh s + sinh t * cosh (a-s) = sinh a * cosh (t-s) := by
  rw [sinh_sub,cosh_sub,cosh_sub]
  ring1

theorem scaled (w a t s : ℝ) :
    sinh (w*(a-t)) * cosh (w*s) + sinh (w*t) * cosh (w*(a-s)) =
      sinh (w*a) * cosh (w*(t-s)) := by
  simpa only [mul_sub] using addition (w*a) (w*t) (w*s)

theorem cosh_swap (w t s : ℝ) : cosh (w*(t-s)) = cosh (w*(s-t)) := by
  rw [← cosh_neg]
  congr 1
  ring1

private theorem quot_one {S A B C D E : ℝ} (hS : S ≠ 0) (he : A*C + B*D = S*E) :
    E = A/S*C + B/S*D := by
  field_simp
  linear_combination -he

private theorem quot_all {S A B C D E : ℝ} (hS : S ≠ 0) (he : A*C + B*D = S*E) :
    E/S = A/S*(C/S) + B/S*(D/S) := by
  field_simp
  linear_combination -he

variable {w h : ℝ}

theorem sinh_ne (hw : 0 < w) (hh : 0 < h) : sinh (w*h) ≠ 0 :=
  (sinh_pos_iff.mpr (mul_pos hw hh)).ne'

theorem line_eq (w u : ℝ) : line w u = cosh (w*u) - sinh (w*u) := by
  rw [cosh_sub_sinh,line]
  congr 1
  ring1

theorem line_left (hw : 0 < w) (hh : 0 < h) (t : ℝ) :
    line w t = left w h t * line w 0 + right w h t * line w h := by
  apply quot_one (sinh_ne hw hh)
  simp only [line_eq,mul_zero,cosh_zero,sinh_zero,sub_zero,mul_sub w h t,sinh_sub]
  ring1

theorem line_right (hw : 0 < w) (hh : 0 < h) (t : ℝ) :
    line w (h-t) = left w h t * line w h + right w h t * line w 0 := by
  apply quot_one (sinh_ne hw hh)
  simp only [line_eq,mul_zero,cosh_zero,sinh_zero,sub_zero,mul_sub w h t,sinh_sub,cosh_sub]
  linear_combination -sinh (w*t) * cosh_sq (w*h)

theorem ring_left (hw : 0 < w) (hh : 0 < h) (t : ℝ) :
    ring w h t = left w h t * ring w h 0 + right w h t * ring w h h := by
  apply quot_all (sinh_ne hw hh)
  rw [cosh_swap w h t,sub_zero]
  exact scaled w h t h

theorem ring_right (hw : 0 < w) (hh : 0 < h) (t : ℝ) :
    ring w h (h-t) = left w h t * ring w h h + right w h t * ring w h 0 := by
  apply quot_all (sinh_ne hw hh)
  have he := scaled w h t 0
  simp only [sub_zero] at he
  simpa only [sub_sub_cancel,sub_self,sub_zero] using he

theorem ring_sub (hw : 0 < w) (hh : 0 < h) (u : ℝ) :
    ring w h u = line w u + line w h / sinh (w*h) * cosh (w*u) := by
  have h₀ := sinh_ne hw hh
  simp only [ring,line_eq,mul_sub,cosh_sub]
  field_simp
  ring1

/-- The bridge covariance does not see whether the time axis is closed. -/
theorem bridge_same (hw : 0 < w) (hh : 0 < h) (t s : ℝ) :
    ring w h |t-s| - left w h t * ring w h s - right w h t * ring w h (h-s) =
      line w |t-s| - left w h t * line w s - right w h t * line w (h-s) := by
  have he : cosh (w*(t-s)) = left w h t * cosh (w*s) + right w h t * cosh (w*(h-s)) :=
    quot_one (sinh_ne hw hh) (scaled w h t s)
  have ha : cosh (w*|t-s|) = cosh (w*(t-s)) := by
    rw [← cosh_abs (w*(t-s)),abs_mul,abs_of_pos hw]
  rw [ring_sub hw hh |t-s|,ring_sub hw hh s,ring_sub hw hh (h-s),ha]
  linear_combination line w h / sinh (w*h) * he

/-- The outward value at t and the reversed return value at s. -/
theorem across (hw : 0 < w) (hh : 0 < h) (t s : ℝ) :
    ring w h (2*h-t-s) = left w h t * ring w h s + right w h t * ring w h (h-s) := by
  apply quot_all (sinh_ne hw hh)
  have he := scaled w h t (h-s)
  rwa [show h-(2*h-t-s) = t-(h-s) by ring1]

theorem ring_period (w h u : ℝ) : ring w h (2*h-u) = ring w h u := by
  rw [ring,ring,← cosh_neg]
  congr 2
  ring1

/-- The covariance in the law of the oscillators, after standardization. -/
theorem ring_loop {b : ℝ} (hw : 0 < w) (hb : 0 < b) (u : ℝ) :
    2*w*Longitude.loop w (2*w) (1*b) u = ring w (b/2) u := by
  have hn : 1 - exp (-(b*w)) ≠ 0 := by
    have := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hb hw))
    linarith
  have hs : sinh (w*(b/2)) = exp (w*(b/2)) * (1-exp (-(b*w))) / 2 := by
    rw [sinh_eq,mul_sub,← exp_add,mul_one]
    congr 3
    ring1
  have hc : cosh (w*(b/2-u)) =
      exp (w*(b/2)) * (exp (-(w*u)) + exp (-(w*(b-u)))) / 2 := by
    rw [cosh_eq,mul_add,← exp_add,← exp_add]
    congr 3 <;> ring1
  have he := (exp_pos (w*(b/2))).ne'
  rw [ring,hs,hc,Longitude.loop,one_mul]
  field_simp

end Ordered.RingLoop.Cut
end
