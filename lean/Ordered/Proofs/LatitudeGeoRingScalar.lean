-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LongitudeCovariance
public import Ordered.Proofs.CylinderCharacterLine
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The scalar line function at positive time distance. It is a Lipschitz function of 1/ω², also its square root is, and the lattice function converges to it uniformly in the frequency with any needed weight. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Ordered.Charts.RingScalar
open Longitude Singular

/-- Comparison with 1/u² by the ratio of the derivatives. -/
theorem compare {g d : ℝ → ℝ} {L : ℝ} (hg : ∀ u, 1 ≤ u → HasDerivAt g (-(d u)) u)
    (hd : ∀ u, 1 ≤ u → 0 ≤ d u ∧ d u * u^3 ≤ 2*L) {u w : ℝ} (hu : 1 ≤ u) (hw : 1 ≤ w) :
    |g u - g w| ≤ L * |1/u^2 - 1/w^2| := by
  wlog h : u ≤ w generalizing u w
  · rw [abs_sub_comm,abs_sub_comm (1/u^2)]
    exact this hw hu (le_of_not_ge h)
  have hc : ContinuousOn g (Ici 1) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have h1 : AntitoneOn g (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) hc
      (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hg x (interior_subset hx)).deriv]
    exact neg_nonpos.mpr (hd x (interior_subset hx)).1
  have hq (x : ℝ) (hx : 1 ≤ x) : HasDerivAt (fun x => g x - L*(1/x^2)) (-(d x) + L*(2/x^3)) x := by
    have h0 : x ≠ 0 := by linarith
    have := (hg x hx).sub ((((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 h0))).const_mul L)
    simp only [one_div]
    refine this.congr_deriv ?_
    field_simp
    push_cast
    ring
  have h2 : MonotoneOn (fun x => g x - L*(1/x^2)) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx => (hq x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hq x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : 1 ≤ x := interior_subset hx
    rw [(hq x hx').deriv]
    have h3 := (hd x hx').2
    have hp : 0 < x^3 := by positivity
    have : d x ≤ 2*L/x^3 := (le_div_iff₀ hp).mpr h3
    linarith [show L*(2/x^3) = 2*L/x^3 by ring]
  have h3 := h1 hu hw h
  have h4 := h2 hu hw h
  dsimp only at h4
  have h5 : 1/w^2 ≤ 1/u^2 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by linarith) h 2)
  rw [abs_of_nonneg (sub_nonneg.mpr h3),abs_of_nonneg (sub_nonneg.mpr h5)]
  linarith

def cap (t : ℝ) := 48*(t+1)/t^3

theorem cube_exp {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) : u^3 * exp (-(u*t/2)) ≤ 48/t^3 := by
  have h := pow_div_factorial_le_exp (u*t/2) (by positivity) 3
  rw [exp_neg,mul_inv_le_iff₀ (exp_pos _),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  norm_num [Nat.factorial] at h
  linarith [show (u*t/2)^3/6*48 = u^3*t^3 by ring]

def root (t w : ℝ) := exp (-(w*t/2)) / √(2*w)

theorem root_sq {t w : ℝ} (ht : 0 < t) (hw : 0 < w) : root t w ^ 2 = lineGreenKernel w t := by
  rw [root,div_pow,sq_sqrt (by positivity),lineGreenKernel,abs_of_pos ht,← exp_natCast_mul]
  congr 2
  push_cast
  ring

theorem root_pos {t w : ℝ} (hw : 0 < w) : 0 < root t w := div_pos (exp_pos _) (sqrt_pos.mpr (by positivity))

theorem root_le {t w : ℝ} (hw : 1 ≤ w) : root t w ≤ exp (-(w*t/2)) :=
  div_le_self (exp_pos _).le (one_le_sqrt.mpr (by linarith))

theorem root_cube {t w : ℝ} (ht : 0 < t) (hw : 1 ≤ w) : root t w * w^3 ≤ 48/t^3 :=
  (mul_le_mul_of_nonneg_right (root_le hw) (by positivity)).trans
    ((mul_comm _ _).trans_le (cube_exp ht (by linarith)))

theorem green_le_root {t w : ℝ} (ht : 0 < t) (hw : 1 ≤ w) : lineGreenKernel w t ≤ root t w := by
  rw [← root_sq ht (by linarith),sq]
  refine mul_le_of_le_one_left (root_pos (by linarith)).le ((root_le hw).trans ?_)
  exact exp_le_one_iff.mpr (by nlinarith)

theorem green_pos (t : ℝ) {w : ℝ} (hw : 0 < w) : 0 < lineGreenKernel w t :=
  div_pos (exp_pos _) (by positivity)

theorem green_cube {t w : ℝ} (ht : 0 < t) (hw : 1 ≤ w) : lineGreenKernel w t * w^3 ≤ 48/t^3 :=
  (mul_le_mul_of_nonneg_right (green_le_root ht hw) (by positivity)).trans (root_cube ht hw)

theorem cap_le {t : ℝ} (ht : 0 < t) : 48/t^3 ≤ cap t := by
  unfold cap
  gcongr
  linarith

theorem cap_pos {t : ℝ} (ht : 0 < t) : 0 < cap t := by unfold cap; positivity

theorem root_deriv {t u : ℝ} (hu : 1 ≤ u) :
    HasDerivAt (root t) (-(root t u * (t/2 + 1/(2*u)))) u := by
  have h0 : 0 < u := by linarith
  have h1 : HasDerivAt (fun w => exp (-(w*t/2))) (exp (-(u*t/2)) * (-(t/2))) u := by
    have := (((hasDerivAt_id' u).mul_const t).div_const 2).neg.exp
    simpa using this
  have h2 : HasDerivAt (fun w => √(2*w)) (2/(2*√(2*u))) u := by
    simpa using ((hasDerivAt_id' u).const_mul 2).sqrt (by positivity)
  have hs : 0 < √(2*u) := sqrt_pos.mpr (by positivity)
  refine (h1.div h2 hs.ne').congr_deriv ?_
  have hq : √(2*u)^2 = 2*u := sq_sqrt (by positivity)
  unfold root
  field_simp
  rw [show u*2 = 2*u by ring,hq]
  ring

theorem root_compare {t u w : ℝ} (ht : 0 < t) (hu : 1 ≤ u) (hw : 1 ≤ w) :
    |root t u - root t w| ≤ cap t * |1/u^2 - 1/w^2| := by
  refine compare (fun x hx => root_deriv hx) (fun x hx => ?_) hu hw
  have hp := (root_pos (t := t) (show 0 < x by linarith)).le
  have h1 : 1/(2*x) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 0 ≤ 1/(2*x) := by positivity
  refine ⟨by positivity,?_⟩
  have h3 := mul_le_mul (root_cube ht hx) (show t/2+1/(2*x) ≤ (t+1)/2 by linarith)
    (by positivity) (by positivity)
  have hc := cap_pos ht
  calc
    _ = root t x * x^3 * (t/2+1/(2*x)) := by ring
    _ ≤ 48/t^3 * ((t+1)/2) := h3
    _ = cap t / 2 := by unfold cap; ring
    _ ≤ _ := by linarith

theorem green_deriv {t u : ℝ} (ht : 0 < t) (hu : 1 ≤ u) :
    HasDerivAt (fun w => lineGreenKernel w t) (-(lineGreenKernel u t * (t+1/u))) u := by
  have h0 : 0 < u := by linarith
  have h1 : HasDerivAt (fun w => exp (-w*|t|)) (exp (-u*|t|) * (-|t|)) u := by
    have := ((hasDerivAt_id' u).neg.mul_const |t|).exp
    simpa using this
  have h2 : HasDerivAt (fun w : ℝ => 2*w) 2 u := by simpa using (hasDerivAt_id' u).const_mul 2
  refine (h1.div h2 (by positivity)).congr_deriv ?_
  unfold lineGreenKernel
  rw [abs_of_pos ht]
  field_simp
  ring

theorem green_compare {t u w : ℝ} (ht : 0 < t) (hu : 1 ≤ u) (hw : 1 ≤ w) :
    |lineGreenKernel u t - lineGreenKernel w t| ≤ cap t * |1/u^2 - 1/w^2| := by
  refine compare (g := fun w => lineGreenKernel w t) (fun x hx => green_deriv ht hx)
    (fun x hx => ?_) hu hw
  have hp := (green_pos t (show 0 < x by linarith)).le
  have h1 : 1/x ≤ 1 := (div_le_one (by linarith)).mpr hx
  have h2 : 0 ≤ 1/x := by positivity
  refine ⟨by positivity,?_⟩
  have h3 := mul_le_mul (green_cube ht hx) (show t+1/x ≤ t+1 by linarith)
    (by positivity) (by positivity)
  have hc := cap_pos ht
  calc
    _ = lineGreenKernel x t * x^3 * (t+1/x) := by ring
    _ ≤ 48/t^3 * (t+1) := h3
    _ = cap t := by unfold cap; ring
    _ ≤ _ := by linarith

/-- Both functions are at most the cap times 1/w². -/
theorem weight_bound {g : ℝ} {t w : ℝ} (ht : 0 < t) (hw : 1 ≤ w) (h0 : 0 ≤ g)
    (h : g*w^3 ≤ 48/t^3) : |g| ≤ cap t * |1/w^2| := by
  rw [abs_of_nonneg h0,abs_of_nonneg (by positivity),mul_one_div,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (h.trans (cap_le ht))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by norm_num)) h0

theorem exp_power {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ (4/x)^4 ∨ x = 0 := by
  rcases hx.eq_or_lt with h | h
  · exact Or.inr h.symm
  left
  have h1 : x/4 ≤ exp (x/4) := by linarith [add_one_le_exp (x/4)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  rw [← exp_natCast_mul] at h2
  rw [exp_neg,show (4/x)^4 = ((x/4)^4)⁻¹ by rw [← inv_pow,inv_div]]
  refine inv_anti₀ (by positivity) (h2.trans_eq ?_)
  congr 1
  push_cast
  ring

theorem green_decay {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    w^4 * lineGreenKernel w t ≤ 128/(t^4*w) := by
  have h := (exp_power (mul_nonneg hw.le ht.le)).resolve_right (by positivity)
  rw [lineGreenKernel,abs_of_pos ht,show -w*t = -(w*t) by ring]
  calc
    _ ≤ w^4 * ((4/(w*t))^4/(2*w)) := by gcongr
    _ = _ := by field_simp; norm_num

/-- Uniform in the lattice spacing e as long as it is small compared with t. -/
theorem line_decay {e t w : ℝ} (he : 0 < e) (hw : 0 < w) (ht : 2*e ≤ t) :
    w^4 * line e w t ≤ 128/(t^4*w) := by
  have ht0 : 0 < t := by linarith
  let x := e*w/2
  have hx : 0 < x := by unfold x; positivity
  have h1 : log (1+x) ≤ arsinh x := by
    rw [arsinh]
    refine log_le_log (by positivity) ?_
    have : 1 ≤ √(1+x^2) := one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
    linarith
  let p := t/(2*e)
  have hp : 1 ≤ p := (one_le_div (by positivity)).mpr ht
  have h2 : 1 + p*x ≤ exp (p*arsinh x) := by
    refine (one_add_mul_self_le_rpow_one_add (by linarith) hp).trans ?_
    rw [rpow_def_of_pos (by positivity),mul_comm (log _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h3 : p*x = t*w/4 := by unfold p x; field_simp; norm_num
  rw [h3] at h2
  have h4 : exp (-(eta e w*|t|)) ≤ (4/(w*t))^4 := by
    have he' : eta e w*|t| = 4*(p*arsinh x) := by
      rw [abs_of_pos ht0]; unfold eta step p x; field_simp; norm_num
    have h5 := pow_le_pow_left₀ (by positivity) (le_trans (by linarith : t*w/4 ≤ 1+t*w/4) h2) 4
    rw [← exp_natCast_mul] at h5
    rw [he',exp_neg,show (4/(w*t))^4 = ((t*w/4)^4)⁻¹ by rw [← inv_pow,inv_div,mul_comm t]]
    exact inv_anti₀ (by positivity) (h5.trans_eq (by norm_num))
  unfold line profile
  calc
    _ ≤ w^4 * ((4/(w*t))^4/(2*w)) := by
      have := amplitude_le e hw.le
      gcongr
    _ = _ := by field_simp; norm_num

theorem line_nonneg {e w : ℝ} (hw : 0 < w) (t : ℝ) : 0 ≤ line e w t :=
  div_nonneg (exp_pos _).le (amplitude_pos e hw).le

/-- The lattice function converges with weight w⁴, uniformly in w ≥ 1. -/
theorem line_uniform {e s : ℕ → ℝ} {t : ℝ} (he : ∀ n, 0 < e n) (he' : Tendsto e atTop (𝓝 0))
    (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ w, 1 ≤ w → w^4 * |line (e n) w (s n) - lineGreenKernel w t| ≤ δ := by
  by_contra hcon
  rw [not_eventually] at hcon
  have h1 : ∀ᶠ n in atTop, t/2 < s n := hs.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, e n < t/4 := he'.eventually (gt_mem_nhds (by linarith))
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop (hcon.and_eventually (h1.and h2))
  have hw (k : ℕ) : ∃ w, 1 ≤ w ∧ δ < w^4 * |line (e (φ k)) w (s (φ k)) - lineGreenKernel w t| := by
    have := (hf k).1
    push Not at this
    exact this
  choose w hw1 hwd using hw
  let W := (128/(t/2)^4 + 128/t^4)/δ
  have hb (k) : w k ∈ Icc 1 W := by
    refine ⟨hw1 k,?_⟩
    have hp : 0 < w k := by linarith [hw1 k]
    have hk := (hf k).2
    have h3 := line_decay (he (φ k)) hp (t := s (φ k)) (by linarith)
    have h4 := green_decay ht hp
    have h5 : 128/(s (φ k)^4*w k) ≤ 128/((t/2)^4*w k) := by
      have := hk.1
      gcongr
    have h6 := hwd k
    have h7 : w k^4*|line (e (φ k)) (w k) (s (φ k)) - lineGreenKernel (w k) t| ≤
        w k^4*line (e (φ k)) (w k) (s (φ k)) + w k^4*lineGreenKernel (w k) t := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq ?_) (by positivity)
      rw [abs_of_nonneg (line_nonneg hp _),abs_of_pos (green_pos t hp)]
    have h8 : δ < (128/(t/2)^4 + 128/t^4)/w k := by
      refine h6.trans_le (h7.trans ((add_le_add (h3.trans h5) h4).trans_eq ?_))
      field_simp
    rw [lt_div_iff₀ hp] at h8
    exact (le_div_iff₀ hδ).mpr (by linarith)
  obtain ⟨v,hv,ψ,hψ,hl⟩ := isCompact_Icc.tendsto_subseq hb
  have hv0 : 0 < v := by linarith [hv.1]
  have ha : Tendsto (fun k => φ (ψ k)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have he2 := he'.comp ha
  have hs2 := hs.comp ha
  have hη := tendsto_eta he2 hl (fun _ => he _) (fun k => show 0 ≤ w (ψ k) by linarith [hw1 (ψ k)])
  have hA : Tendsto (fun k => amplitude (e (φ (ψ k))) (w (ψ k))) atTop (𝓝 (2*v)) := by
    have h := (hl.const_mul 2).mul ((((he2.mul hl).div_const 2).pow 2).const_add 1).sqrt
    simpa [amplitude] using h
  have hL : Tendsto (fun k => line (e (φ (ψ k))) (w (ψ k)) (s (φ (ψ k)))) atTop
      (𝓝 (lineGreenKernel v t)) := by
    have h := ((hη.mul hs2.abs).neg.rexp).div hA (by positivity)
    rw [lineGreenKernel,neg_mul]
    exact h.congr fun k => rfl
  have hG : Tendsto (fun k => lineGreenKernel (w (ψ k)) t) atTop (𝓝 (lineGreenKernel v t)) := by
    have h := ((hl.neg.mul_const |t|).rexp).div (hl.const_mul 2) (by positivity)
    exact h
  have hz := (hl.pow 4).mul (hL.sub hG).abs
  rw [sub_self,abs_zero,mul_zero] at hz
  obtain ⟨k,hk⟩ := (hz.eventually (gt_mem_nhds hδ)).exists
  exact absurd (hwd (ψ k)) (not_lt.mpr hk.le)

end Ordered.Charts.RingScalar
end
