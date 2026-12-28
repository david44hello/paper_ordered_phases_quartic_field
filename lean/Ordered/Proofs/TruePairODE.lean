-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairMean
public import Ordered.Proofs.TruePairFKG
public import Ordered.Proofs.TruePairSlope

/-! Interpolate the mean. Integrating the square of the maximum gives
a single smooth upper envelope. Its reciprocal has derivative at least
-1/h. No derivative of a pointwise maximum is used. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Tilt
variable {I : Type} [Fintype I] {H A h : ℝ}

theorem envelope (m v : I → ℝ → ℝ)
    (hd : ∀ i t, HasDerivAt (m i) (v i t) t)
    (ha : 0 ≤ A) (hh : 0 < h) (hH : 0 < H) (hsmall : A*H/h ≤ 1/2)
    (hp : ∀ i t, 0 ≤ m i t) (hzero : ∀ i, m i 0 ≤ H)
    (hv : ∀ i t U, (∀ j, m j t ≤ U) → v i t ≤ U^2/h) (i : I) :
    m i A ≤ 2*H := by
  have hne : (Finset.univ : Finset I).Nonempty := ⟨i,Finset.mem_univ i⟩
  let f := fun t => Finset.univ.sup' hne (fun j => m j t)
  have hf : Continuous f :=
    Continuous.finset_sup'_apply hne (fun j _ => continuous_iff_continuousAt.mpr
      fun t => (hd j t).continuousAt)
  have hle (j t) : m j t ≤ f t := Finset.le_sup' (fun k => m k t) (Finset.mem_univ j)
  let v₀ := fun t => (f t)^2 / h
  have hc : Continuous v₀ := (hf.pow 2).div_const _
  let K := fun t => H + ∫ u in (0:ℝ)..t, v₀ u
  have hK (t : ℝ) : HasDerivAt K (v₀ t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add H
  have he : K 0 = H := by simp [K]
  have hup (t) (ht : t ∈ Icc (0:ℝ) A) : f t ≤ K t := by
    apply Finset.sup'_le hne
    intro j _
    have hs (x) := (hK x).sub (hd j x)
    have hdiff : MonotoneOn (K - m j) (Icc 0 A) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hs x).continuousAt.continuousWithinAt)
        (fun x _ => (hs x).differentiableAt.differentiableWithinAt) ?_
      intro x _
      rw [(hs x).deriv]
      exact sub_nonneg.mpr (hv j x _ (fun j => hle j x))
    have hu := hdiff (left_mem_Icc.mpr ha) ht ht.1
    rw [Pi.sub_apply,Pi.sub_apply,he] at hu
    linarith [hzero j]
  have hk (t : ℝ) (ht : t ∈ Icc (0:ℝ) A) : 0 < K t := by
    exact add_pos_of_pos_of_nonneg hH (intervalIntegral.integral_nonneg ht.1
      (fun _ _ => div_nonneg (sq_nonneg _) hh.le))
  let L := fun t => (K t)⁻¹ + t/h
  have hL (t) (ht : t ∈ Icc (0:ℝ) A) :
      HasDerivAt L (-v₀ t / K t ^ 2 + 1/h) t :=
    ((hK t).inv (hk t ht).ne').add ((hasDerivAt_id' t).div_const h)
  have hmono : MonotoneOn L (Icc 0 A) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hL t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hL t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hL t ht').deriv]
    have hq := pow_le_pow_left₀ ((hp i t).trans (hle i t)) (hup t ht') 2
    have hkt := hk t ht'
    unfold v₀
    field_simp
    linarith
  have hu := hmono (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha
  unfold L at hu
  rw [he,zero_div,add_zero] at hu
  have hka := hk A (right_mem_Icc.mpr ha)
  refine (hle i A).trans ((hup _ (right_mem_Icc.mpr ha)).trans ?_)
  have h1 : (2*H)⁻¹ ≤ (K A)⁻¹ := by
    have h2 : A/h ≤ (2*H)⁻¹ := by
      rw [← one_div]
      field_simp
      field_simp at hsmall
      linarith
    have h3 : H⁻¹ = 2 * (2*H)⁻¹ := by field_simp
    linarith
  exact (inv_le_inv₀ (by positivity) hka).mp h1

end Tilt

namespace Model
open Interpolate
variable {I : Type} [Fintype I] (g : Model I) (r : I → ℝ)
  {H h A : ℝ}

theorem mean_rate (hh : 0 < h) (i : I) (t U : ℝ)
    (hu : ∀ j, g.mean r t h j ≤ U) :
    Tilt.rate g.J r g.l (Field.field g.w h) g.w i t ≤ U^2/h := by
  have hw (k) := (g.volume k).le
  have hp (k) : 0 ≤ Field.field g.w h k := mul_nonneg (hw k) hh.le
  have h0 : 0 ≤ U := (Tilt.mean_nonneg g.J (coeff r g.w t) g.l _ g.bonds g.quartic hp i).trans
    (hu i)
  have hrow : row g.w (g.cov r t h i) ≤ g.mean r t h i / h :=
    Field.susceptibility g.J (coeff r g.w t) g.l g.w g.bonds g.quartic hw hh i
  have hx : row g.w (g.cov r t h i) * U ≤ U^2 / h :=
    (mul_le_mul_of_nonneg_right
      (hrow.trans (div_le_div_of_nonneg_right (hu i) hh.le)) h0).trans_eq (by ring)
  refine le_trans ?_ hx
  rw [row,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have he := Tilt.skew g.J (coeff r g.w t) g.l _ g.bonds g.quartic hp i j
  have hh' : 0 ≤ g.cov r t h i j := g.cov_nonneg _ _ hh.le i j
  refine (mul_le_mul_of_nonneg_left he (div_nonneg (hw j) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  change g.w j / 2 * (2 * g.cov r t h i j * g.mean r t h j) ≤ _
  exact (le_of_eq (by ring : g.w j / 2 * (2 * g.cov r t h i j * g.mean r t h j) =
    g.w j * g.cov r t h i j * g.mean r t h j)).trans
    (mul_le_mul_of_nonneg_left (hu j) (mul_nonneg (hw j) hh'))

theorem magnetization (ha : 0 ≤ A) (hh : 0 < h) (hH : 0 < H)
    (hsmall : A*H/h ≤ 1/2) (hzero : ∀ j, g.mean r 0 h j ≤ H) (i : I) :
    |g.mean r A h i| ≤ 2*H := by
  have hp (j t) : 0 ≤ g.mean r t h j :=
    Tilt.mean_nonneg g.J (coeff r g.w t) g.l (Field.field g.w h) g.bonds g.quartic
      (fun k => mul_nonneg (g.volume k).le hh.le) j
  rw [abs_of_nonneg (hp i A)]
  exact Tilt.envelope (fun j t => g.mean r t h j)
    (fun j => Tilt.rate g.J r g.l (Field.field g.w h) g.w j)
    (fun j => Tilt.mean_deriv _ _ _ _ _ g.quartic j) ha hh hH hsmall hp hzero
    (g.mean_rate r hh) i

end Model
end Ordered.TruePair
end
