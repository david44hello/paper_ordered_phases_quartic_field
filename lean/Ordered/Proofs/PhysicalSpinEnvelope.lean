-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinFlow

/-! Keep the sharper reciprocal bound from the integrated mean
inequality. A second integrating factor controls the squared covariance
row using exactly the volume-independent thermal constants. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
namespace Flow

variable {A H h B k : ℝ}

/-- The proof of TruePair.Tilt.envelope up to the last scalar estimate. -/
theorem envelope {I : Type} [Fintype I] (m v : I → ℝ → ℝ)
    (hd : ∀ i t, HasDerivAt (m i) (v i t) t)
    (ha : 0 ≤ A) (hh : 0 < h) (hH : 0 < H) (hsmall : A*H/h ≤ 1/2)
    (hp : ∀ i t, 0 ≤ m i t) (hzero : ∀ i, m i 0 ≤ H)
    (hv : ∀ i t U, (∀ j, m j t ≤ U) → v i t ≤ U^2/h) (i : I) :
    m i A ≤ H / (1 - A*(H/h)) := by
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

  have hd' : 0 < 1-A*(H/h) := by rw [← mul_div_assoc]; linarith
  apply (le_div_iff₀ hd').mpr
  field_simp at hu ⊢
  linarith

lemma mean_start (hk : 0 < k) (A : ℝ) :
    let h := lowMassField k A
    ∃ H : ℝ, 0 < H ∧ H^3 = h/(2*k) ∧ A*H/h ≤ 1/2 := by
  let h := lowMassField k A
  have hp : 0 < h := field_positive _ _
  have hh : 1 ≤ h := le_max_left _ _
  have hs : 4*A^3 ≤ h^2 * k :=
    ((div_le_iff₀ hk).mp (le_max_right 1 (4*A^3/k))).trans
      (mul_le_mul_of_nonneg_right (by change h ≤ h^2; nlinarith) hk.le)
  let H := (h/(2*k)) ^ ((1:ℝ)/3)
  have hH : 0 < H := Real.rpow_pos_of_pos (by positivity) _
  have he : H^3 = h/(2*k) := by
    unfold H
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ h/(2*k))]
    norm_num
  refine ⟨H,hH,he,?_⟩
  apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
  change (A*H/h)^3 ≤ (1/2:ℝ)^3
  rw [div_pow,mul_pow,he]
  field_simp
  linarith

lemma scalar (ha : 0 ≤ A) (hp : 0 < H) (hh : 0 < h) (hB : 0 ≤ B)
    (hs : A*H/h ≤ 1/2)
    {F F' E E' : ℝ → ℝ} (hF : ∀ s, HasDerivAt F (F' s) s)
    (hE : ∀ s, HasDerivAt E (E' s) s) (hzero : F 0 ≤ B)
    (hg : ∀ s ∈ Icc 0 A, let W := 1-s*(H/h)
      F' s ≤ 2*((H/h)/W)*F s + 4*(H/W)^2*((H/h)/W)^2 ∧
      E' s ≤ F s + 2*(H/W)^2*((H/h)/W)) :
    E A - E 0 ≤ 2*A*(B + 8*(H/h)*H^2) := by
  let c := H/h
  have hc : 0 < c := by unfold c; positivity
  let W := fun s => 1-s*c
  have hW (s) (ht : s ∈ Icc 0 A) : 1/2 ≤ W s := by
    have h₀ : A*c ≤ 1/2 := by unfold c; rwa [← mul_div_assoc]
    unfold W
    linarith [mul_le_mul_of_nonneg_right ht.2 hc.le]
  have hw (s) (ht : s ∈ Icc 0 A) : 0 < W s := by linarith [hW s ht]
  have hd (s) : HasDerivAt W (-c) s := by
    simpa using! ((hasDerivAt_id' s).mul_const c).const_sub 1
  let f := fun s => W s^2 * F s - 4*H^2*c / W s
  have hf (s) (ht : s ∈ Icc 0 A) :
      HasDerivAt f (2 * W s * (-c) * F s + W s^2 * F' s -
        4*H^2*c*c / W s^2) s := by
    convert! (((hd s).pow 2).mul (hF s)).sub
      ((hasDerivAt_const s (4*H^2*c)).div (hd s) (hw s ht).ne') using 1
    simp
  have hmono : AntitoneOn f (Icc 0 A) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hf t ht').deriv]
    have hu : F' t ≤ 2*(c/W t)*F t + 4*(H/W t)^2*(c/W t)^2 := (hg t ht').1
    have hwt := hw t ht'
    field_simp at hu ⊢
    linarith
  have hrow (s) (ht : s ∈ Icc 0 A) :
      W s^2 * F s ≤ B + 4*H^2*c := by
    have h := hmono (left_mem_Icc.mpr ha) ht ht.1
    have h₂ : 4*H^2*c/W s ≤ 8*H^2*c := by
      rw [div_le_iff₀ (hw s ht)]
      linarith only [mul_le_mul_of_nonneg_left (hW s ht)
        (by positivity : 0 ≤ 8*H^2*c)]
    unfold f at h
    rw [show W 0 = 1 by simp [W]] at h
    linarith only [h,h₂,hzero]
  let D := B + 8*c*H^2
  have hD : 0 ≤ D := by unfold D; positivity
  let G := fun t => D * (t / W t) - E t
  have hG (s) (ht : s ∈ Icc 0 A) : HasDerivAt G (D / W s^2 - E' s) s := by
    convert! ((((hasDerivAt_id' s).div (hd s) (hw s ht).ne').const_mul D).sub (hE s)) using 1
    simp only [W]; ring
  have hmon : MonotoneOn G (Icc 0 A) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hG t ht').deriv,sub_nonneg,le_div_iff₀ (pow_pos (hw t ht') 2)]
    have hu : E' t ≤ F t + 2*(H/W t)^2*(c/W t) := (hg t ht').2
    have hwt := hw t ht'
    have he : E' t * W t^2 ≤ W t^2*F t + 2*H^2*c/W t := by
      field_simp at hu ⊢
      linarith
    have hu' : 2*H^2*c/W t ≤ 4*H^2*c := by
      rw [div_le_iff₀ hwt]
      linarith only [mul_le_mul_of_nonneg_left (hW t ht') (by positivity : 0 ≤ 4*H^2*c)]
    unfold D
    linarith only [he,hu',hrow t ht']
  have hbound := hmon (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha
  have hx : A / W A ≤ 2*A := by
    rw [div_le_iff₀ (hw A (right_mem_Icc.mpr ha))]
    linarith only [mul_le_mul_of_nonneg_left (hW A (right_mem_Icc.mpr ha)) ha]
  unfold G at hbound
  rw [zero_div,mul_zero] at hbound
  change E A - E 0 ≤ 2*A*D
  linarith only [hbound,mul_le_mul_of_nonneg_left hx hD]

end Flow
end Ordered.PhysicalSpin
end
