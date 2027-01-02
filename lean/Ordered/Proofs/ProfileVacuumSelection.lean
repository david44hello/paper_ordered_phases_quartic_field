-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CollarsChart

/-! Section 23. Select the frozen test before refining its auxiliary grid.
The two scalar rows are stationary on each grid. Even if their coefficients
are unbounded, they cannot depress every test by a fixed positive amount.
This version of the averaging argument needs no limit of either row. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace Ordered.Profile.Vacuum
open Pressure Collars

variable {R : ℝ} {f : ℝ → ℝ}

/-- The rising half alone tests every constant in the full range. -/
theorem strict (hr : 0 < R) (hf : ContinuousOn f (Icc 1 5))
    (hn : ∀ x ∈ Icc (1:ℝ) 5, f x ≤ 0) (ha : 0 ≤ avg R f) :
    ∀ x ∈ Icc (1:ℝ) 5, f x = 0 := by
  intro x hx
  refine (hn x hx).antisymm ?_
  by_contra! h
  have hL := halfTime_pos hr
  have he : rise R (R * log x) = x := by
    rw [rise,mul_div_cancel_left₀ _ hr.ne',exp_log (zero_lt_one.trans_le hx.1)]
  have ht : R * log x ∈ Icc 0 (halfTime R) :=
    ⟨mul_nonneg hr.le (log_nonneg hx.1),
      mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans_le hx.1) hx.2) hr.le⟩
  have hc : ContinuousOn (fun s => f (rise R s)) (Icc 0 (halfTime R)) :=
    hf.comp (show Continuous (rise R) by unfold rise; fun_prop).continuousOn
      (fun _ t => rise_mem hr t)
  have hp := intervalIntegral.integral_pos hL hc.neg
    (fun t h' => neg_nonneg.mpr (hn _ (rise_mem hr (Ioc_subset_Icc_self h'))))
    ⟨_,ht,by simp only [Pi.neg_apply,he,neg_pos]; exact h⟩
  simp only [Pi.neg_apply] at hp
  rw [intervalIntegral.integral_neg] at hp
  rw [avg_rise hr hf] at ha
  exact (div_neg_of_neg_of_pos (by linarith) hL).not_ge ha

theorem obstruction (hr : 0 < R) (hf : ContinuousOn f (Icc 1 5))
    (ha : 0 < avg R f) {c a b : ℝ} (hc : 0 ≤ c) (hu : c + |a| + |b| = 1)
    (hn : ∀ x ∈ Icc (1:ℝ) 5, c * f x + contrast R (fun y => a*y^2 + b*y^3) x ≤ 0) :
    False := by
  let q := fun y : ℝ => a*y^2 + b*y^3
  have hq : ContinuousOn q (Icc 1 5) := by unfold q; fun_prop
  have hcf : ContinuousOn (fun x => c*f x) (Icc 1 5) := continuousOn_const.mul hf
  have hg : ContinuousOn (fun x => c*f x + contrast R q x) (Icc 1 5) := hcf.add (contrast_cont R hq)
  have he : avg R (fun x => c * f x + contrast R q x) = c * avg R f := by
    rw [avg_add hr hcf (contrast_cont R hq),avg_smul,avg_contrast hr hq,add_zero]
  have h₀ := avg_mono hr hg (continuousOn_const (c := (0:ℝ))) hn
  rw [he,avg_const hr] at h₀
  have hz : c = 0 := hc.antisymm' (nonpos_of_mul_nonpos_left h₀ ha)
  have hw := strict hr hg hn (by rw [he]; exact mul_nonneg hc ha.le)
  have eq (x : ℝ) (hx : x ∈ Icc (1:ℝ) 5) : q x = q 1 := by
    have h₁ := hw 1 (by norm_num)
    have h₂ := hw x hx
    simp only [hz,zero_mul,zero_add,contrast] at h₁ h₂
    apply mul_left_cancel₀ (period_pos hr).ne'
    unfold period
    linarith only [h₁,h₂]
  have h₂ := eq 2 (by norm_num)
  have h₃ := eq 3 (by norm_num)
  unfold q at h₂ h₃
  have h1 : a = 0 := by linarith
  have h2 : b = 0 := by linarith
  simp [hz,h1,h2] at hu

/-- A common positive factor normalizes both row coefficients and the
logarithm. The limiting factor of the logarithm is allowed to vanish. -/
theorem normalize (A B : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (s : ℕ → ℝ) (c a b : ℝ), StrictMono φ ∧
      (∀ i, 0 < s i) ∧ 0 ≤ c ∧ c + |a| + |b| = 1 ∧
      Tendsto s atTop (𝓝 c) ∧ Tendsto (fun i => s i * A (φ i)) atTop (𝓝 a) ∧
      Tendsto (fun i => s i * B (φ i)) atTop (𝓝 b) := by
  let r := fun i => (1 + |A i| + |B i|)⁻¹
  have hp (i) : 0 < r i := by unfold r; positivity
  let z := fun i => (r i,r i*A i,r i*B i)
  have eq (i) : r i + |r i*A i| + |r i*B i| = 1 := by
    rw [abs_mul,abs_mul,abs_of_pos (hp i)]
    exact (show _ = r i * (1 + |A i| + |B i|) by ring).trans (inv_mul_cancel₀ (by positivity))
  have hz (i) : z i ∈ Icc (0:ℝ) 1 ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) := by
    have h := hp i
    have h₁ := abs_nonneg (r i*A i)
    have h₂ := abs_nonneg (r i*B i)
    exact ⟨⟨h.le,by linarith [eq i]⟩,abs_le.mp (by linarith [eq i]),
      abs_le.mp (by linarith [eq i])⟩
  obtain ⟨⟨c,a,b⟩,hc,φ,hφ,ht⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq hz
  refine ⟨φ,r ∘ φ,c,a,b,hφ,fun i => hp _,hc.1.1,?_,ht.fst_nhds,ht.snd_nhds.fst_nhds,ht.snd_nhds.snd_nhds⟩
  exact tendsto_nhds_unique ((ht.fst_nhds.add ht.snd_nhds.fst_nhds.abs).add ht.snd_nhds.snd_nhds.abs)
    (tendsto_const_nhds.congr fun i => (eq (φ i)).symm)

def integralPower (R : ℝ) (k : ℕ) := ∫ t in 0..period R, profile R t ^ k

theorem expand (R : ℝ) (a b x : ℝ) :
    contrast R (fun y => a*y^2 + b*y^3) x =
      a * (period R*x^2 - integralPower R 2) +
      b * (period R*x^3 - integralPower R 3) := by
  have h (d : ℝ) (k : ℕ) : IntervalIntegrable (fun t => d * profile R t ^ k) volume
      0 (period R) := (continuous_const.mul ((continuous_profile R).pow k)).intervalIntegrable _ _
  unfold contrast integralPower
  rw [show 2*halfTime R = period R from rfl,intervalIntegral.integral_add (h a 2) (h b 3),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

theorem select (hr : 0 < R) (hf : ContinuousOn f (Icc 1 5)) (ha : 0 < avg R f)
    (F : ℕ → ℝ → ℝ) (A B U V : ℕ → ℝ)
    (hF : ∀ x ∈ Icc (1:ℝ) 5, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hU : Tendsto U atTop (𝓝 (integralPower R 2)))
    (hV : Tendsto V atTop (𝓝 (integralPower R 3))) :
    ∃ x ∈ Icc (1:ℝ) 5, ∃ᶠ j in atTop,
      0 < F j x + (A j * (period R*x^2 - U j) + B j * (period R*x^3 - V j)) := by
  obtain ⟨φ,s,c,a,b,hφ,hs,hc,hu,hs',hA,hB⟩ := normalize A B
  by_contra hn
  apply obstruction hr hf ha hc hu
  intro x hx
  rw [expand R]
  have ho := not_frequently.mp (show ¬ ∃ᶠ j in atTop,
      0 < F j x + (A j * (period R*x^2 - U j) + B j * (period R*x^3 - V j))
    from fun h => hn ⟨x,hx,h⟩)
  have hi := hφ.tendsto_atTop
  apply le_of_tendsto ((hs'.mul ((hF x hx).comp hi)).add
    ((hA.mul ((hU.comp hi).const_sub _)).add (hB.mul ((hV.comp hi).const_sub _))))
  filter_upwards [hi.eventually ho] with j hj
  simp only [Function.comp_apply]
  convert mul_nonpos_of_nonneg_of_nonpos (hs j).le (le_of_not_gt hj) using 1
  ring

end Ordered.Profile.Vacuum
end
