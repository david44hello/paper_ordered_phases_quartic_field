-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Loss
public import Ordered.Proofs.Optimize
public import Ordered.Proofs.Dyadic
public import Ordered.Model
public import QuarticField.Consistency

/-! The two different families of exterior sigma fields in Section 25.
Within a partition the center is fixed. The budget across scales always
uses the origin, even when the center of the partition moves. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology

namespace Ordered

variable {P : State} {F : Field → ℝ} {r R H : ℝ}

theorem SmoothLocal.measurable (hf : SmoothLocal P r F) : Measurable F := by
  obtain ⟨u, _, hu⟩ := hf.1
  exact hu.mono (regionSigma_le _) le_rfl

theorem SmoothLocal.memLp (hf : SmoothLocal P r F) : MemLp F 2 P.toMeasure := by
  obtain ⟨M,hM⟩ := hf.2.1
  exact MemLp.of_bound hf.measurable.aestronglyMeasurable M
    (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hM X)

abbrev outside (H : ℝ) (U : Set Space) := regionSigma (exterior U ∩ B H)

theorem outside_mono {U V : Set Space} (h : U ⊆ V) : outside H V ≤ outside H U :=
  regionSigma_mono fun _ hX => ⟨compl_subset_compl.mpr (closure_mono h) hX.1, hX.2⟩

def J (P : State) (F : Field → ℝ) (H u : ℝ) := Loss.energy P.toMeasure F (outside H (B u))
def drop (P : State) (F : Field → ℝ) (H R : ℝ) := J P F H R - J P F H (4*R)

theorem J_bounds (hf : MemLp F 2 P.toMeasure) (H u : ℝ) :
    0 ≤ J P F H u ∧ J P F H u ≤ variance P F :=
  ⟨Loss.energy_nonneg _ _ _, Loss.energy_le _ _ hf (regionSigma_le _)⟩

theorem drop_nonneg (hf : MemLp F 2 P.toMeasure) (hR : 0 < R) :
    0 ≤ drop P F H R := by
  apply sub_nonneg.mpr
  exact Loss.energy_mono P.toMeasure F hf (regionSigma_le _)
    (outside_mono (preimage_mono (Metric.ball_subset_ball (by linarith : R ≤ 4*R))))

theorem angle_nonneg (n : ℕ) : 0 ≤ angle n :=
  div_nonneg width_pos.le (Nat.cast_nonneg _)

theorem angle_tendsto : Tendsto angle atTop (𝓝 0) :=
  (tendsto_const_nhds (x := width)).div_atTop tendsto_natCast_atTop_atTop

def sphereRadius (R : ℝ) (n j : ℕ) := 2*R * Real.exp ((j : ℝ) * angle n)

theorem radius_zero (R : ℝ) (n : ℕ) : sphereRadius R n 0 = 2*R := by
  simp [sphereRadius]

theorem radius_final (R : ℝ) {n : ℕ} (hn : 0 < n) : sphereRadius R n n = 3*R := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [sphereRadius, angle, mul_div_cancel₀ _ hn'.ne', width, Real.exp_log (by norm_num)]
  ring

theorem radius_mono (hR : 0 < R) (n : ℕ) : Monotone (sphereRadius R n) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hij) (angle_nonneg _))) (by positivity)

abbrev ringExterior (H R : ℝ) (c : E) (n j : ℕ) :=
  outside H (ball c (sphereRadius R n j))

def prediction (P : State) (F : Field → ℝ) (H R : ℝ) (c : E) (n j : ℕ) : Field → ℝ :=
  P.toMeasure[F | ringExterior H R c n j]

def losses (P : State) (F : Field → ℝ) (H R : ℝ) (c : E) (n : ℕ) :=
  ∑ j ∈ Finset.range n, ∫ X,
    (prediction P F H R c n (j+1) X - prediction P F H R c n j X)^2 ∂P.toMeasure

theorem losses_le (hf : MemLp F 2 P.toMeasure) (hR : 0 < R) {c : E} (hc : ‖c‖ ≤ R)
    {n : ℕ} (hn : 0 < n) : losses P F H R c n ≤ drop P F H R := by
  apply Loss.telescope P.toMeasure F hf (ringExterior H R c n) n (regionSigma_le _)
  · apply outside_mono
    apply preimage_mono
    apply Metric.ball_subset_ball'
    rw [radius_zero, dist_zero_left]
    linarith
  · apply outside_mono
    apply preimage_mono
    apply Metric.ball_subset_ball'
    rw [radius_final R hn, dist_zero_right]
    linarith
  · intro j _
    exact outside_mono (preimage_mono (Metric.ball_subset_ball (radius_mono hR n (Nat.le_succ j))))

/-- Abstract the rotation step only. A term is the signed sine expectation on
one slab. Its error constant can depend on the observable, t and the radius. -/
def SignedExpansion (P : State) (F : Field → ℝ) (H R : ℝ) (c : E) (L C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∃ s : ℕ → ℝ,
    (∀ j < n, |s j - (t*L) * angle n| ≤ K * (angle n)^2) ∧
    ∑ j ∈ Finset.range n, |s j| ≤ C * (R^2 + t^2 * losses P F H R c n)

theorem angular_limit {L C : ℝ} {c : E} (hf : MemLp F 2 P.toMeasure) (hR : 0 < R)
    (hc : ‖c‖ ≤ R) (hC : 0 < C) (h : SignedExpansion P F H R c L C) (t : ℝ) (ht : 0 < t) :
    |t * L| * width ≤ C * (R^2 + t^2 * drop P F H R) := by
  obtain ⟨K, hk⟩ := h t ht
  apply sum_linear_limit (K := K)
  filter_upwards [hk, eventually_gt_atTop 0] with n hs hn
  obtain ⟨s, he, hb⟩ := hs
  exact ⟨s,he,hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (losses_le hf hR hc hn) (sq_nonneg _))) hC.le)⟩

def Scales (p : Parameters) (K : Specification) (C r₀ : ℝ) : Prop :=
  ∀ H P, Interior p K H P → ∀ r, r₀ ≤ r → 64*r ≤ H →
  ∀ v : E, ‖v‖ = 1 → ∀ F, SmoothLocal P r F →
  ∀ R : ℝ, (∃ k : ℤ, R = 2^k) → 2*r ≤ R → 8*R ≤ H →
  ∃ (c : E) (L : ℝ), ‖c‖ ≤ R ∧
    SignedExpansion P F H R c (L - R*mean P (dTest F v)) C ∧
    SignedExpansion P F H R (-c) (L + R*mean P (dTest F v)) C

theorem gradient_of_scales {p : Parameters} {K : Specification} {C r₀ : ℝ}
    (hc : 0 < C) (hr₀ : 1 ≤ r₀) (h : Scales p K C r₀) :
    Gradient p K (5 * (2*C/width)^2) r₀ := by
  intro H P hp r hr hH v hv F hf
  have hr' : 0 < r := by linarith
  have hm := hf.memLp
  refine Dyadic.sq_le_of_dyadic_drop (J := J P F H)
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _) hr' hH (J_bounds hm H) ?_
  intro R hd hrR hRH
  have hR : 0 < R := by linarith
  obtain ⟨c,L,hs,h₁,h₂⟩ := h H P hp r hr hH v hv F hf R hd hrR hRH
  exact subtract_optimize (L := L) hR hc (drop_nonneg hm hR)
    (angular_limit hm hR hs hc h₁) (angular_limit hm hR (by rwa [norm_neg]) hc h₂)

end Ordered
end
