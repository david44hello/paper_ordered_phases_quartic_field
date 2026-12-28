-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Model
public import Ordered.Proofs.SmoothingTests

@[expose] public section
noncomputable section
namespace Ordered.Smoothing

open MeasureTheory QuarticField Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

/-! The three-jet map for affine pullbacks.

Joint smoothness in the point and affine parameter gives uniform control on
compacta for each derivative. A common support then allows the indicator of
one compact set to dominate the L² error after rescaling. -/

open scoped Classical

private theorem continuousAt_L2 {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : MotionCoord → Lp G 2 (volume : Measure Space)}
    {u : MotionCoord → Space → G} {a : MotionCoord} {K : Set Space}
    (hu : Continuous u.uncurry) (hK : IsCompact K)
    (h : ∀ᶠ b in 𝓝 a, (⇑(F b) =ᵐ[volume] u b) ∧ Function.support (u b) ⊆ K) :
    ContinuousAt F a := by
  let w : Lp ℝ 2 (volume : Measure Space) :=
    indicatorConstLp 2 hK.measurableSet hK.measure_lt_top.ne (1 : ℝ)
  have hw : ⇑w =ᵐ[volume] K.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (‖w‖ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ * ‖w‖ < ε := by
    calc
      _ < δ * (‖w‖ + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ _ (by positivity)
  let U := {p : MotionCoord × Space | ‖u p.1 p.2 - u a p.2‖ < δ}
  have ho : IsOpen U := isOpen_lt
    (hu.sub (hu.comp (continuous_const.prodMk continuous_snd))).norm continuous_const
  have hs : ({a} : Set MotionCoord) ×ˢ K ⊆ U := by
    rintro ⟨b, x⟩ ⟨hb, _⟩
    obtain rfl : b = a := hb
    simpa [U] using hd
  obtain ⟨V, W, hv, _, ha, hk, hvw⟩ :=
    generalized_tube_lemma isCompact_singleton hK ho hs
  obtain ⟨he, he'⟩ := h.self_of_nhds
  filter_upwards [hv.mem_nhds (ha (mem_singleton _)), h] with b hb hB
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul ?_) hδ
  filter_upwards [Lp.coeFn_sub (F b) (F a), hw, he, hB.1] with x hdiff hx hx₁ hx₂
  rw [hdiff, Pi.sub_apply, hx₁, hx₂, hx]
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, norm_one, mul_one]
    exact le_of_lt (show (b, x) ∈ U from hvw ⟨hb, hk hxK⟩)
  · have ha' : u a x = 0 := by by_contra hn; exact hxK (he' hn)
    have hb' : u b x = 0 := by by_contra hn; exact hxK (hB.2 hn)
    rw [indicator_of_notMem hxK, ha', hb', sub_self, norm_zero, norm_zero, mul_zero]

private def values (f : Test) (a : MotionCoord) (x : Space) : ℝ :=
  f (coord (a.1 (coord.symm x) + a.2))

private theorem smooth_values (f : Test) :
    ContDiff ℝ ∞ (values f).uncurry := by
  refine (f.contDiff.of_le (by simp)).comp ?_
  exact coord.contDiff.comp
    (show ContDiff ℝ ∞ (fun p : MotionCoord × Space => p.1.1 (coord.symm p.2) + p.1.2)
      by fun_prop)

private theorem smooth_derivatives (f : Test) (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (fun a => iteratedFDeriv ℝ j (values f a))) := by
  induction j with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Space ℝ).symm.contDiff.comp (smooth_values f)
  | succ j ih =>
    let D := fun a => iteratedFDeriv ℝ j (values f a)
    have h : ContDiffOn ℝ (∞ + 1) D.uncurry (univ ×ˢ univ) := by
      simpa using ih.contDiffOn (s := (univ : Set MotionCoord) ×ˢ (univ : Set Space))
    have hd := h.fderiv_right isOpen_univ
    rw [univ_prod_univ, contDiffOn_univ] at hd
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Space) ℝ).symm.contDiff.comp hd

/-- Near any invertible affine map, factor the perturbation through an
affine map near identity, then use the uniform support estimate there. -/
theorem common_support (f : Test) {a : MotionCoord} (ha : a.1.IsInvertible) :
    ∃ K : Set Space, IsCompact K ∧
      ∀ᶠ b in 𝓝 a, b.1.IsInvertible ∧ tsupport (affinePull b f) ⊆ K := by
  obtain ⟨A, hA⟩ := ha
  have hi : a.1.IsInvertible := ⟨A, hA⟩
  let rel := fun b : MotionCoord =>
    (A.symm.toContinuousLinearMap.comp b.1, A.symm (b.2 - a.2))
  have hc : Continuous rel := by unfold rel; fun_prop
  have hrel : rel a = origin := by
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro x
      change A.symm (a.1 x) = x
      rw [← hA]
      exact A.symm_apply_apply x
    · simp [rel, origin]
  have hK : IsCompact (tsupport (affinePull a f)) := (affinePull a f).hasCompactSupport
  obtain ⟨r, hr⟩ := (hK.image coord.symm.continuous).isBounded.subset_ball 0
  have hs : affinePull a f ∈ regionTests (B r) := fun _ hx => hr (mem_image_of_mem _ hx)
  obtain ⟨ρ, hρ, hsafe⟩ := safe_exists r
  refine ⟨coord '' Metric.closedBall (0 : E) (r + 1/2),
    (isCompact_closedBall _ _).image coord.continuous, ?_⟩
  have hm : rel a ∈ Metric.ball origin ρ := by rw [hrel]; exact Metric.mem_ball_self hρ
  filter_upwards [(continuous_fst.tendsto a).eventually hi.eventually_nhds,
    (hc.tendsto a).eventually (Metric.isOpen_ball.eventually_mem hm)] with b hb hb'
  obtain ⟨hi', hsub⟩ := hsafe _ hb'
  have he : affinePull b f = affinePull (rel b) (affinePull a f) := by
    apply TestFunction.ext
    intro x
    rw [affinePull_apply hb, affinePull_apply hi', affinePull_apply hi,
      coord.symm_apply_apply]
    change f (coord (b.1 (coord.symm x) + b.2)) =
      f (coord (a.1 (A.symm (b.1 (coord.symm x)) + A.symm (b.2 - a.2)) + a.2))
    rw [← hA]
    change _ = f (coord (A (A.symm (b.1 (coord.symm x)) + A.symm (b.2 - a.2)) + a.2))
    rw [A.map_add, A.apply_symm_apply, A.apply_symm_apply, add_assoc, sub_add_cancel]
  refine ⟨hb, ?_⟩
  rw [he]
  exact fun x hx => ⟨coord.symm x, Metric.ball_subset_closedBall (hsub _ hs hx),
    coord.apply_symm_apply x⟩

theorem continuousAt_jet_affinePull (f : Test) (a : MotionCoord) (ha : a.1.IsInvertible) :
    ContinuousAt (fun b => jet (affinePull b f)) a := by
  obtain ⟨K, hK, hs⟩ := common_support f ha
  rw [ContinuousAt, tendsto_pi_nhds]
  intro j
  refine continuousAt_L2 (F := fun b => jet (affinePull b f) j)
    (smooth_derivatives f j.val).continuous hK ?_
  filter_upwards [hs] with b hb
  have he : values f b = ⇑(affinePull b f) := (funext (affinePull_apply hb.1 f)).symm
  rw [he]
  exact ⟨MemLp.coeFn_toLp _, (support_iteratedFDeriv_subset j.val).trans hb.2⟩

end Ordered.Smoothing
end
