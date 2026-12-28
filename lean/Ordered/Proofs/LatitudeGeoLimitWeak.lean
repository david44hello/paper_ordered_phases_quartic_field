-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoLimitTest
public import Ordered.Proofs.LatitudeGeoLimitTight

/-! Every weak limit of the folded resolvents satisfies the weak equation of the metric Laplacian on all separated tests. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff RealInnerProductSpace
namespace Ordered.Charts.Physical
open RingHeat

variable {P : Physical} {v : E} {a : Motion.Axes v}

/-- The time of a coordinate point is the time of its Euclidean point in the right copy. -/
theorem place_time (x : Coordinates) : P.heightTime (P.arc x) ‖P.place a x‖ = P.clock x := by
  have hR := P.radius_pos
  rw [place_norm]
  have h1 : log (P.R * P.profile (P.clock x)/P.R) = min (P.clock x) (P.period - P.clock x)/P.R := by
    rw [mul_div_cancel_left₀ _ hR.ne', profile, log_exp]
  unfold heightTime
  rw [h1, mul_div_cancel₀ _ hR.ne']
  rcases h : P.arc x with _ | _
  · have h2 : ¬P.period/2 < P.clock x := by simpa [arc] using h
    simp only [Bool.false_eq_true, ite_false]
    exact min_eq_left (by linarith)
  · have h2 : P.period/2 < P.clock x := by simpa [arc] using h
    simp only [ite_true]
    rw [min_eq_right (by linarith)]; ring

theorem place_angle (Y : Angular) (x : Coordinates) :
    Y.H (P.place a x) = Y.H (P.direction a x) :=
  Y.ray (mul_pos P.radius_pos (exp_pos _)) _

theorem test_wave (χ : ℝ → ℝ) (Y : Angular) (x : Coordinates) :
    P.wave (P.arc x) χ Y (P.place a x) = P.test a χ Y x := by
  rw [wave, place_time, place_angle]; rfl

theorem tested_source (F : Factor P) (χ : Twice) (Y : Angular) (x : Coordinates) :
    P.wave (P.arc x) χ.f Y (P.place a x) + P.source F (P.arc x) χ Y (P.place a x) =
      P.tested a F χ.f Y x := by
  have h1 : deriv χ.f = χ.f₁ := funext fun t => (χ.first t).deriv
  have h2 (t : ℝ) : deriv (fun u => F.f u * deriv χ.f u) t =
      2 * (F.u t * F.v t) * χ.f₁ t + F.f t * χ.f₂ t := by
    rw [h1]
    refine ((((F.first t).pow 2).mul (χ.second t)).congr_deriv ?_).deriv
    simp only [Factor.f, Pi.pow_apply]; push_cast; ring
  simp only [wave, source, tested, place_time, place_angle, h2]
  ring

section Samples
variable {ℓ : ℝ} {hℓ : 0 < ℓ} {hT : 20*ℓ < P.period}

/-- Samples of a continuous pair of functions converge in L². -/
theorem sample_limit {φ : Bool → E → ℝ} (hφ : ∀ b, ContinuousOn (φ b) {0}ᶜ) {n : ℕ → ℕ} {C : ℝ}
    (hn : Tendsto n atTop atTop) (Z : ∀ i, P.Folded a (P.smoothFactor ℓ hℓ hT) (n i) C) :
    ∃ h : MemLp (fun x => φ (P.arc x) (P.place a x)) 2
        (P.coordMeasure (P.smoothFactor ℓ hℓ hT)),
      Tendsto (fun i => up (Z i).cells fun j => φ ((Z i).copy j) ((Z i).pos j)) atTop
        (𝓝 (h.toLp _)) := by
  let μ := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
  have hs {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ x,
      |φ ((Z i).copy ((Z i).cells.site x)) ((Z i).pos ((Z i).cells.site x)) -
        φ (P.arc x) (P.place a x)| ≤ ε := by
    obtain ⟨d,hd,h⟩ := sample_uniform (P := P) (a := a) (F := P.smoothFactor ℓ hℓ hT) hφ hε
    filter_upwards [(fine_limit hn).eventually (gt_mem_nhds hd)] with i hi
    exact h (n i) hi C (Z i)
  have hm : Measurable fun x => φ (P.arc x) (P.place a x) := by
    apply measurable_of_tendsto_metrizable (f := fun i x =>
      φ ((Z i).copy ((Z i).cells.site x)) ((Z i).pos ((Z i).cells.site x)))
      fun i => (Z i).cells.step fun j => φ ((Z i).copy j) ((Z i).pos j)
    rw [tendsto_pi_nhds]
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hs (half_pos hε)] with i hi
    rw [Real.dist_eq]
    exact (hi x).trans_lt (half_lt_self hε)
  obtain ⟨M,-,hM⟩ := shell_bound (P := P) hφ
  have h : MemLp (fun x => φ (P.arc x) (P.place a x)) 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun x => hM _ _ (place_in x))
  refine ⟨h, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V := √(μ.real univ)
  let η := ε/(V+1)
  have hη : 0 < η := by positivity
  filter_upwards [hs hη] with i hi
  rw [dist_eq_norm]
  have h1 : ‖up (Z i).cells (fun j => φ ((Z i).copy j) ((Z i).pos j)) - h.toLp _‖ ≤ η*V := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Heat.Kernel.sq_norm, mul_pow, sq_sqrt measureReal_nonneg]
    calc _ ≤ ∫ _x, η^2 ∂μ := by
          apply integral_mono_ae (Lp.memLp _).integrable_sq (integrable_const _)
          filter_upwards [Lp.coeFn_sub (up (Z i).cells fun j => φ ((Z i).copy j) ((Z i).pos j))
            (h.toLp _), (Z i).lift_ae fun j => φ ((Z i).copy j) ((Z i).pos j), h.coeFn_toLp]
            with x a1 a2 a3
          rw [a1, Pi.sub_apply, a2, a3, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hi x) 2
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  refine h1.trans_lt ?_
  unfold η
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have : 0 ≤ V := sqrt_nonneg _
  nlinarith

/-- The weak equation for the limit. -/
theorem weak_equation {n : ℕ → ℕ} {C : ℝ} (hn : Tendsto n atTop atTop)
    (Z : ∀ i, P.Folded a (P.smoothFactor ℓ hℓ hT) (n i) C)
    (g w : RingHeat.Space (P.coordMeasure (P.smoothFactor ℓ hℓ hT)))
    (hw : ∀ z, Tendsto (fun i => ⟪solveOp (Z i).cells (Z i).valid g, z⟫) atTop (𝓝 ⟪w,z⟫))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) (hp : Function.Periodic χ P.period) (Y : Angular) :
    ∫ x, w x * P.tested a (P.smoothFactor ℓ hℓ hT) χ Y x
        ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT) =
      ∫ x, g x * P.test a χ Y x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT) := by
  let F := P.smoothFactor ℓ hℓ hT
  let μ := P.coordMeasure F
  let X := Twice.ofSmooth (hχ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  obtain ⟨m1,l1⟩ := sample_limit (φ := fun b => P.wave b χ Y)
    (fun b => wave_cont b hχ.continuous Y) hn Z
  obtain ⟨m2,l2⟩ := sample_limit (φ := fun b z => P.wave b χ Y z + P.source F b X Y z)
    (fun b => (wave_cont b hχ.continuous Y).add (source_cont b X Y)) hn Z
  let ψ (i : ℕ) := (Z i).sample χ Y
  let r (i : ℕ) (j : (Z i).I) := P.source F ((Z i).copy j) X Y ((Z i).pos j)
  let u (i : ℕ) := solve (Z i).valid (down (Z i).cells g)
  let U (i : ℕ) := solveOp (Z i).cells (Z i).valid g
  have hU (i : ℕ) : ‖U i‖ ≤ ‖g‖ := ((solveOp (Z i).cells (Z i).valid).le_opNorm g).trans
    (mul_le_of_le_one_left (norm_nonneg _) (solveOp_norm _ _))
  have hid (i : ℕ) : ⟪g, up (Z i).cells (ψ i)⟫ - ⟪U i, up (Z i).cells (fun j => ψ i j + r i j)⟫ =
      (Z i).G.form (u i) (ψ i) - (Z i).G.pair (u i) (r i) := by
    have h1 := (Z i).valid.integration_by_parts (u i) (ψ i)
    rw [(Z i).valid.selfAdjoint, op_solve] at h1
    rw [real_inner_comm, up_down (Z i).cells (Z i).valid]
    have h2 : ⟪U i, up (Z i).cells (fun j => ψ i j + r i j)⟫ =
        (Z i).G.pair (u i) (fun j => ψ i j + r i j) :=
      lift_inner (Z i).cells (Z i).valid (u i) _
    have h3 : (Z i).G.pair (u i) (fun j => ψ i j + r i j) =
        (Z i).G.pair (u i) (ψ i) + (Z i).G.pair (u i) (r i) := by
      unfold Mesh.pair
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h3, h1]; ring
  have hzero : Tendsto (fun i => ⟪g, up (Z i).cells (ψ i)⟫ -
      ⟪U i, up (Z i).cells (fun j => ψ i j + r i j)⟫) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε/(2*‖g‖+1)
    have hη : 0 < η := by positivity
    obtain ⟨d,hd,h⟩ := consistent (a := a) (F := F) X hp Y C η hη
    filter_upwards [(fine_limit hn).eventually (gt_mem_nhds hd)] with i hi
    rw [hid, Real.dist_eq, sub_zero]
    have h1 := h (n i) hi (Z i) (u i)
    have h2 := solve_energy (Z i).valid (down (Z i).cells g)
    have h3 := down_sq (Z i).cells (Z i).valid g
    have h4 : (Z i).size (u i) ≤ 2*‖g‖ := by
      apply sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [h2.1, h2.2, sq_nonneg ‖g‖]
    refine h1.trans_lt ?_
    calc _ ≤ η*(2*‖g‖) := mul_le_mul_of_nonneg_left h4 hη.le
      _ < _ := by
          unfold η
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have k1 : Tendsto (fun i => ⟪g, up (Z i).cells (ψ i)⟫) atTop (𝓝 ⟪g, m1.toLp _⟫) :=
    tendsto_const_nhds.inner l1
  have k2 : Tendsto (fun i => ⟪U i, up (Z i).cells (fun j => ψ i j + r i j)⟫) atTop
      (𝓝 ⟪w, m2.toLp _⟫) := by
    have h1 : Tendsto (fun i => ⟪U i, up (Z i).cells (fun j => ψ i j + r i j) - m2.toLp _⟫)
        atTop (𝓝 0) := by
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp l2).const_mul ‖g‖
      rw [mul_zero] at h2
      refine squeeze_zero_norm (fun i => ?_) h2
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hU i) (norm_nonneg _))
    have h3 := h1.add (hw (m2.toLp _))
    rw [zero_add] at h3
    refine h3.congr fun i => ?_
    rw [inner_sub_right]
    change _ - ⟪U i, _⟫ + ⟪U i, _⟫ = _
    ring
  have hfin := tendsto_nhds_unique (k1.sub k2) hzero
  have e1 : ⟪g, m1.toLp _⟫ = ∫ x, g x * P.test a χ Y x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m1.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply, test_wave]
  have e2 : ⟪w, m2.toLp _⟫ = ∫ x, w x * P.tested a F χ Y x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m2.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply]
    congr 1
    exact tested_source F X Y x
  rw [e1, e2] at hfin
  linarith

end Samples

end Ordered.Charts.Physical
end
