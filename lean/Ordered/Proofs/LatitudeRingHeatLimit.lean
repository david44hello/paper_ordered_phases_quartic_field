-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatCore

/-! The common limit of the ring resolvents, with dense range. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat
open Latitude AxisCells

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  {q : ℝ} (hq : 1 ≤ q)

/-- Right sides on which the resolvents converge. -/
def converging : Submodule ℝ (Space (vol P hℓ hT)) where
  carrier := {y | ∃ z, Tendsto (fun p => res P hℓ hT hq p y) fine (𝓝 z)}
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y, by simpa only [map_add] using hx.add hy⟩
  zero_mem' := ⟨0, by simp only [map_zero]; exact tendsto_const_nhds⟩
  smul_mem' := by
    rintro c a ⟨x,hx⟩
    exact ⟨c•x, by simpa only [map_smul] using hx.const_smul c⟩

theorem res_norm (p : Counts) (y : Space (vol P hℓ hT)) : ‖res P hℓ hT hq p y‖ ≤ ‖y‖ :=
  ((res P hℓ hT hq p).le_opNorm y).trans
    (mul_le_of_le_one_left (norm_nonneg _) (solveOp_norm _ (slowValid P hℓ hT hq p)))

theorem converging_closed : IsClosed (converging P hℓ hT hq : Set (Space (vol P hℓ hT))) := by
  apply isClosed_of_closure_subset
  intro y hy
  apply cauchy_map_iff_exists_tendsto.mp
  refine cauchy_map_iff.mpr ⟨inferInstance, Metric.uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨x,⟨z,hz⟩,hx⟩ := Metric.mem_closure_iff.mp hy (ε/4) (by positivity)
  have h1 := (Metric.tendsto_nhds.mp hz) (ε/4) (by positivity)
  filter_upwards [h1.prod_inl fine, h1.prod_inr fine] with r a b
  change dist (res P hℓ hT hq r.1 y) (res P hℓ hT hq r.2 y) < ε
  have c (p : Counts) : dist (res P hℓ hT hq p y) (res P hℓ hT hq p x) ≤ dist y x := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact res_norm P hℓ hT hq p _
  have t1 := dist_triangle4 (res P hℓ hT hq r.1 y) (res P hℓ hT hq r.1 x) z (res P hℓ hT hq r.2 y)
  have t2 := dist_triangle z (res P hℓ hT hq r.2 x) (res P hℓ hT hq r.2 y)
  have t3 := c r.1
  have t4 := c r.2
  rw [dist_comm] at t4
  rw [dist_comm] at b
  linarith

/-- Zero is the only class orthogonal to all separated tests. -/
theorem tests_orthogonal {u : Space (vol P hℓ hT)}
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → Function.Periodic g P.period → ∀ k a β,
      ⟪u, cls P hℓ hT (test P g k a β)⟫ = 0) : u = 0 := by
  have hu : Integrable u (vol P hℓ hT) := (Lp.memLp u).integrable (by norm_num)
  apply Lp.ext
  refine (tests_total P hℓ hT hu fun g hg hp k a β => ?_).trans (Lp.coeFn_zero _ _ _).symm
  rw [← h g hg hp k a β, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cls_ae P hℓ hT (test_mem2 P hℓ hT hg.continuous hp k a β)] with y hy
  rw [hy, Real.inner_apply]

theorem factor_bound (F : Factor P) : ∃ K, 0 ≤ K ∧ ∀ t, |F.w t| ≤ K := by
  obtain ⟨K,hK⟩ := periodic_bounded P.period_pos
    (periodic_deriv (periodic_deriv F.periodic F.first) F.second) F.cont
  exact ⟨K, (abs_nonneg _).trans (hK 0), hK⟩

theorem tests_converge {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t, |(P.smoothFactor ℓ hℓ hT).w t| ≤ K)
    (hqK : K + 1 ≤ q) (a : ℕ) : ∀ g : ℝ → ℝ, Continuous g → Function.Periodic g P.period →
      ∀ k β, cls P hℓ hT (test P g k a β) ∈ converging P hℓ hT hq := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro g hg hp k β
  let F := P.smoothFactor ℓ hℓ hT
  have hq0 : 0 < q := by linarith
  have hR := P.radius_pos
  have hu := F.continuous
  have hw := F.cont
  have hdeg : 0 ≤ degree k a := by unfold degree; positivity
  let U (t : ℝ) := q*F.u t^4 + F.w t/F.u t + degree k a/P.R^2
  let H (t : ℝ) := q*F.u t^5*g t
  have cU : Continuous U := by
    have := hw.div hu fun t => (F.pos t).ne'
    exact ((by fun_prop : Continuous fun t => q*F.u t^4).add this).add continuous_const
  have cH : Continuous H := by unfold H; fun_prop
  have pU : Function.Periodic U P.period := fun t => by
    have h2 := periodic_deriv (periodic_deriv F.periodic F.first) F.second t
    simp only [U, F.periodic t, h2]
  have pH : Function.Periodic H P.period := fun t => by simp only [H, F.periodic t, hp t]
  have hU1 (t : ℝ) : 1 ≤ U t := by
    have h1 := (P.root_bounds hℓ hT t).1
    change 1 ≤ F.u t at h1
    have h2 : -K ≤ F.w t/F.u t := by
      have : |F.w t/F.u t| ≤ K := by
        rw [abs_div, abs_of_pos (F.pos t)]
        exact (div_le_self (abs_nonneg _) h1).trans (hK t)
      exact (abs_le.mp this).1
    have h3 : q ≤ q*F.u t^4 := le_mul_of_one_le_right hq0.le (one_le_pow₀ h1)
    have h4 : 0 ≤ degree k a/P.R^2 := by positivity
    change 1 ≤ q*F.u t^4 + F.w t/F.u t + degree k a/P.R^2
    linarith
  obtain ⟨w,w1,pw,hw1,hw2⟩ := sturm P.period_pos cU cH pU pH hU1
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw1 t).continuousAt
  have hc := core_limit P hℓ hT hq pw hw1 hw2 (by fun_prop) k a β
  have he : high P F q w (fun t => U t*w t - H t) (degree k a) = g := by
    funext t
    have := (F.pos t).ne'
    simp only [high, U, H]
    field_simp
    ring
  change Tendsto (fun p => res P hℓ hT hq p (cls P hℓ hT (test P (high P F q w _ _) k a β) -
    _ • cls P hℓ hT (test P (low P F q w) k (a-2) β))) _ _ at hc
  rw [he] at hc
  have h1 : cls P hℓ hT (test P g k a β) - (a*(a-1):ℝ) •
      cls P hℓ hT (test P (low P F q w) k (a-2) β) ∈ converging P hℓ hT hq := ⟨_,hc⟩
  have h2 : (a*(a-1):ℝ) • cls P hℓ hT (test P (low P F q w) k (a-2) β) ∈
      converging P hℓ hT hq := by
    rcases a with _ | _ | a
    · simp
    · simp
    · exact Submodule.smul_mem _ _ (ih _ (by omega) _ (low_cont P F pw hw1)
        (low_periodic P F pw) k β)
  simpa using add_mem h1 h2

theorem res_symm (p : Counts) (x y : Space (vol P hℓ hT)) :
    ⟪res P hℓ hT hq p x, y⟫ = ⟪x, res P hℓ hT hq p y⟫ :=
  conj_symm _ (slowValid P hℓ hT hq p) _ (solve_symm (slowValid P hℓ hT hq p)) x y

/-- One limit of the resolvents along all fine meshes. -/
theorem exists_resolvent : ∃ (q : ℝ) (hq : 1 ≤ q) (L : Space (vol P hℓ hT) →L[ℝ] Space (vol P hℓ hT)),
    Tendsto (fun p => res P hℓ hT hq p) fine (𝓝 L) ∧ DenseRange L := by
  let F := P.smoothFactor ℓ hℓ hT
  obtain ⟨K,hK0,hK⟩ := factor_bound P F
  let q := K + 1
  have hq : 1 ≤ q := by change 1 ≤ K+1; linarith
  have htop : converging P hℓ hT hq = ⊤ := by
    have : CompleteSpace (converging P hℓ hT hq) :=
      (converging_closed P hℓ hT hq).completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro u hu
    apply tests_orthogonal P hℓ hT
    intro g hg hp k a β
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hu _
      (tests_converge P hℓ hT hq hK0 hK le_rfl a g hg.continuous hp k β)
  have hconv (y : Space (vol P hℓ hT)) : ∃ z, Tendsto (fun p => res P hℓ hT hq p y) fine (𝓝 z) := by
    have : y ∈ converging P hℓ hT hq := by rw [htop]; exact Submodule.mem_top
    exact this
  obtain ⟨L,hL⟩ := norm_cauchy (res_symm P hℓ hT hq) (fun x y => by
    obtain ⟨z,hz⟩ := hconv x
    exact (hz.inner tendsto_const_nhds).cauchy_map) (resolvent_tight P hℓ hT hq)
  refine ⟨q,hq,L,hL,?_⟩
  have hLs (x y : Space (vol P hℓ hT)) : ⟪L x, y⟫ = ⟪x, L y⟫ :=
    tendsto_nhds_unique (((apply_tendsto hL _).inner tendsto_const_nhds).congr
      fun p => res_symm P hℓ hT hq p x y) (tendsto_const_nhds.inner (apply_tendsto hL _))
  have hd : (LinearMap.range L.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    apply tests_orthogonal P hℓ hT
    intro g hg hp k a β
    have hg1 : ContDiff ℝ 1 (deriv g) := by
      have := (contDiff_succ_iff_deriv (n := 1)).mp hg
      exact this.2.2
    have d1 (t : ℝ) : HasDerivAt g (deriv g t) t :=
      (hg.differentiable (by norm_num) t).hasDerivAt
    have d2 (t : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
      (hg1.differentiable (by norm_num) t).hasDerivAt
    have cg2 : Continuous (deriv (deriv g)) := hg1.continuous_deriv le_rfl
    have hc := core_limit P hℓ hT hq (w := fun t => F.u t*g t)
      (w1 := fun t => F.v t*g t + F.u t*deriv g t)
      (w2 := fun t => (F.w t*g t + F.v t*deriv g t) + (F.v t*deriv g t + F.u t*deriv (deriv g) t))
      (fun t => by simp only [F.periodic t, hp t]) (fun t => (F.first t).mul (d1 t))
      (fun t => ((F.second t).mul (d1 t)).add ((F.first t).mul (d2 t))) (by
        have := F.continuous; have := F.cont; have := hg.continuous; have := hg1.continuous
        have : Continuous F.v := continuous_iff_continuousAt.mpr fun t => (F.second t).continuousAt
        fun_prop) k a β
    have he : (fun t => F.u t*g t/F.u t) = g := by
      funext t
      exact mul_div_cancel_left₀ _ (F.pos t).ne'
    change Tendsto _ _ (𝓝 (cls P hℓ hT (test P (fun t => F.u t*g t/F.u t) k a β))) at hc
    rw [he] at hc
    have h1 := tendsto_nhds_unique hc (apply_tendsto hL _)
    rw [h1, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hu _ ⟨_,rfl⟩
  have h1 := (Submodule.topologicalClosure_eq_top_iff).mpr hd
  have h2 := (Submodule.dense_iff_topologicalClosure_eq_top).mpr h1
  exact h2

end Ordered.Charts.RingHeat
end
