-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRingHeatLift
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Heat and resolvent on a finite graph. Contraction, energy and supremum bounds, and the comparison of two heat operators through their resolvents. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Ordered.Thermal
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.RingHeat

variable {ι : Type*} [Fintype ι] {G : Mesh ι}

theorem sq_nn (h : G.Valid) (u : ι → ℝ) : 0 ≤ G.L2sq u := h.mass_nn fun _ => sq_nonneg _

theorem pair_self (u : ι → ℝ) : G.pair u u = G.L2sq u := by
  simp only [Mesh.pair, Mesh.L2sq, Mesh.mass, sq, mul_assoc]

theorem flow_sq (h : G.Valid) (u : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    G.L2sq (G.flow t u) ≤ G.L2sq u := by
  have ha : Antitone fun s => G.L2sq (G.flow s u) := by
    apply antitone_of_deriv_nonpos
      fun s => (h.dissipation (x := fun s => G.flow s u) (G.flow_deriv u s)).differentiableAt
    intro s
    rw [(h.dissipation (x := fun s => G.flow s u) (G.flow_deriv u s)).deriv]
    linarith [h.energy_nn (G.flow s u)]
  have h1 := ha ht
  simpa only [G.flow_zero] using h1

/-- Smoothing of the energy. -/
theorem flow_energy (h : G.Valid) (u : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    2 * t * G.energy (G.flow t u) ≤ G.L2sq u := by
  have hd (s : ℝ) := h.dissipation (x := fun s => G.flow s u) (G.flow_deriv u s)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (fun s => G.L2sq (G.flow s u))
    (fun s => -2 * G.energy (G.flow s u)) ht
    (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn (fun s _ => hd s)
  rw [G.flow_zero, sub_zero, eq_div_iff ht.ne'] at he
  have h1 := h.energy_antitone u hs.2.le
  dsimp only at h1
  nlinarith [sq_nn h (G.flow t u)]

theorem flow_symm (h : G.Valid) (t : ℝ) (u v : ι → ℝ) :
    G.pair (G.flow t u) v = G.pair u (G.flow t v) := by
  rw [h.duality u v t t, sub_self, G.flow_zero]

theorem pair_ext (h : G.Valid) {u v : ι → ℝ} (he : ∀ x, G.pair x u = G.pair x v) : u = v := by
  funext i
  have h1 := he (G.delta i)
  rwa [G.pair_comm, G.pair_comm _ v, h.delta_pair, h.delta_pair] at h1

theorem flow_add (h : G.Valid) (s t : ℝ) (u : ι → ℝ) :
    G.flow (s+t) u = G.flow s (G.flow t u) := by
  apply pair_ext h
  intro x
  rw [h.duality x u (s+t) s, add_sub_cancel_left, flow_symm h]

def solve (h : G.Valid) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap h.iso.symm.toLinearMap

theorem solve_apply (h : G.Valid) (u : ι → ℝ) : solve h u = h.iso.symm u := rfl

theorem solve_op (h : G.Valid) (u : ι → ℝ) : solve h (G.op u) = u := h.iso.symm_apply_apply u

theorem op_solve (h : G.Valid) (u : ι → ℝ) : G.op (solve h u) = u := h.solve u

theorem solve_symm (h : G.Valid) (u v : ι → ℝ) :
    G.pair (solve h u) v = G.pair u (solve h v) := by
  have he := h.selfAdjoint (solve h u) (solve h v)
  rwa [op_solve, op_solve, G.pair_comm (solve h v)] at he

/-- The basic variational estimate. -/
theorem solve_energy (h : G.Valid) (u : ι → ℝ) :
    G.L2sq (solve h u) ≤ G.L2sq u ∧ G.energy (solve h u) ≤ G.L2sq u := by
  have h1 := h.integration_by_parts (solve h u) (solve h u)
  rw [op_solve, pair_self] at h1
  have h2 : 2 * G.pair (solve h u) u ≤ G.L2sq (solve h u) + G.L2sq u := by
    simp only [Mesh.pair, Mesh.L2sq, Mesh.mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [mul_nonneg (h.pos i).le (sq_nonneg (solve h u i - u i))]
  have h3 := h.energy_nn (solve h u)
  unfold Mesh.energy at *
  have h4 := sq_nn h (solve h u)
  constructor <;> linarith

/-- The resolvent and the heat flow are a Duhamel pair. -/
theorem flow_solve (h : G.Valid) (t : ℝ) (u : ι → ℝ) :
    G.flow t (solve h u) = solve h (G.flow t u) := by
  apply h.injective
  have hc : ∀ v, G.op (G.flow t v) = G.flow t (G.op v) := by
    intro v
    have h1 : Commute (G.flow t) G.generator := by
      unfold Mesh.flow
      exact ((Commute.refl G.generator).smul_left t).exp_left
    have h2 := congrArg (fun A : (ι → ℝ) →L[ℝ] (ι → ℝ) => A v) h1.eq
    have h3 (w : ι → ℝ) : G.generator w = w - G.op w := rfl
    change G.flow t (G.generator v) = G.generator (G.flow t v) at h2
    rw [h3, h3, map_sub] at h2
    exact (sub_right_injective h2).symm
  rw [hc, op_solve, op_solve]

section Two
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {κ : Type*} [Fintype κ] {H : Mesh κ} (Q : Cells μ G) (R : Cells μ H)

theorem heatOp_norm (h : G.Valid) {t : ℝ} (ht : 0 ≤ t) : ‖heatOp Q t‖ ≤ 1 :=
  conj_norm Q h _ zero_le_one fun u => by simpa using flow_sq h u ht

theorem solveOp_norm (h : G.Valid) : ‖solveOp Q h‖ ≤ 1 :=
  conj_norm Q h _ zero_le_one fun u => by
    rw [one_pow, one_mul]
    exact (solve_energy h u).1

theorem lap_eq (u : ι → ℝ) : G.lap u = G.op u - u := by
  funext i
  change _ = u i + G.lap u i - u i
  ring

theorem path_deriv (h : G.Valid) (x : Space μ) (s : ℝ) :
    HasDerivAt (fun u => up Q (G.flow u (solve h (down Q x))))
      (up Q (solve h (G.flow s (down Q x))) - up Q (G.flow s (down Q x))) s := by
  have h1 : HasDerivAt (fun u => G.flow u (solve h (down Q x)))
      (-G.lap (G.flow s (solve h (down Q x)))) s :=
    hasDerivAt_pi.mpr fun i => G.flow_deriv _ s i
  have h2 := (up Q).hasFDerivAt.comp_hasDerivAt s h1
  have he : -G.lap (G.flow s (solve h (down Q x))) =
      solve h (G.flow s (down Q x)) - G.flow s (down Q x) := by
    rw [lap_eq, flow_solve h, op_solve]
    abel
  rw [he, map_sub] at h2
  exact h2

/-- Two heat operators are close between resolvents. -/
theorem duhamel (h : G.Valid) (hh : H.Valid) {t : ℝ} (ht : 0 < t) (x y : Space μ) :
    |⟪heatOp Q t (solveOp Q h x), solveOp R hh y⟫ -
      ⟪solveOp Q h x, heatOp R t (solveOp R hh y)⟫| ≤
      t * ‖solveOp Q h - solveOp R hh‖ * ‖x‖ * ‖y‖ := by
  let a (s : ℝ) := up Q (G.flow s (down Q x))
  let b (s : ℝ) := up R (H.flow s (down R y))
  let A (s : ℝ) := up Q (G.flow s (solve h (down Q x)))
  let B (s : ℝ) := up R (H.flow s (solve hh (down R y)))
  have hA (s : ℝ) : A s = solveOp Q h (a s) := by
    change up Q (G.flow s (solve h (down Q x))) = up Q (solve h (down Q (up Q _)))
    rw [down_up Q h, flow_solve h]
  have hB (s : ℝ) : B s = solveOp R hh (b s) := by
    change up R (H.flow s (solve hh (down R y))) = up R (solve hh (down R (up R _)))
    rw [down_up R hh, flow_solve hh]
  let D := solveOp Q h - solveOp R hh
  have hsR (u v : Space μ) : ⟪solveOp R hh u, v⟫ = ⟪u, solveOp R hh v⟫ :=
    conj_symm R hh _ (solve_symm hh) u v
  have hd (s : ℝ) : HasDerivAt (fun u => ⟪A u, B (t-u)⟫) (⟪D (a s), b (t-s)⟫) s := by
    have h1 := path_deriv Q h x s
    have h2 : HasDerivAt (fun u => B (t-u)) _ s :=
      (path_deriv R hh y (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    refine (h1.inner ℝ h2).congr_deriv (Eq.symm ?_)
    have e1 : up Q (solve h (G.flow s (down Q x))) = A s := by
      simp only [A, flow_solve h]
    have e2 : up R (solve hh (H.flow (t-s) (down R y))) = B (t-s) := by
      simp only [B, flow_solve hh]
    rw [e1, e2]
    change ⟪solveOp Q h (a s) - solveOp R hh (a s), b (t-s)⟫ =
      ⟪A s, (-1:ℝ) • (B (t-s) - b (t-s))⟫ + ⟪A s - a s, B (t-s)⟫
    rw [inner_sub_left, inner_sub_left, inner_smul_right, inner_sub_right, hsR, ← hA, ← hB]
    ring
  have hbd (s : ℝ) (hs : s ∈ Ico 0 t) : ‖(⟪D (a s), b (t-s)⟫ : ℝ)‖ ≤ ‖D‖ * ‖x‖ * ‖y‖ := by
    have h1 : ‖a s‖ ≤ ‖x‖ := by
      have := (heatOp Q s).le_opNorm x
      exact this.trans (mul_le_of_le_one_left (norm_nonneg _) (heatOp_norm Q h hs.1))
    have h2 : ‖b (t-s)‖ ≤ ‖y‖ := by
      have := (heatOp R (t-s)).le_opNorm y
      exact this.trans (mul_le_of_le_one_left (norm_nonneg _)
        (heatOp_norm R hh (sub_nonneg.mpr hs.2.le)))
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ h2 (norm_nonneg _) (by positivity))
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hd s).hasDerivWithinAt) hbd t (right_mem_Icc.mpr ht.le)
  rw [Real.norm_eq_abs, sub_self, sub_zero] at hm
  have e1 : heatOp Q t (solveOp Q h x) = A t := by
    simp only [A, heatOp, conj_apply, solveOp_apply, down_up Q h, solve_apply]
  have e2 : heatOp R t (solveOp R hh y) = B t := by
    simp only [B, heatOp, conj_apply, solveOp_apply, down_up R hh, solve_apply]
  have e3 : solveOp Q h x = A 0 := by
    simp only [A, solveOp_apply, H.flow_zero, G.flow_zero, solve_apply]
  have e4 : solveOp R hh y = B 0 := by
    simp only [B, solveOp_apply, H.flow_zero, G.flow_zero, solve_apply]
  rw [e1, e2, e3, e4]
  linarith [hm]

/-- Short-time continuity on the range of the resolvent. -/
theorem heat_small (h : G.Valid) {t : ℝ} (ht : 0 ≤ t) (x : Space μ) :
    ‖heatOp Q t (solveOp Q h x) - solveOp Q h x‖ ≤ 2 * t * ‖x‖ := by
  let A (s : ℝ) := up Q (G.flow s (solve h (down Q x)))
  have hb (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖up Q (solve h (G.flow s (down Q x))) - up Q (G.flow s (down Q x))‖ ≤ 2 * ‖x‖ := by
    have h1 : ‖up Q (G.flow s (down Q x))‖ ≤ ‖x‖ :=
      ((heatOp Q s).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg _) (heatOp_norm Q h hs.1))
    have h2 : ‖up Q (solve h (G.flow s (down Q x)))‖ ≤ ‖x‖ := by
      have h3 := (solveOp Q h).le_opNorm (heatOp Q s x)
      have h4 : solveOp Q h (heatOp Q s x) = up Q (solve h (G.flow s (down Q x))) := by
        change up Q (solve h (down Q (up Q _))) = _
        rw [down_up Q h]
        rfl
      rw [h4] at h3
      exact h3.trans ((mul_le_of_le_one_left (norm_nonneg _) (solveOp_norm Q h)).trans h1)
    linarith [norm_sub_le (up Q (solve h (G.flow s (down Q x)))) (up Q (G.flow s (down Q x)))]
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (path_deriv Q h x s).hasDerivWithinAt) hb t (right_mem_Icc.mpr ht)
  have e1 : heatOp Q t (solveOp Q h x) = A t := by
    simp only [A, heatOp, conj_apply, solveOp_apply, down_up Q h, solve_apply]
  have e3 : solveOp Q h x = A 0 := by
    simp only [A, solveOp_apply, G.flow_zero, solve_apply]
  rw [e1, e3]
  exact hm.trans_eq (by ring)

end Two

end Ordered.Charts.RingHeat
end
