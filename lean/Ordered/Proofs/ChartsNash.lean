-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsEnergy

/-!
# Nash to heat on the weighted finite graph
Maximize t³ times
the fourth power of the L² norm and take a derivative from the left.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Ordered.Charts

namespace Mesh

theorem slope_at_max {u t : ℝ} {f : ℝ → ℝ} {d : ℝ}
    (hu : 0 < u) (hut : u ≤ t) (h : ∀ s ∈ Icc (0 : ℝ) t, f s ≤ f u)
    (hd : HasDerivAt f d u) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu)] with s hs h₀
  change s < u at hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h s ⟨le_of_lt h₀, hs.le.trans hut⟩))
    (sub_nonpos.mpr hs.le)

private theorem max_bound {u q e C : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hq : 0 < q) (he : 0 ≤ e) (hc : 0 ≤ C) (hn : q ^ 5 ≤ C * (e + q) ^ 3)
    (hd : 0 ≤ 3*u^2*q^2 + u^3*(2*q*(-2*e))) :
    u^3 * q^2 ≤ 8 * C := by
  have heq : u * e ≤ 3*q/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*u^2*q by positivity)
    linarith
  have hsum : u*(e+q) ≤ 2*q := by nlinarith
  apply le_of_mul_le_mul_right _ (pow_pos hq 3)
  calc
    _ = u^3 * q^5 := by ring
    _ ≤ u^3 * (C*(e+q)^3) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = C * (u*(e+q))^3 := by ring
    _ ≤ C * (2*q)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum _) hc
    _ = _ := by ring

theorem decay {q e : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ u, HasDerivAt q (-2 * e u) u)
    (hq : ∀ u, 0 ≤ q u) (he : ∀ u, 0 ≤ e u)
    (hn : ∀ u > 0, q u ^ 5 ≤ C * (e u + q u)^3)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t^3 * q t^2 ≤ 8 * C := by
  let f := fun u => u^3 * q u^2
  have hf : ∀ u, HasDerivAt f (3*u^2*q u^2 + u^3*(2*q u*(-2*e u))) u := by
    intro u
    convert (((hasDerivAt_id' u).pow 3).mul ((hd u).pow 2)) using 1
    simp only [Pi.pow_apply]
    ring
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ht.le) hcont.continuousOn
  refine le_trans (hmax (right_mem_Icc.mpr ht.le)) ?_
  rcases hu.1.eq_or_lt with hz | hpos
  · rw [← hz]; simp [f, hc]
  rcases (hq u).eq_or_lt with hz | hpos'
  · simp [f, ← hz, hc]
  exact max_bound hpos (hu.2.trans ht') hpos' (he u) hc (hn _ hpos)
    (slope_at_max (f := f) hpos hu.2 (fun _ h => hmax h) (hf u))

variable {ι : Type*} [Fintype ι] {G : Mesh ι}

theorem Valid.dissipation (h : G.Valid) {x : ℝ → ι → ℝ} {t : ℝ}
    (hd : ∀ i, HasDerivAt (fun s => x s i) (-G.lap (x t) i) t) :
    HasDerivAt (fun s => G.L2sq (x s)) (-2 * G.energy (x t)) t := by
  have hi := h.integration_by_parts (x t) (x t)
  have hsum : (∑ i, G.w i * x t i * G.lap (x t) i) = G.energy (x t) := by
    change _ = G.form _ _
    unfold pair at hi
    change (∑ i, G.w i * x t i * (x t i + G.lap (x t) i)) = _ at hi
    simp only [mul_add, Finset.sum_add_distrib] at hi
    exact add_left_cancel hi
  rw [← hsum, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hd i).pow 2).const_mul (G.w i)) using 1
  ring

/-- Heat evolution of a row indexed by its starting vertex.
These are the heat equation and Markov and semigroup identities.
No kernel estimates are assumed. -/
structure Evolution (G : Mesh ι) where
  K : ℝ → ι → ι → ℝ
  heat : ∀ t i j, HasDerivAt (fun s => K s i j) (-G.lap (K t i) j) t
  nonneg : ∀ t > 0, ∀ i j, 0 ≤ K t i j
  one : ∀ t > 0, ∀ i, G.mass (K t i) = 1
  half : ∀ t > 0, ∀ i j, K (2*t) i j = G.pair (K t i) (K t j)

namespace Evolution

variable (H : Evolution G) (h : G.Valid)
include h

theorem row_decay {C : ℝ} (hc : 0 ≤ C) (hn : G.Nash C) (i : ι) {t : ℝ} (ht : 0 < t) :
    (min t 1)^3 * (G.L2sq (H.K t i))^2 ≤ 8 * C := by
  let q := fun s => G.L2sq (H.K s i)
  let e := fun s => G.energy (H.K s i)
  have hd : ∀ s, HasDerivAt q (-2 * e s) s :=
    fun s => h.dissipation (x := fun u => H.K u i) (H.heat s i)
  have hq : ∀ s, 0 ≤ q s := fun _ => h.mass_nn fun _ => sq_nonneg _
  have he : ∀ s, 0 ≤ e s := fun _ => h.energy_nn _
  have hanti : Antitone q := antitone_of_deriv_nonpos
    (fun s => (hd s).differentiableAt) (fun s => by rw [(hd s).deriv]; nlinarith [he s])
  have hmin := lt_min ht zero_lt_one
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hq _) (hanti (min_le_left t 1)) 2) (pow_nonneg hmin.le 3)).trans ?_
  refine decay hc hd hq he ?_ hmin (min_le_right ..)
  intro u hu
  have h1 : G.L1 (H.K u i) = 1 := by
    unfold L1
    simp only [abs_of_nonneg (H.nonneg u hu i _)]
    exact H.one u hu i
  simpa only [h1, one_pow, mul_one] using hn (H.K u i)

/-- Squared heat upper bound at time 2t. -/
theorem heat_bound {C : ℝ} (hc : 0 ≤ C) (hn : G.Nash C) {t : ℝ} (ht : 0 < t) (i j : ι) :
    (min t 1)^3 * (H.K (2*t) i j)^2 ≤ 8 * C := by
  have hle : H.K (2*t) i j ≤ (G.L2sq (H.K t i) + G.L2sq (H.K t j)) / 2 := by
    rw [H.half t ht]
    simp only [pair, L2sq, mass, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun r _ => ?_
    nlinarith [mul_nonneg (h.pos r).le (sq_nonneg (H.K t i r - H.K t j r))]
  have hh := lt_min ht zero_lt_one
  have aux (a : ι) (ha : H.K (2*t) i j ≤ G.L2sq (H.K t a)) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (H.nonneg _ (by positivity) i j) ha 2)
      (pow_nonneg hh.le 3)).trans (H.row_decay h hc hn a ht)
  rcases le_total (G.L2sq (H.K t i)) (G.L2sq (H.K t j)) with h₁ | h₁
  · exact aux j (by linarith)
  · exact aux i (by linarith)

end Evolution

end Mesh

end Ordered.Charts
