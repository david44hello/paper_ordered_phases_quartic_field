-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsNash
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The actual heat equation on the two finite graphs
Construct the solution
by the operator exponential. A finite maximum principle gives positivity.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} [Fintype ι] (G : Mesh ι)

def generator : (ι → ℝ) →L[ℝ] (ι → ℝ) := 1 - G.op.toContinuousLinearMap

theorem generator_apply (x : ι → ℝ) (i : ι) : G.generator x i = -G.lap x i := by
  change x i - (x i + G.lap x i) = _
  ring

def flow (t : ℝ) := NormedSpace.exp (t • G.generator)

theorem flow_zero (x : ι → ℝ) : G.flow 0 x = x := by simp [flow]

theorem flow_deriv (x : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => G.flow s x i) (-G.lap (G.flow t x) i) t := by
  have hd := (hasDerivAt_exp_smul_const' G.generator t).clm_apply (hasDerivAt_const t x)
  rw [map_zero, add_zero] at hd
  rw [← generator_apply]
  exact hasDerivAt_pi.mp hd i

variable {G}

/-- Positivity is proved before using any heat estimates. -/
theorem Valid.nonnegative (h : G.Valid) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    {t : ℝ} (ht : 0 < t) (i : ι) : 0 ≤ G.flow t x i := by
  classical
  by_contra! hn
  let ε := -G.flow t x i / (2*t)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let f := fun (j : ι) (s : ℝ) => -G.flow s x j - ε*s
  have hd (j : ι) (s : ℝ) : HasDerivAt (f j) (G.lap (G.flow s x) j - ε) s := by
    simpa [f] using! (G.flow_deriv x s j).neg.sub ((hasDerivAt_id' s).const_mul ε)
  have hmax (j : ι) : ∃ a ∈ Icc 0 t, IsMaxOn (f j) (Icc 0 t) a :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
      (continuous_iff_continuousAt.mpr fun s => (hd j s).continuousAt).continuousOn
  choose a ha hma using hmax
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun k => f k (a k))
    ⟨i, Finset.mem_univ _⟩
  have hh (k : ι) (s : ℝ) (hs : s ∈ Icc 0 t) : f k s ≤ f j (a j) :=
    (hma k hs).trans (hj k (Finset.mem_univ k))
  have hi : 0 < f i t := by
    have he : ε * t = -G.flow t x i / 2 := by unfold ε; field_simp
    unfold f; rw [he]; linarith
  have hp := hi.trans_le (hh i t (right_mem_Icc.mpr ht.le))
  have hu : 0 < a j := by
    rcases (ha j).1.eq_or_lt with hz | hz
    · rw [← hz] at hp
      simp [f, flow_zero] at hp
      linarith [hx j]
    · exact hz
  have hneg : G.lap (G.flow (a j) x) j ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun k _ => ?_) (h.pos _).le
    apply mul_nonpos_of_nonneg_of_nonpos (h.nonneg ..)
    have hle := hh k _ (ha j)
    unfold f at hle
    linarith
  have hm := slope_at_max (f := f j) hu (ha j).2 (hh j) (hd j _)
  linarith

/-- Duality between forward and backward solutions. -/
theorem Valid.pair_constant (h : G.Valid) (u v : ℝ → ι → ℝ)
    (hu : ∀ s i, HasDerivAt (fun r => u r i) (-G.lap (u s) i) s)
    (hv : ∀ s i, HasDerivAt (fun r => v r i) (G.lap (v s) i) s)
    (s t : ℝ) : G.pair (u s) (v s) = G.pair (u t) (v t) := by
  have hd (r : ℝ) : HasDerivAt (fun w => G.pair (u w) (v w)) 0 r := by
    let a (i : ι) := G.w i * -G.lap (u r) i * v r i + G.w i * u r i * G.lap (v r) i
    have he : ∑ i, a i = 0 := by
      have eq : ∑ i, a i = G.pair (u r) (G.op (v r)) - G.pair (v r) (G.op (u r)) := by
        unfold pair
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [op, LinearMap.coe_mk, AddHom.coe_mk, a]
        ring
      rw [eq, h.selfAdjoint, sub_self]
    rw [← he]
    exact HasDerivAt.fun_sum fun i _ => ((hu r i).const_mul (G.w i)).mul (hv r i)
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) s t

theorem Valid.mass_flow (h : G.Valid) (x : ι → ℝ) (t : ℝ) :
    G.mass (G.flow t x) = G.mass x := by
  have he := h.pair_constant (fun s => G.flow s x) (fun _ => 1)
    (G.flow_deriv x) (fun s i => by simp [lap]; exact hasDerivAt_const s 1) t 0
  simpa [flow_zero, pair, mass] using he

theorem Valid.kernel_pair (h : G.Valid) (i j : ι) (t : ℝ) :
    G.flow (2*t) (G.delta i) j = G.pair (G.flow t (G.delta i)) (G.flow t (G.delta j)) := by
  have he := h.pair_constant (fun s => G.flow s (G.delta i))
    (fun s => G.flow (2*t-s) (G.delta j)) (G.flow_deriv _) (by
      intro s r
      simpa [Function.comp_def] using!
        (G.flow_deriv (G.delta j) (2*t-s) r).comp s ((hasDerivAt_id' s).const_sub (2*t))) (2*t) t
  rw [sub_self, flow_zero, h.delta_pair, show 2*t-t=t by ring] at he
  exact he

def Valid.heat (h : G.Valid) : Evolution G where
  K t i := G.flow t (G.delta i)
  heat t i := G.flow_deriv (G.delta i) t
  nonneg t ht i := h.nonnegative _ (fun j => by
    unfold delta; split
    · exact inv_nonneg.mpr (h.pos _).le
    · exact le_rfl) ht
  one t _ i := by
    rw [h.mass_flow]
    classical
    simp [mass, delta, mul_ite, (h.pos i).ne']
  half t _ i j := h.kernel_pair i j t

theorem Valid.heat_bound (h : G.Valid) {C : ℝ} (hc : 0 ≤ C) (hn : G.Nash C)
    {t : ℝ} (ht : 0 < t) (i j : ι) :
    (min t 1)^3 * (G.flow (2*t) (G.delta i) j)^2 ≤ 8 * C :=
  h.heat.heat_bound h hc hn ht i j

end Mesh

namespace Mesh

variable {ι : Type*} [Fintype ι] {G : Mesh ι}

theorem Valid.lap_pair (h : G.Valid) (x y : ι → ℝ) :
    G.pair x (G.lap y) = G.form x y := by
  have hp := h.integration_by_parts x y
  change (∑ i, G.w i * x i * (y i + G.lap y i)) = _ at hp
  simp only [mul_add, Finset.sum_add_distrib, pair] at hp
  exact add_left_cancel hp

theorem Valid.energy_deriv (h : G.Valid) (x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => G.energy (G.flow s x))
      (-2 * G.L2sq (G.lap (G.flow t x))) t := by
  have he : G.L2sq (G.lap (G.flow t x)) =
      G.form (G.lap (G.flow t x)) (G.flow t x) := by
    rw [← h.lap_pair]
    simp only [L2sq, mass, pair, sq, mul_assoc]
  rw [he]
  unfold energy form
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  have hd := (G.flow_deriv x t i).sub (G.flow_deriv x t j)
  convert ((((hd.const_mul (G.c i j)).mul hd)).div_const 2) using 1
  simp only [Pi.sub_apply]
  ring

theorem Valid.energy_antitone (h : G.Valid) (x : ι → ℝ) :
    Antitone (fun t => G.energy (G.flow t x)) := by
  apply antitone_of_deriv_nonpos fun s => (h.energy_deriv x s).differentiableAt
  intro s
  rw [(h.energy_deriv x s).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (h.mass_nn fun _ => sq_nonneg _)

theorem Valid.duality (h : G.Valid) (x y : ι → ℝ) (t s : ℝ) :
    G.pair x (G.flow t y) = G.pair (G.flow s x) (G.flow (t-s) y) := by
  have he := h.pair_constant (fun u => G.flow u x) (fun u => G.flow (t-u) y)
    (G.flow_deriv _) (by
      intro u i
      simpa [Function.comp_def] using!
        (G.flow_deriv y (t-u) i).comp u ((hasDerivAt_id' u).const_sub t)) 0 s
  rwa [G.flow_zero, sub_zero] at he

theorem Valid.split_low (h : G.Valid) (x : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    G.L2sq x ≤ s * G.energy x + G.pair x (G.flow s x) := by
  let q := fun u => G.L2sq (G.flow u x)
  have hd (u : ℝ) : HasDerivAt q (-2 * G.energy (G.flow u x)) u :=
    h.dissipation (x := fun t => G.flow t x) (G.flow_deriv x u)
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope q (fun t => -2 * G.energy (G.flow t x))
    (half_pos hs) (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    (fun t _ => hd t)
  have hq : q (s/2) = G.pair x (G.flow s x) := by
    rw [h.duality x x s (s/2), show s-s/2=s/2 by ring]
    simp only [q, L2sq, mass, pair, sq, mul_assoc]
  have h0 : q 0 = G.L2sq x := by unfold q; rw [flow_zero]
  have hle := h.energy_antitone x hu.1.le
  simp only [flow_zero] at hle
  rw [hq, h0, sub_zero, eq_div_iff (half_pos hs).ne'] at he
  nlinarith [mul_le_mul_of_nonneg_left hle hs.le]

theorem Valid.split_high (h : G.Valid) (x : ι → ℝ) {s D : ℝ} (hs : 0 < s)
    (hk : ∀ i j, G.flow s (G.delta i) j ≤ D) :
    G.pair x (G.flow s x) ≤ D * G.L1 x ^ 2 := by
  have hv (i : ι) : |G.flow s x i| ≤ D * G.L1 x := by
    have he := h.duality x (G.delta i) s s
    rw [sub_self, flow_zero, h.delta_pair] at he
    rw [← he, pair, L1, mass, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_of_pos (h.pos j),
      abs_of_nonneg (show 0 ≤ G.flow s (G.delta i) j from h.heat.nonneg s hs i j)]
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left (hk i j) (mul_nonneg (h.pos j).le (abs_nonneg _))
  rw [sq, ← mul_assoc, pair]
  conv_rhs => arg 2; unfold L1 mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (h.pos _), mul_comm (D * G.L1 x)]
  exact mul_le_mul_of_nonneg_left (hv i) (mul_nonneg (h.pos _).le (abs_nonneg _))

/-- The only free-graph input here is an upper bound on the heat of the
unmodified graph for 0 < t² ≤ 1. -/
theorem Valid.nash_of_heat (h : G.Valid) {D : ℝ} (hd : 0 ≤ D)
    (hk : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ i j, G.flow (t^2) (G.delta i) j ≤ D / t^3) :
    G.Nash (32 * D^2) := by
  apply h.nash_of_split
  intro x t ht
  have hq : 0 ≤ G.L2sq x := h.mass_nn fun _ => sq_nonneg _
  have he := h.energy_nn x
  rcases le_total t 1 with hlt | hgt
  · exact (h.split_low x (sq_pos_of_pos ht)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq) (sq_nonneg _))
        (h.split_high x (sq_pos_of_pos ht) (hk t ⟨ht,hlt⟩)))
  · exact ((le_add_of_nonneg_left he).trans
      (le_mul_of_one_le_left (add_nonneg he hq) (one_le_pow₀ hgt))).trans
        (le_add_of_nonneg_right (by positivity))

/-- Comparison step of (chart:graphs) for the first family, from the
unmodified product heat bound to the changed kernel. -/
theorem Valid.heat_change (h : G.Valid) {D l u : ℝ} (hd : 0 ≤ D)
    (hk : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ i j, G.flow (t^2) (G.delta i) j ≤ D / t^3)
    (hl : 0 < l) (hu : 0 ≤ u) {f : ι → ℝ} (hf : ∀ i, l ≤ f i ∧ f i ≤ u)
    {t : ℝ} (ht : 0 < t) (i j : ι) :
    (min t 1)^3 * ((G.change f).flow (2*t) ((G.change f).delta i) j)^2 ≤
      8 * ((u^3)^5 * (32*D^2) / ((l^3)^4 * min l (l^3)^3)) :=
  (h.change (fun i => hl.trans_le (hf i).1)).heat_bound (by positivity)
    (h.nash_change hl hu hf (by positivity) (h.nash_of_heat hd hk)) ht i j

end Mesh

end Ordered.Charts
