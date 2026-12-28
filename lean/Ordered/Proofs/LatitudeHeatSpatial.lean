-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatMatrix
public import Ordered.Proofs.Thermal.ProductGraph
public import Ordered.Proofs.LatitudeHeatNash

/-!
# The spatial heat bound of Section 6
Damping by exp(-t)
and the derivative at a maximum yield the Thermal semigroup estimate.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology Ordered.Thermal

namespace Ordered.Charts

namespace Mesh

/-- Apply the differential inequality at a maximizer of t q(t). It
suffices that the initial norm is finite, even if it is zero. -/
theorem max_decay {q d : ℝ → ℝ} {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u)
    (hd : ∀ t, HasDerivAt q (-2 * d t) t)
    (hn : ∀ t > 0, q t ^ 2 ≤ a * d t) :
    2 * u * q u ≤ a := by
  let f := fun t => t * q t
  have hf : ∀ t, HasDerivAt f (q t - 2*t*d t) t := by
    intro t
    convert (hasDerivAt_id' t).mul (hd t) using 1
    ring
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu.le)
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn
  have he : u * q u ≤ s * q s := hmax (right_mem_Icc.mpr hu.le)
  by_cases hp : 0 < u * q u
  · have hsp : 0 < s := by
      rcases hs.1.eq_or_lt with hz | h
      · rw [← hz, zero_mul] at he; linarith
      · exact h
    have hq : 0 < q s := pos_of_mul_pos_right (hp.trans_le he) hsp.le
    have hm := slope_at_max (f := f) hsp hs.2 (fun _ h => hmax h) (hf s)
    have hb : 2 * s * q s ≤ a := by
      apply le_of_mul_le_mul_right _ hq
      linarith [mul_le_mul_of_nonneg_left (hn s hsp) hsp.le, mul_nonneg ha hm]
    linarith
  · linarith

variable {ι : Type*} [Fintype ι] (G : Mesh ι)

def dampedQ (f : ι → ℝ) (t : ℝ) := exp (-t)^2 * G.L2sq (G.flow t f)
def dampedD (f : ι → ℝ) (t : ℝ) :=
  exp (-t)^2 * (G.energy (G.flow t f) + G.L2sq (G.flow t f))

theorem damped_action (h : G.Valid) (f : ι → ℝ) (t : ℝ) :
    wL2Sq G.w (kAct G.w (fun i j => exp (-t) * G.kernel t i j) f) = G.dampedQ f t := by
  have he (i : ι) : kAct G.w (fun r j => exp (-t) * G.kernel t r j) f i =
      exp (-t) * G.flow t f i := by
    rw [← h.kernel_action t f]
    simp only [kAct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [wL2Sq, he, dampedQ, L2sq, mass, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {G} {C : ℝ}

theorem Valid.damped_deriv (h : G.Valid) (f : ι → ℝ) (t : ℝ) :
    HasDerivAt (G.dampedQ f) (-2 * G.dampedD f t) t := by
  have hd := h.dissipation (x := fun s => G.flow s f) (G.flow_deriv f t)
  have he : HasDerivAt (fun s : ℝ => exp (-s)^2) (-2 * exp (-t)^2) t := by
    convert (((hasDerivAt_id' t).neg.exp).pow 2) using 1
    simp only [Pi.neg_apply]
    ring
  convert he.mul hd using 1
  · rfl
  unfold dampedD
  ring

theorem Valid.damped_nash (h : G.Valid) (hc : 0 < C) (hn : G.NashTwo C)
    (f : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    G.dampedQ f t ^ 2 ≤ C * G.L1 f ^ 2 * G.dampedD f t := by
  have hu : 0 ≤ G.L1 (G.flow t f) := h.mass_nn fun _ => abs_nonneg _
  have hv : 0 ≤ G.L2sq (G.flow t f) := h.mass_nn fun _ => sq_nonneg _
  have he := h.energy_nn (G.flow t f)
  have hq : exp (-t)^2 ≤ 1 :=
    pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
  unfold dampedQ dampedD
  calc
    _ = exp (-t)^2 * (exp (-t)^2 * G.L2sq (G.flow t f)^2) := by ring
    _ ≤ exp (-t)^2 * (G.L2sq (G.flow t f)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hq) (sq_nonneg _)
    _ ≤ exp (-t)^2 *
        (C * G.L1 f ^ 2 * (G.energy (G.flow t f) + G.L2sq (G.flow t f))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (hn _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu (h.flow_L1_le f ht) 2) hc.le)
        (add_nonneg he hv))
    _ = _ := by ring

theorem Valid.L1L2 (h : G.Valid) (hc : 0 < C) (hn : G.NashTwo C)
    (t : ℝ) (ht : 0 < t) (f : ι → ℝ) :
    wL2Sq G.w (kAct G.w (fun i j => exp (-t) * G.kernel t i j) f) ≤
      (C / (2*t)) * (wL1 G.w f)^2 := by
  rw [G.damped_action h, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact max_decay (by positivity) ht (h.damped_deriv f) (fun _ h' => h.damped_nash hc hn f h')

theorem Valid.spatial [DecidableEq ι] (h : G.Valid) (hc : 0 < C) (hn : G.NashTwo C) :
    SpatialGraphHeat G.w G.matrix G.kernel (exp 1 * C) where
  hw := h.pos
  hLx := h.graph
  hC₀ := by positivity
  p_zero := G.kernel_zero
  nonneg _ ht := h.kernel_nn ht
  symm t _ := h.kernel_symm t
  markov t _ := h.kernel_mass t
  semi s _ t _ := h.kernel_semi s t
  hasDeriv := h.kernel_deriv
  heat_bound := nash_semigroup_to_heat_bound h.pos hc (fun _ ht => h.kernel_nn ht.le)
    (fun t _ => h.kernel_symm t) (fun t _ => h.kernel_mass t)
    (fun s _ t _ => h.kernel_semi s t) (h.L1L2 hc hn)

end Mesh

namespace Latitude

variable {R : ℝ} {n : ℕ}

def spatialConstant := exp 1 * 3456

theorem spatial (hR : 1 ≤ R) (hn : 2 ≤ n) (m : ℕ) [NeZero m] :
    SpatialGraphHeat (sphere R n m).w (sphere R n m).matrix (sphere R n m).kernel
      spatialConstant :=
  (sphere_valid (zero_lt_one.trans_le hR) n m).spatial (by norm_num : (0:ℝ) < 3456)
    (nash hR hn m)

theorem heat (hR : 1 ≤ R) (hn : 2 ≤ n) (m : ℕ) [NeZero m]
    {t : ℝ} (ht : 0 < t) (x y : Sites n m) :
    0 ≤ (sphere R n m).kernel t x y ∧
      (sphere R n m).kernel t x y ≤ spatialConstant * (1 + t⁻¹) := by
  have hs := spatial hR hn m
  exact ⟨hs.nonneg t ht.le x y, hs.heat_bound t ht x y⟩

theorem thermal_spatial (hR : 1 ≤ R) (hn : 2 ≤ n) (m : ℕ) [NeZero m] :
    SpatialGraphHeat (fun x : Sites n m => 2*π/m * latitudeCellWeight R n x.1)
      (sphere R n m).matrix (sphere R n m).kernel spatialConstant := by
  rw [← funext (thermal_weight (m := m) (n := n) (zero_lt_one.trans_le hR))]
  exact spatial hR hn m

end Latitude

end Ordered.Charts
