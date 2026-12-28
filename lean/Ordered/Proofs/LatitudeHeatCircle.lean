-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatSpatial
public import Ordered.Proofs.LatitudeHeatEdges
public import Ordered.Proofs.LatitudeHeatMatrix
public import Ordered.Proofs.Thermal.ProductGraph

/-!
# The time circle paired with the spherical graph
A discrete
one-dimensional estimate, uniform for all periods at least one.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology Ordered.Thermal

namespace Ordered.Charts

namespace CircleHeat

variable {N : ℕ} [NeZero N] {ε : ℝ}

def mesh (N : ℕ) [NeZero N] (ε : ℝ) : Mesh (ZMod N) where
  w _ := ε
  c i j := (if i+1 = j then ε⁻¹ else 0) + (if j+1 = i then ε⁻¹ else 0)

theorem valid (N : ℕ) [NeZero N] (hε : 0 < ε) : (mesh N ε).Valid := by
  refine ⟨fun _ => hε, fun _ _ => add_comm .., ?_⟩
  intro i j
  simp only [mesh]
  split_ifs <;> positivity

theorem matrix (N : ℕ) [NeZero N] (ε : ℝ) : (mesh N ε).matrix = timeLapMat N ε := by
  funext i j
  have he (r : ZMod N) : r+1=i ↔ r=i-1 := (eq_sub_iff_add_eq).symm
  have hd : (∑ r, (mesh N ε).c i r) = ε⁻¹ + ε⁻¹ := by
    simp only [mesh, Finset.sum_add_distrib, he]
    simp
  rw [Mesh.matrix, hd]
  have hj : (i+1 = j) ↔ (j = i+1) := eq_comm
  simp only [mesh, he, hj, timeLapMat]
  split_ifs <;> simp only [div_eq_mul_inv] <;> ring

theorem lap (N : ℕ) [NeZero N] (ε : ℝ) (f : ZMod N → ℝ) (i : ZMod N) :
    (mesh N ε).lap f i = (2*f i - f (i+1) - f (i-1)) / ε^2 := by
  rw [← Mesh.matrix_action, matrix]
  simp only [matAct, timeLapMat, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul]
  simp

theorem energy (N : ℕ) [NeZero N] (ε : ℝ) (f : ZMod N → ℝ) :
    (mesh N ε).energy f = edgeEnergy (fun _ => ε⁻¹) (Equiv.addRight 1) f := by
  rw [Mesh.energy_forward _ (fun i j => if i+1 = j then ε⁻¹ else 0) (fun _ _ => rfl)]
  simp [edgeEnergy, ite_mul]

lemma pointwise (hε : 0 < ε) (hp : 1 ≤ N * ε) (x : ZMod N → ℝ) (i : ZMod N) :
    x i^2 ≤ (mesh N ε).L2sq x + Latitude.east (fun i => x i^2) := by
  obtain ⟨b, -, hb⟩ := Finset.univ.exists_min_image (fun j => x j^2) Finset.univ_nonempty
  refine (Latitude.along_longitude (fun j => x j^2) i b).trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ N * ε * x b^2 := le_mul_of_one_le_left (sq_nonneg _) hp
    _ = ∑ _j : ZMod N, ε * x b^2 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j (Finset.mem_univ _)) hε.le

theorem nash (hε : 0 < ε) (hp : 1 ≤ N * ε) (x : ZMod N → ℝ) :
    let G := mesh N ε
    G.L2sq x ^ 3 ≤ 8 * G.L1 x ^ 4 * (G.energy x + G.L2sq x) := by
  let G := mesh N ε
  let A := G.L1 x
  let q := G.L2sq x
  let e := G.energy x
  let V := Latitude.east (fun i => x i^2)
  have hv : V^2 ≤ 4*q*e := by
    have h1 : 1^2 ≤ 1 * ε⁻¹ * ε := by field_simp; exact le_rfl
    have h := edge_square (valid N hε) (Equiv.addRight 1) (fun _ => 1) (fun _ => ε⁻¹)
      zero_le_one (fun _ => by positivity) (fun _ => h1) (fun _ => h1) x
    simpa only [V, Latitude.east, G, q, e, energy, Equiv.coe_addRight, one_mul, mul_one] using h
  have hg := valid N hε
  have hq : 0 ≤ q := hg.mass_nn fun _ => sq_nonneg _
  have he : 0 ≤ e := hg.energy_nn _
  have ha : 0 ≤ A := hg.mass_nn fun _ => abs_nonneg _
  change q^3 ≤ 8*A^4*(e+q)
  rcases hq.eq_or_lt with hz | hpos
  · rw [← hz]; norm_num; positivity
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun j => |x j|) Finset.univ_nonempty
  have hu : q ≤ A * |x j| := by
    unfold A q Mesh.L2sq Mesh.L1 Mesh.mass
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only
    rw [mul_assoc, ← sq_abs]
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ i)) (abs_nonneg _)) (hg.pos i).le
  have hu' : q^2 ≤ A^2 * (q+V) := by
    have h := pow_le_pow_left₀ hq hu 2
    rw [mul_pow, sq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pointwise hε hp x j) (sq_nonneg _))
  have hv' : (q+V)^2 ≤ 8*q*(e+q) := by linarith [sq_nonneg (q-V), sq_nonneg q]
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (q^2)^2 := by ring
    _ ≤ (A^2 * (q+V))^2 := pow_le_pow_left₀ (sq_nonneg _) hu' _
    _ = A^4 * (q+V)^2 := by ring
    _ ≤ A^4 * (8*q*(e+q)) := mul_le_mul_of_nonneg_left hv' (by positivity)
    _ = _ := by ring

theorem row (hε : 0 < ε) (hp : 1 ≤ N * ε) {t : ℝ} (ht : 0 < t) (i : ZMod N) :
    min t 1 * ((mesh N ε).L2sq ((mesh N ε).kernel t i))^2 ≤ 10 := by
  let G := mesh N ε
  let q := fun u => G.L2sq (G.kernel u i)
  let e := fun u => G.energy (G.kernel u i)
  let f := fun u => u * q u ^2
  have h := valid N hε
  have hd : ∀ u, HasDerivAt q (-2 * e u) u :=
    fun u => h.dissipation (x := fun v => G.kernel v i) (G.flow_deriv _ u)
  have hq : ∀ u, 0 ≤ q u := fun _ => h.mass_nn fun _ => sq_nonneg _
  have he : ∀ u, 0 ≤ e u := fun _ => h.energy_nn _
  have hm : Antitone q := antitone_of_deriv_nonpos
    (fun u => (hd u).differentiableAt) (fun u => by rw [(hd u).deriv]; nlinarith [he u])
  have hf (u : ℝ) : HasDerivAt f (q u ^ 2 - 4*u*q u*e u) u := by
    convert (hasDerivAt_id' u).mul ((hd u).pow 2) using 1
    simp only [Pi.pow_apply]
    ring
  let T := min t 1
  have hT : 0 < T := lt_min ht one_pos
  obtain ⟨u,hu,hmx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    (continuous_iff_continuousAt.mpr (fun u => (hf u).continuousAt)).continuousOn
  have hs : T * q t^2 ≤ f u := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hq t) (hm (min_le_left t 1)) 2) hT.le).trans (hmx (right_mem_Icc.mpr hT.le))
  refine hs.trans ?_
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0]; simp [f]
  rcases (hq u).eq_or_lt with hz | hz
  · simp [f, ← hz]
  have hd' := Mesh.slope_at_max (f := f) h0 hu.2 (fun _ h => hmx h) (hf u)
  have h1 : G.L1 (G.kernel u i) = 1 := by
    unfold Mesh.L1
    have hn : ∀ j, 0 ≤ G.kernel u i j := h.kernel_nn h0.le i
    simp only [abs_of_nonneg (hn _)]
    exact h.kernel_mass _ _
  have h2 : q u^3 ≤ 8 * (e u + q u) := by
    have hh : q u^3 ≤ 8 * G.L1 (G.kernel u i)^4 * (e u + q u) :=
      nash hε hp (G.kernel u i)
    simpa only [h1, one_pow, mul_one] using hh
  have h3 : 4 * u * e u ≤ q u := by
    apply le_of_mul_le_mul_right _ hz; linarith
  have h4 := mul_le_of_le_one_left hz.le (hu.2.trans (min_le_right t 1))
  apply le_of_mul_le_mul_right _ hz
  unfold f
  linarith [mul_le_mul_of_nonneg_left h2 h0.le]

theorem kernel_sup (hε : 0 < ε) (hp : 1 ≤ N * ε)
    {s : ℝ} (hs : 0 < s) (i j : ZMod N) :
    (mesh N ε).kernel s i j ≤ 5 * (1 + (sqrt s)⁻¹) := by
  let G := mesh N ε
  let t := s / 2
  have ht : 0 < t := half_pos hs
  have hr := sqrt_pos.mpr hs
  have h := valid N hε
  have hrow (a : ZMod N) : G.L2sq (G.kernel t a) ≤ 5 * (1 + (sqrt s)⁻¹) := by
    let q := G.L2sq (G.kernel t a)
    have hd : min t 1 * q^2 ≤ 10 := row hε hp ht a
    rcases le_total t 1 with hlo | hhi
    · rw [min_eq_left hlo] at hd
      have hu : q * sqrt s ≤ 5 := by
        apply le_of_sq_le_sq _ (by norm_num)
        rw [mul_pow, sq_sqrt hs.le]
        unfold t at hd
        linarith
      change q ≤ _
      rw [mul_add, ← div_eq_mul_inv]
      linarith [(le_div_iff₀ hr).mpr hu]
    · rw [min_eq_right hhi, one_mul] at hd
      have hu : q ≤ 5 := by nlinarith
      change q ≤ _
      linarith [inv_pos.mpr hr]
  have hl : G.kernel s i j = G.pair (G.kernel t i) (G.kernel t j) := by
    rw [show s = 2 * t by unfold t; ring]
    exact h.kernel_pair i j t
  change G.kernel s i j ≤ _
  rw [hl]
  have hb : 2 * G.pair (G.kernel t i) (G.kernel t j) ≤
      G.L2sq (G.kernel t i) + G.L2sq (G.kernel t j) := by
    simp only [Mesh.pair, Mesh.L2sq, Mesh.mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    linarith [mul_nonneg (h.pos k).le (sq_nonneg (G.kernel t i k - G.kernel t j k))]
  linarith [hrow i, hrow j]

end CircleHeat

end Ordered.Charts
