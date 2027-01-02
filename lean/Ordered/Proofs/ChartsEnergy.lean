-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsRing
public import Ordered.Proofs.ChartsNet

/-!
# Comparing the energies on the two graph families
Cubed Nash inequality,
weight comparison and bounds for sampled Lipschitz quartics.
-/

@[expose] public section
noncomputable section

open Real

namespace Ordered.Charts

namespace Mesh

variable {ι : Type*} [Fintype ι] (G : Mesh ι)

def mass (v : ι → ℝ) := ∑ i, G.w i * v i
def L1 (v : ι → ℝ) := G.mass (fun i => |v i|)
def L2sq (v : ι → ℝ) := G.mass (fun i => v i ^ 2)
def energy (v : ι → ℝ) := G.form v v

/-- The cube of the inequality in §16, avoiding fractional powers. -/
def Nash (C : ℝ) := ∀ v, G.L2sq v ^ 5 ≤ C * G.L1 v ^ 4 * (G.energy v + G.L2sq v) ^ 3

variable {G}

theorem Valid.mass_nn (h : G.Valid) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ G.mass v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.pos _).le (hv i)

theorem Valid.energy_nn (h : G.Valid) (v : ι → ℝ) : 0 ≤ G.energy v := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  rw [mul_assoc, ← sq]
  exact div_nonneg (mul_nonneg (h.nonneg i j) (sq_nonneg _)) (by norm_num)

/-- The heat split can be stated at time t². This optimizes it at half
the squared L² mass divided by the shifted energy. -/
theorem Valid.nash_of_split (h : G.Valid) {C : ℝ}
    (hs : ∀ v, ∀ t : ℝ, 0 < t → G.L2sq v ≤
      t^2 * (G.energy v + G.L2sq v) + C / t^3 * G.L1 v ^ 2) :
    G.Nash (32*C^2) := by
  intro v
  have hq : 0 ≤ G.L2sq v := h.mass_nn fun _ => sq_nonneg _
  have he := h.energy_nn v
  rcases hq.eq_or_lt with hz | hp
  · rw [← hz]
    norm_num
    positivity
  let E := G.energy v + G.L2sq v
  let t := sqrt (G.L2sq v / (2 * E))
  have hE : 0 < E := add_pos_of_nonneg_of_pos he hp
  have ht : 0 < t := by unfold t; positivity
  have hsq : t^2 = G.L2sq v / (2*E) := Real.sq_sqrt (by positivity)
  have hhalf : t^2 * (G.energy v + G.L2sq v) = G.L2sq v / 2 := by
    rw [hsq]; change G.L2sq v / (2*E) * E = _; field_simp
  have h₁ := hs v t ht
  rw [hhalf] at h₁
  have h₂ : G.L2sq v * t^3 ≤ 2 * C * G.L1 v ^ 2 := by
    have hl : G.L2sq v / 2 ≤ C / t^3 * G.L1 v ^ 2 := by linarith
    rw [div_mul_eq_mul_div] at hl
    linarith [(le_div_iff₀ (by positivity : 0 < t^3)).mp hl]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, hsq] at h₃
  change G.L2sq v ^ 5 ≤ _ * E ^ 3
  field_simp at h₃
  linarith

theorem Valid.mass_change (h : G.Valid) {f v : ι → ℝ} {l u : ℝ} (hl : 0 ≤ l)
    (hf : ∀ i, l ≤ f i ∧ f i ≤ u) (hv : ∀ i, 0 ≤ v i) :
    l^3 * G.mass v ≤ (G.change f).mass v ∧ (G.change f).mass v ≤ u^3 * G.mass v := by
  simp only [mass, Finset.mul_sum, ← mul_assoc]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl (hf i).1 3) (h.pos _).le) (hv i)
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hl.trans (hf i).1) (hf i).2 3) (h.pos _).le) (hv i)

theorem Valid.energy_change (h : G.Valid) {f : ι → ℝ} {l u : ℝ} (hl : 0 ≤ l)
    (hu : 0 ≤ u) (hf : ∀ i, l ≤ f i ∧ f i ≤ u) (v : ι → ℝ) :
    l * G.energy v ≤ (G.change f).energy v ∧ (G.change f).energy v ≤ u * G.energy v := by
  simp only [energy, form, Mesh.change, Finset.mul_sum]
  have aux (i j : ι) (r : ℝ) :
      r * (G.c i j * (v i - v j) * (v i - v j) / 2) =
      r * G.c i j * (v i - v j) ^ 2 / 2 := by ring
  have lo (i j : ι) : l ≤ sqrt (f i * f j) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul (hf i).1 (hf j).1 hl (hl.trans (hf i).1))
  have up (i j : ι) : sqrt (f i * f j) ≤ u :=
    Real.sqrt_le_iff.mpr ⟨hu, by
      rw [sq]
      exact mul_le_mul (hf i).2 (hf j).2 (hl.trans (hf j).1) hu⟩
  constructor
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [aux, mul_assoc (sqrt _ * G.c i j), ← sq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (lo i j) (h.nonneg ..)) (sq_nonneg _)) (by norm_num)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [aux, mul_assoc (sqrt _ * G.c i j), ← sq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (up i j) (h.nonneg ..)) (sq_nonneg _)) (by norm_num)

/-- The same constant works at all mesh sizes with the same bounds on f. -/
theorem Valid.nash_change (h : G.Valid) {f : ι → ℝ} {l u C : ℝ} (hl : 0 < l)
    (hu : 0 ≤ u) (hf : ∀ i, l ≤ f i ∧ f i ≤ u) (hC : 0 ≤ C) (hn : G.Nash C) :
    (G.change f).Nash ((u^3)^5 * C / ((l^3)^4 * min l (l^3)^3)) := by
  intro v
  let a := min l (l^3)
  let H := G.change f
  have ha : 0 < a := by unfold a; positivity
  have hH : H.Valid := h.change (fun i => hl.trans_le (hf i).1)
  have hq : 0 ≤ G.L2sq v := h.mass_nn fun _ => sq_nonneg _
  have hb : 0 ≤ H.L2sq v := hH.mass_nn fun _ => sq_nonneg _
  have hc : 0 ≤ G.L1 v := h.mass_nn fun _ => abs_nonneg _
  have hd : 0 ≤ H.L1 v := hH.mass_nn fun _ => abs_nonneg _
  have he := h.energy_nn v
  have hi := hH.energy_nn v
  have hsq : l^3 * G.L2sq v ≤ H.L2sq v ∧ H.L2sq v ≤ u^3 * G.L2sq v :=
    h.mass_change hl.le hf (fun _ => sq_nonneg _)
  have h1 : l^3 * G.L1 v ≤ H.L1 v := (h.mass_change hl.le hf (fun _ => abs_nonneg _)).1
  have h2 : a * (G.energy v + G.L2sq v) ≤ H.energy v + H.L2sq v := by
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left ..) he).trans
      (h.energy_change hl.le hu hf v).1)
      ((mul_le_mul_of_nonneg_right (min_le_right ..) hq).trans hsq.1)
  let C' := (u^3)^5 * C / ((l^3)^4 * a^3)
  have hC' : 0 ≤ C' := by unfold C'; positivity
  calc
    _ ≤ (u^3 * G.L2sq v)^5 := pow_le_pow_left₀ hb hsq.2 _
    _ ≤ (u^3)^5 * (C * G.L1 v ^ 4 * (G.energy v + G.L2sq v) ^ 3) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hn v) (by positivity)
    _ = C' * (l^3 * G.L1 v)^4 * (a * (G.energy v + G.L2sq v))^3 := by
      unfold C'; field_simp
    _ ≤ C' * H.L1 v^4 * (H.energy v + H.L2sq v)^3 := by gcongr

end Mesh

namespace Net

variable {X : Type*} [MetricSpace X] {h : ℝ} {seed : Set X}

/-- The geometric face estimate for the Lipschitz Dirichlet cost. -/
theorem lipschitz_energy (N : Net h seed) (vol area : Set X → ℝ) (ha : ∀ S, 0 ≤ area S)
    (k : N.centers → ℝ) {L : ℝ}
    (hk : ∀ i j, |k i - k j| ≤ L * dist (i : X) (j : X)) :
    (N.mesh vol area).energy k ≤ L^2 *
      (∑ i : N.centers, ∑ j : N.centers, area (N.cell i ∩ N.cell j) * dist (i:X) (j:X) / 2) := by
  simp only [Mesh.energy, Mesh.form, mesh, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hd : 0 ≤ dist (i : X) (j : X) := dist_nonneg
  rw [mul_assoc, ← sq]
  calc
    _ ≤ area (N.cell i ∩ N.cell j) / dist (i:X) (j:X) *
        (L * dist (i:X) (j:X))^2 / 2 := by
      have hs := pow_le_pow_left₀ (abs_nonneg _) (hk i j) 2
      rw [sq_abs] at hs
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (div_nonneg (ha _) hd)) (by norm_num)
    _ = _ := by
      rcases hd.eq_or_lt with h0 | h0
      · simp [← h0]
      · field_simp

end Net

namespace Mesh

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
  {G : Mesh ι} (σ : Equiv.Perm τ) {ε : ℝ}

/-- A quartic depending only on time has no spatial Dirichlet cost. -/
theorem product_energy (G : Mesh ι) (k : τ → ℝ) :
    (G.product σ ε).energy (fun x => k x.1) =
    ∑ t, ∑ i, G.w i / ε * ((k t - k (σ t))^2 + (k t - k (σ.symm t))^2) / 2 := by
  classical
  simp only [energy, form]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  have he : ∀ a : τ, ∀ j : ι,
      (G.product σ ε).c (t,i) (a,j) * (k t - k a) * (k t - k a) / 2 =
      if i = j then
        (if a = σ t then G.w i / ε * (k t - k a)^2 / 2 else 0) +
        (if a = σ.symm t then G.w i / ε * (k t - k a)^2 / 2 else 0) else 0 := by
    intro a j
    have hs : t = σ a ↔ a = σ.symm t := by rw [eq_comm, Equiv.eq_symm_apply]
    simp only [product, hs, show σ t = a ↔ a = σ t from eq_comm]
    by_cases ht : t = a
    · simp [ht]
    · simp only [ite_eq_right ht, zero_add]
      split_ifs <;> ring
  rw [Fintype.sum_prod_type]
  simp only [he]
  simp [Finset.sum_add_distrib]
  ring

theorem time_energy (h : G.Valid) (hε : 0 < ε) (k : τ → ℝ) {L : ℝ}
    (hk : ∀ t, |k t - k (σ t)| ≤ L * ε) :
    (G.product σ ε).energy (fun x => k x.1) ≤
      L ^ 2 * ∑ i, (G.product σ ε).w i := by
  rw [product_energy, Fintype.sum_prod_type]
  simp only [product, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hk t) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (hk (σ.symm t)) 2
  rw [sq_abs] at h1
  rw [Equiv.apply_symm_apply, abs_sub_comm, sq_abs] at h2
  have hi := h.pos i
  calc
    _ ≤ G.w i / ε * ((L*ε)^2 + (L*ε)^2) / 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)) (by norm_num)
    _ = _ := by field_simp; ring

end Mesh

namespace Physical

theorem ring_volume (P : Physical) {n m N : ℕ} [NeZero m] [NeZero N] (hn : 0 < n) :
    (∑ i, (P.ring n m N).w i) = P.period * (4 * Real.pi * P.R ^ 2) := by
  rw [Fintype.sum_prod_type]
  simp only [ring, Mesh.product, ← Finset.mul_sum, Latitude.sphere_volume _ hn,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  field_simp

theorem ring_energy (P : Physical) {n m N : ℕ} [NeZero m] [NeZero N] (hn : 0 < n)
    (k f : ZMod N → ℝ) {L l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hf : ∀ i, l ≤ f i ∧ f i ≤ u) (hk : ∀ t, |k t - k (t+1)| ≤ L * (P.period / N)) :
    ((P.ring n m N).change (fun x => f x.1)).energy (fun x => k x.1) ≤
      u * (L^2 * (P.period * (4 * Real.pi * P.R^2))) := by
  rw [← P.ring_volume (m := m) (N := N) hn]
  refine ((P.ring_valid n m N).energy_change hl hu (fun x => hf x.1) _).2.trans ?_
  exact mul_le_mul_of_nonneg_left (Mesh.time_energy (Equiv.addRight (1 : ZMod N))
    (Latitude.sphere_valid P.radius_pos n m)
    (div_pos P.period_pos (Nat.cast_pos.mpr (NeZero.pos N))) k hk) hu

end Physical

end Ordered.Charts
