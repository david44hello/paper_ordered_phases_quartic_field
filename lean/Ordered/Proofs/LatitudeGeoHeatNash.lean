-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ChartsEnergy

/-! Nash inequality from an L² split at all scales between the mesh and a fixed scale. -/
@[expose] public section
noncomputable section
open Real
namespace Ordered.Charts.Mesh

variable {ι : Type*} [Fintype ι] {G : Mesh ι}

/-- Below the mesh scale the supremum of a function is bounded by its L¹ mass. -/
theorem Valid.sup_split (h : G.Valid) {a C : ℝ} (ha : 0 < a) (hw : ∀ i, a^3 ≤ C * G.w i)
    (v : ι → ℝ) : G.L2sq v ≤ C / a^3 * G.L1 v ^ 2 := by
  have h3 : 0 < a^3 := by positivity
  have hL : 0 ≤ G.L1 v := h.mass_nn fun _ => abs_nonneg _
  have hs : ∀ i, |v i| ≤ C / a^3 * G.L1 v := by
    intro i
    have hi : G.w i * |v i| ≤ G.L1 v := Finset.single_le_sum
      (f := fun i => G.w i * |v i|) (fun j _ => mul_nonneg (h.pos j).le (abs_nonneg _))
      (Finset.mem_univ i)
    have hC : 0 ≤ C := by
      by_contra! hc
      nlinarith [hw i, h.pos i]
    rw [div_mul_eq_mul_div, le_div_iff₀ h3]
    calc
      _ ≤ |v i| * (C * G.w i) := mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
      _ = C * (G.w i * |v i|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi hC
  calc
    G.L2sq v ≤ ∑ i, C / a^3 * G.L1 v * (G.w i * |v i|) := Finset.sum_le_sum fun i _ => by
      calc
        G.w i * v i ^ 2 = |v i| * (G.w i * |v i|) := by rw [← sq_abs]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hs i) (mul_nonneg (h.pos i).le (abs_nonneg _))
    _ = C / a^3 * G.L1 v * G.L1 v := by rw [← Finset.mul_sum]; rfl
    _ = _ := by ring

/-- The constant depends on K, C and the largest scale, not on the mesh. -/
theorem Valid.nash_of_scales (h : G.Valid) {a r₀ C K : ℝ} (ha : 0 < a) (hr : a ≤ r₀)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hw : ∀ i, a^3 ≤ C * G.w i)
    (hs : ∀ r, a ≤ r → r ≤ r₀ → ∀ v, G.L2sq v ≤ K * r^2 * G.energy v + K / r^3 * G.L1 v ^ 2) :
    G.Nash (32 * ((C+K) * √K^3 + K / r₀^3)^2) := by
  apply h.nash_of_split
  intro v t ht
  let s := √K
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsq : s^2 = K := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r₀ := ha.trans_le hr
  have hq : 0 ≤ G.L2sq v := h.mass_nn fun _ => sq_nonneg _
  have he := h.energy_nn v
  have hL := sq_nonneg (G.L1 v)
  have ht3 : 0 < t^3 := by positivity
  change _ ≤ t^2 * (G.energy v + G.L2sq v) + ((C+K) * s^3 + K / r₀^3) / t^3 * G.L1 v ^ 2
  have hsplit : ((C+K) * s^3 + K / r₀^3) / t^3 * G.L1 v ^ 2 =
      C * s^3 / t^3 * G.L1 v ^ 2 + K * s^3 / t^3 * G.L1 v ^ 2 + K / r₀^3 / t^3 * G.L1 v ^ 2 := by ring
  have n1 : 0 ≤ C * s^3 / t^3 * G.L1 v ^ 2 := by positivity
  have n2 : 0 ≤ K * s^3 / t^3 * G.L1 v ^ 2 := by positivity
  have n3 : 0 ≤ K / r₀^3 / t^3 * G.L1 v ^ 2 := by positivity
  have n4 : 0 ≤ t^2 * G.energy v := by positivity
  have n5 : 0 ≤ t^2 * G.L2sq v := by positivity
  rw [hsplit, mul_add]
  rcases lt_or_ge t (s*a) with h1 | h1
  · have hl := h.sup_split ha hw v
    have : C / a^3 * G.L1 v ^ 2 ≤ C * s^3 / t^3 * G.L1 v ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hL
      rw [div_le_div_iff₀ (by positivity) ht3, mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h1.le 3) hC
    linarith
  rcases le_or_gt t (s*r₀) with h2 | h2
  · have hl := hs (t/s) ((le_div_iff₀ hs0).mpr (by linarith)) ((div_le_iff₀ hs0).mpr (by linarith)) v
    have e1 : K * (t/s)^2 = t^2 := by rw [div_pow, hsq]; field_simp
    have e2 : K / (t/s)^3 = K * s^3 / t^3 := by rw [div_pow]; field_simp
    rw [e1, e2] at hl
    linarith
  rcases le_or_gt 1 t with h3 | h3
  · have : 1 * G.L2sq v ≤ t^2 * G.L2sq v := mul_le_mul_of_nonneg_right (one_le_pow₀ h3) hq
    linarith
  · have hl := hs r₀ hr le_rfl v
    have e1 : K * r₀^2 * G.energy v ≤ t^2 * G.energy v := by
      rw [← hsq, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2.le 2) he
    have e2 : K / r₀^3 * G.L1 v ^ 2 ≤ K / r₀^3 / t^3 * G.L1 v ^ 2 :=
      mul_le_mul_of_nonneg_right
        (le_div_self (by positivity) ht3 (pow_le_one₀ ht.le h3.le)) hL
    linarith

end Ordered.Charts.Mesh
end
