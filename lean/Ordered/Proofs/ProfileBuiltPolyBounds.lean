-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolyAverage

/-! (cr:pr) and (cr:gradient): the two polynomial terms, their coefficient derivatives and the gradient of the mixed term, for every random configuration with the bounds of `Rough`. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

variable {c : ℝ} {c' : ℕ → ℝ}

/-- Averaged norms pass through a kernel with bounded rows and weighted columns. -/
theorem Avg.through {q : ℕ} {n p : ℤ} {l : ℕ} {f : Field c c'} (hf : Avg q n l f) (hq : 1 ≤ q)
    {N : Kern c c'} (hN : ∀ I i j, 0 ≤ N I i j) {D : ℝ} (hD : 0 ≤ D)
    (h₁ : ∀ I i, ∑ j, I.G.w j * N I i j ≤ D*I.τ^p)
    (h₂ : ∀ I j, ∑ i, I.G.w i * I.v i * N I i j ≤ D*I.τ^p*I.v j) :
    Avg q (p+n) l (fun I z i => Weighted.act I.G.w (N I) (f I z) i) := by
  obtain ⟨d,hd,h⟩ := hf.2
  have hm : ∀ I i, AEStronglyMeasurable (fun z => Weighted.act I.G.w (N I) (f I z) i) I.P := fun I i =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hf.1 I j).const_mul _
  refine ⟨hm,D*d,by positivity,fun I => ?_⟩
  obtain ⟨m,rfl⟩ : ∃ m, q = m+1 := ⟨q-1,by omega⟩
  have hτ : 0 < I.τ^p := zpow_pos I.τ_pos _
  have hM := I.hs.weight.mass_pos
  let R := ENNReal.ofReal (D*I.τ^p)
  let a : Fin I.k → Fin I.k → ℝ≥0∞ := fun i j => ENNReal.ofReal (I.G.w j * N I i j)
  let ρ : Fin I.k → ℝ≥0∞ := fun i => ENNReal.ofReal (I.G.w i * I.v i / I.M)
  let y : Fin I.k → ℝ≥0∞ := fun j => eLpNorm (fun z => f I z j) (m+1:ℕ) I.P
  have hw : ∀ i j, 0 ≤ I.G.w j * N I i j := fun i j => mul_nonneg (I.G.weight j) (hN I i j)
  have hrow : ∀ i, ∑ j, a i j ≤ R := fun i => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hw i j]
    exact ENNReal.ofReal_le_ofReal (h₁ I i)
  have hcol : ∀ j, ∑ i, ρ i * a i j ≤ R * ρ j := fun j => by
    have e : ∑ i, ρ i * a i j = ENNReal.ofReal (I.G.w j / I.M * ∑ i, I.G.w i * I.v i * N I i j) := by
      rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg
        (div_nonneg (I.G.weight j) hM.le) (mul_nonneg (mul_nonneg (I.G.weight i) (I.v_pos i).le) (hN I i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ENNReal.ofReal_mul (I.mean_nonneg i)]
      congr 1
      ring
    rw [e,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (h₂ I j)
      (div_nonneg (I.G.weight j) hM.le)).trans_eq ?_)
    ring
  have hy : ∀ i, eLpNorm (fun z => Weighted.act I.G.w (N I) (f I z) i) (m+1:ℕ) I.P ≤ ∑ j, a i j * y j := by
    intro i
    have e : (fun z => Weighted.act I.G.w (N I) (f I z) i) =
        ∑ j, (I.G.w j * N I i j) • fun z => f I z j := by
      funext z; simp [Weighted.act,Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le (by exact_mod_cast hq)).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [eLpNorm_const_smul,Real.eNorm_of_nonneg (hw i j)]
  have hj : ∀ i, (∑ j, a i j * y j)^(m+1) ≤ R^m * ∑ j, a i j * y j^(m+1) := by
    intro i
    have h := ENNReal.inner_le_weight_mul_Lp_of_nonneg Finset.univ (p := ((m+1:ℕ):ℝ))
      (by exact_mod_cast hq) (a i) y
    have hp : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
    have h' := ENNReal.rpow_le_rpow h (by positivity : (0:ℝ) ≤ ((m+1:ℕ):ℝ))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp,ENNReal.rpow_one,sub_mul,inv_mul_cancel₀ hp,one_mul] at h'
    have e : ((m+1:ℕ):ℝ)-1 = (m:ℝ) := by push_cast; ring
    rw [e] at h'
    simp only [ENNReal.rpow_natCast] at h'
    exact h'.trans (mul_le_mul_left (pow_le_pow_left (hrow i) m) _)
  calc
    _ ≤ ∑ i, ρ i * (R^m * ∑ j, a i j * y j^(m+1)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_right ((pow_le_pow_left (hy i) _).trans (hj i)) _
    _ = R^m * ∑ j, y j^(m+1) * ∑ i, ρ i * a i j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ R^m * ∑ j, y j^(m+1) * (R * ρ j) :=
      mul_le_mul_right (Finset.sum_le_sum fun j _ => mul_le_mul_right (hcol j) _) _
    _ = R^(m+1) * ∑ j, ρ j * y j^(m+1) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ R^(m+1) * ENNReal.ofReal (d * (I.τ^n * ell I.t^l))^(m+1) := mul_le_mul_right (h I) _
    _ = _ := by
      rw [← mul_pow,← ENNReal.ofReal_mul (mul_nonneg hD hτ.le),zpow_add₀ I.τ_pos.ne']
      congr 2
      ring

theorem Avg.act_H {q : ℕ} {n : ℤ} {l : ℕ} {f : Field c c'} (hf : Avg q n l f) (hq : 1 ≤ q) :
    Avg q (-8+n) l (fun I z i => Weighted.act I.G.w (kerH I) (f I z) i) := by
  obtain ⟨h₀,D,hD,h⟩ := row_kerH (c := c) (c' := c')
  refine hf.through hq h₀ hD (fun I i => ?_) (fun I j => ?_)
  · have := h I i 0 (by norm_num)
    simpa [Weighted.act] using this
  · have := h I j 1 le_rfl
    simp only [pow_one,pow_zero,mul_one] at this
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun i _ => by
      rw [show kerH I i j = kerH I j i from sq_symm I.heat j i]; ring

theorem Avg.act_H_over {q : ℕ} {n : ℤ} {l : ℕ} {f : Field c c'}
    (hf : Avg q n l (fun I z i => f I z i / I.v i)) (hq : 1 ≤ q) :
    Avg q (-8+n) l (fun I z i => Weighted.act I.G.w (kerH I) (f I z) i / I.v i) := by
  obtain ⟨h₀,D,hD,h⟩ := row_kerH (c := c) (c' := c')
  refine (hf.through (N := fun I i j => kerH I i j * I.v j / I.v i) hq (fun I i j => div_nonneg
    (mul_nonneg (h₀ I i j) (I.v_pos j).le) (I.v_pos i).le) hD (fun I i => ?_) (fun I j => ?_)).congr ?_
  · have := h I i 1 le_rfl
    simp only [pow_one,pow_zero,mul_one] at this
    rw [← div_le_iff₀ (I.v_pos i)] at this
    refine le_trans (le_of_eq ?_) this
    unfold Weighted.act
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have := h I j 0 (by norm_num)
    simp only [pow_zero,mul_one] at this
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right this (I.v_pos j).le)
    unfold Weighted.act
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (I.v_pos i).ne'
    rw [show kerH I i j = kerH I j i from sq_symm I.heat j i]
    field_simp
  · intro I z i
    unfold Weighted.act
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (I.v_pos j).ne'
    field_simp

/-- The averaged norm in the form used by the flow. -/
theorem Avg.moment {q : ℕ} {n : ℤ} {l : ℕ} {f : Field c c'} (hf : Avg q n l f) (hq : q ≠ 0) :
    ∃ d, 0 ≤ d ∧ ∀ (I : Input c c') (b : ℝ), d*(I.τ^n * ell I.t^l) ≤ b →
      Moment I.G I.v I.P I.M q (f I) b := by
  obtain ⟨d,hd,h⟩ := hf.2
  refine ⟨d,hd,fun I b hb => ?_⟩
  have hX : 0 ≤ d*(I.τ^n * ell I.t^l) := mul_nonneg hd (I.scale_pos n l).le
  have hM := I.hs.weight.mass_pos
  have hρ : ∀ i, 0 < I.G.w i * I.v i / I.M := fun i =>
    div_pos (mul_pos (I.heat.hω i) (I.v_pos i)) hM
  have hfin : ∀ i, eLpNorm (fun z => f I z i) q I.P < ∞ := by
    intro i
    have h₁ : ENNReal.ofReal (I.G.w i * I.v i / I.M) * eLpNorm (fun z => f I z i) q I.P^q < ∞ :=
      (Finset.single_le_sum (f := fun i => ENNReal.ofReal (I.G.w i * I.v i / I.M) *
        eLpNorm (fun z => f I z i) q I.P^q) (fun _ _ => bot_le) (Finset.mem_univ i)).trans_lt
          ((h I).trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
    by_contra hh
    rw [not_lt,top_le_iff] at hh
    rw [hh,ENNReal.top_pow hq,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hρ i)).ne'] at h₁
    exact lt_irrefl _ h₁
  have hi : ∀ i, Integrable (fun z => |f I z i|^q) I.P := fun i => by
    have hL : MemLp (fun z => f I z i) q I.P :=
      (memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hq)).mpr (hfin i)
    simpa only [Real.norm_eq_abs] using hL.integrable_norm_pow hq
  refine ⟨hX.trans hb,hi,?_⟩
  have hh := h I
  have e : ∑ i, ENNReal.ofReal (I.G.w i * I.v i / I.M) * eLpNorm (fun z => f I z i) q I.P^q =
      ENNReal.ofReal (I.M⁻¹ * ∑ i, I.G.w i * I.v i * ∫ z, |f I z i|^q ∂I.P) := by
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr hM.le)
      (mul_nonneg (mul_nonneg (I.G.weight i) (I.v_pos i).le) (integral_nonneg fun z => by positivity))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_pow_integral hq (hf.1 I i) (hi i),← ENNReal.ofReal_mul (hρ i).le]
    congr 1
    ring
  rw [e,← ENNReal.ofReal_pow hX,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
  exact hh.trans (pow_le_pow_left₀ hX hb q)

/-- The three orders used in the collar bound, with one constant. -/
theorem moments_three {n : ℤ} {l : ℕ} {f : Field c c'} (hf : ∀ q, 2 ≤ q → 2*q ≤ 16 → Avg q n l f) :
    ∃ d, 0 ≤ d ∧ ∀ q ∈ ({2,4,8} : Finset ℕ), ∀ (I : Input c c') (b : ℝ),
      d*(I.τ^n * ell I.t^l) ≤ b → Moment I.G I.v I.P I.M q (f I) b := by
  obtain ⟨d₁,h₁,H₁⟩ := (hf 2 (by norm_num) (by norm_num)).moment (by norm_num)
  obtain ⟨d₂,h₂,H₂⟩ := (hf 4 (by norm_num) (by norm_num)).moment (by norm_num)
  obtain ⟨d₃,h₃,H₃⟩ := (hf 8 (by norm_num) (by norm_num)).moment (by norm_num)
  refine ⟨d₁+d₂+d₃,by positivity,fun q hq I b hb => ?_⟩
  have hp := (I.scale_pos n l).le
  have a₁ := mul_nonneg h₁ hp
  have a₂ := mul_nonneg h₂ hp
  have a₃ := mul_nonneg h₃ hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact H₁ I b (by linarith)
  · exact H₂ I b (by linarith)
  · exact H₃ I b (by linarith)

end Ordered.Profile.Built.Poly
end
