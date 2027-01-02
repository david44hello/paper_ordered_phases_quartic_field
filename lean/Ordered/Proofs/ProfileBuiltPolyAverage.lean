-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolyAlgebra

/-! The cubic increments in the averaged norms: for the field itself and for a field after the squared propagator. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

variable {c : ℝ} {c' : ℕ → ℝ}

/-- Moments of the differences of a tame field. -/
theorem Tame.moments {n : ℤ} {y : Field c c'} (hy : Tame n 0 0 y) {q : ℕ} (hq : q ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ I i j, Integrable (fun z => |y I z i - y I z j|^q) I.P ∧
      (∫ z, |y I z i - y I z j|^q ∂I.P) ≤ C*(I.τ^n)^q := by
  obtain ⟨d,hd,h⟩ := hy.2 q
  refine ⟨(2*d)^q,by positivity,fun I i j => ?_⟩
  have hτ : 0 < I.τ^n := zpow_pos I.τ_pos _
  have hm : AEStronglyMeasurable (fun z => y I z i - y I z j) I.P := (hy.1 I i).sub (hy.1 I j)
  have hs : ∀ i, eLpNorm (fun z => y I z i) q I.P ≤ ENNReal.ofReal (d*I.τ^n) := fun i => by
    simpa [Input.size] using h I i
  have hb : eLpNorm (fun z => y I z i - y I z j) q I.P ≤ ENNReal.ofReal (2*d*I.τ^n) := by
    refine (eLpNorm_sub_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq)).trans
      ((add_le_add (hs i) (hs j)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hi : Integrable (fun z => |y I z i - y I z j|^q) I.P := by
    have hL : MemLp (fun z => y I z i - y I z j) q I.P :=
      (memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hq)).mpr (hb.trans_lt ENNReal.ofReal_lt_top)
    simpa only [Real.norm_eq_abs] using hL.integrable_norm_pow hq
  refine ⟨hi,?_⟩
  have hh := pow_le_pow_left hb q
  rw [norm_pow_integral hq hm hi,← ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity),mul_pow] at hh
  exact hh

/-- The increments gain at short heat times. -/
def Gains (ρ : Coeff c c') (n : ℤ) (y : Field c c') : Prop := ∃ C, 0 ≤ C ∧ ∀ I : Input c c', ∀ s > 0,
  ∑ i, ∑ j, I.G.w i * ρ I i / I.M * (I.G.w j * I.T s i j) * ∫ z, |y I z i - y I z j|^2 ∂I.P ≤
    C*(I.τ^n)^2*(Real.exp (s/8) * gain s I.t)

theorem cub_measurable {n : ℤ} {m : ℕ} {y : Field c c'} (hy : Tame n m 0 y) (e : Kern c c') (I : Input c c')
    (i : Fin I.k) : AEStronglyMeasurable (fun z => cub e y I z i) I.P :=
  Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    ((((hy.1 I i).sub (hy.1 I j)).const_mul _).const_mul _).const_mul _

/-- Pointwise domination of the cubic increment. -/
theorem cub_le {y : Field c c'} {e : Kern c c'} (I : Input c c') (z : I.Ω) (i : Fin I.k) {D : ℝ}
    (hD : 0 ≤ D) {f : Fin I.k → ℝ} (hf : ∀ j, 0 ≤ f j)
    (h : ∀ j, |e I i j| * |y I z i - y I z j| ≤ D*f j) :
    ENNReal.ofReal |cub e y I z i| ≤ ENNReal.ofReal D *
      ∑ j, ENNReal.ofReal (I.G.w j * freeResolvent I.T I.t i j^3) * ENNReal.ofReal (f j) := by
  have hK : ∀ j, 0 ≤ I.G.w j * freeResolvent I.T I.t i j^3 := fun j =>
    mul_nonneg (I.G.weight j) (pow_nonneg (freeResolvent_nonneg I.heat i j) 3)
  have e₁ : ENNReal.ofReal D * ∑ j, ENNReal.ofReal (I.G.w j * freeResolvent I.T I.t i j^3) *
      ENNReal.ofReal (f j) = ENNReal.ofReal (D*∑ j, I.G.w j * freeResolvent I.T I.t i j^3 * f j) := by
    rw [ENNReal.ofReal_mul hD,ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hK j) (hf j)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (hK j)).symm
  rw [e₁]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (I.G.weight j),
    abs_of_nonneg (pow_nonneg (freeResolvent_nonneg I.heat i j) 3)]
  have := mul_le_mul_of_nonneg_left (h j) (hK j)
  linarith

/-- The cubic increment in the norm of order q, with the ratio of the two weights. -/
theorem avg_cub {n : ℤ} {y : Field c c'} (hy : Tame n 0 0 y) (hg : Gains (fun I => I.v) n y)
    {e : Kern c c'} (he : ∃ D, 0 ≤ D ∧ ∀ I i j, |e I i j| ≤ D*(1+I.v j/I.v i)) {q : ℕ}
    (hq : 2 ≤ q) (hq' : 2*q ≤ 16) : Avg q n 0 (cub e y) := by
  obtain ⟨C₁,hC₁,h₁⟩ := hy.moments (q := 2*q-2) (by omega)
  obtain ⟨_,_,h₂⟩ := hy.moments (q := q) (by omega)
  obtain ⟨_,_,h₃⟩ := hy.moments (q := 2) (by omega)
  obtain ⟨C₂,hC₂,h₄⟩ := hg
  obtain ⟨D,hD,he⟩ := he
  obtain ⟨d,hd,H⟩ := cubic_ratio c (max C₁ C₂) q hq hq'
  refine ⟨cub_measurable hy e,D*d,by positivity,fun I => ?_⟩
  have hτ : 0 < I.τ^n := zpow_pos I.τ_pos _
  have hh := H I.heat I.ht I.v_pos I.slow I.hs.weight.mass I.hs.weight.mass_pos I.P (y I)
    (hy.1 I) (I.τ^n) hτ (fun i j => ⟨(h₁ I i j).1,(h₂ I i j).1,(h₃ I i j).1⟩)
    (fun i j => (h₁ I i j).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun s hs => (h₄ I s hs).trans (by
      have := (gain_pos hs I.ht).1
      gcongr
      exact le_max_right _ _))
  have hq₀ : q ≠ 0 := by omega
  calc
    _ ≤ ∑ i, ENNReal.ofReal (I.G.w i * I.v i / I.M) * (ENNReal.ofReal D^q *
        ∫⁻ z, (∑ j, ENNReal.ofReal (I.G.w j * freeResolvent I.T I.t i j^3) *
          ENNReal.ofReal ((1+I.v j/I.v i)*|y I z i - y I z j|))^q ∂I.P) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _
      rw [norm_pow hq₀ (cub_measurable hy e I i),← lintegral_const_mul' _ _
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      refine lintegral_mono fun z => ?_
      rw [← mul_pow]
      refine pow_le_pow_left ?_ q
      have := cub_le (y := y) (e := e) I z i hD (f := fun j => (1+I.v j/I.v i)*|y I z i - y I z j|)
        (fun j => mul_nonneg (add_nonneg zero_le_one (div_nonneg (I.v_pos j).le (I.v_pos i).le)) (abs_nonneg _))
        (fun j => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (he I i j) (abs_nonneg _))
      exact this
    _ = ENNReal.ofReal D^q * ∑ i, ENNReal.ofReal (I.G.w i * I.v i / I.M) *
        ∫⁻ z, (∑ j, ENNReal.ofReal (I.G.w j * freeResolvent I.T I.t i j^3) *
          ENNReal.ofReal ((1+I.v j/I.v i)*|y I z i - y I z j|))^q ∂I.P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ENNReal.ofReal D^q * ENNReal.ofReal (d*I.τ^n)^q := mul_le_mul_right hh _
    _ = _ := by
      rw [← mul_pow,← ENNReal.ofReal_mul hD,pow_zero,mul_one,mul_assoc]

/-- The cubic increment of a field of the size of the weight, divided by the weight. -/
theorem avg_cub_over {n : ℤ} {y : Field c c'} (hy : Tame n 0 0 y)
    (hg : Gains (fun I i => (I.v i)⁻¹) n y) {e : Kern c c'}
    (he : ∃ D, 0 ≤ D ∧ ∀ I i j, |e I i j| ≤ D) : Avg 2 n 0 (fun I z i => cub e y I z i / I.v i) := by
  obtain ⟨_,_,h₃⟩ := hy.moments (q := 2) (by omega)
  obtain ⟨C,hC,h₄⟩ := hg
  obtain ⟨D,hD,he⟩ := he
  obtain ⟨d,hd,H⟩ := cubic_plain c C
  have hm : ∀ I i, AEStronglyMeasurable (fun z => cub e y I z i / I.v i) I.P := fun I i => by
    simp only [div_eq_mul_inv]
    exact (cub_measurable hy e I i).mul_const _
  refine ⟨hm,D*d,by positivity,fun I => ?_⟩
  have hτ : 0 < I.τ^n := zpow_pos I.τ_pos _
  have hM := I.hs.weight.mass_pos
  have hh := H I.heat I.ht (ρ := fun i => I.G.w i * (I.v i)⁻¹ / I.M)
    (fun i => div_nonneg (mul_nonneg (I.G.weight i) (inv_nonneg.mpr (I.v_pos i).le)) hM.le)
    I.P (y I) (hy.1 I) (I.τ^n) hτ (fun i j => (h₃ I i j).1) (h₄ I)
  calc
    _ ≤ ∑ i, ENNReal.ofReal D^2 * (ENNReal.ofReal (I.G.w i * (I.v i)⁻¹ / I.M) *
        ∫⁻ z, (∑ j, ENNReal.ofReal (I.G.w j * freeResolvent I.T I.t i j^3) *
          ENNReal.ofReal |y I z i - y I z j|)^2 ∂I.P) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hv := I.v_pos i
      have hvi := inv_pos.mpr hv
      have e₁ : ENNReal.ofReal (I.G.w i * I.v i / I.M) =
          ENNReal.ofReal (I.G.w i * (I.v i)⁻¹ / I.M) * ENNReal.ofReal (I.v i)^2 := by
        rw [← ENNReal.ofReal_pow hv.le,← ENNReal.ofReal_mul (div_nonneg
          (mul_nonneg (I.G.weight i) hvi.le) hM.le)]
        congr 1
        field_simp
      rw [e₁,norm_pow two_ne_zero (hm I i),mul_assoc,mul_left_comm (ENNReal.ofReal D^2)]
      refine mul_le_mul_right ?_ _
      rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
        ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      refine lintegral_mono fun z => ?_
      rw [← mul_pow,← mul_pow]
      refine pow_le_pow_left ?_ 2
      have := cub_le (y := y) (e := e) I z i hD (f := fun j => |y I z i - y I z j|)
        (fun j => abs_nonneg _)
        (fun j => mul_le_mul_of_nonneg_right (he I i j) (abs_nonneg _))
      refine le_trans (le_of_eq ?_) this
      rw [← ENNReal.ofReal_mul hv.le,abs_div,abs_of_pos hv,mul_div_cancel₀ _ hv.ne']
    _ ≤ ENNReal.ofReal D^2 * ENNReal.ofReal (d*I.τ^n)^2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_right hh _
    _ = _ := by
      rw [← mul_pow,← ENNReal.ofReal_mul hD,pow_zero,mul_one,mul_assoc]

/-- (cr:Xi) in the present form. -/
theorem gains_x : Gains (fun I : Input c c' => I.v) 1 (fun I => I.x) := by
  refine ⟨|c' 0|,abs_nonneg _,fun I s hs => ?_⟩
  have h := I.hx.increments s hs
  have hg := (gain_pos hs I.ht).1
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sq_abs]
    ring
  · rw [I.τ_sqrt,zpow_one]
    have : 0 ≤ Real.exp (s/8) * I.τ^2 * gain s I.t := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self (c' 0)) this
    change c' 0 * Real.exp (s/8) * I.τ^2 * gain s I.t ≤ _
    linarith

/-- (cr:inc): a field after the squared propagator gains at short heat times. -/
theorem gains_H {ρ : Coeff c c'} (hρ : ∀ I, Slow I.L (ρ I)) {f : Field c c'} {m : ℕ} (hf : Tame 3 m 0 f)
    (hb : ∀ I : Input c c', ∀ i, ρ I i * (I.v i^m)^2 = I.v i) :
    Gains ρ (-5) (fun I z => Weighted.act I.G.w (kerH I) (f I z)) := by
  obtain ⟨d,hd,h⟩ := hf.2 2
  refine ⟨144*d^2,by positivity,fun I s hs => ?_⟩
  have hM := I.hs.weight.mass_pos
  have hg := (gain_pos hs I.ht).1
  have hτ := I.τ_pos
  have hL : ∀ i, MemLp (fun z => f I z i) 2 I.P := fun i =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((h I i).trans_lt ENNReal.ofReal_lt_top)
  have hi : ∀ i, Integrable (fun z => f I z i^2) I.P := fun i => (hL i).integrable_sq
  have hsize : ∀ i, (∫ z, f I z i^2 ∂I.P) ≤ (d*(I.τ^3*I.v i^m))^2 := fun i => by
    have a := pow_le_pow_left (h I i) 2
    have b : Integrable (fun z => |f I z i|^2) I.P := by simpa only [sq_abs] using hi i
    have hv := I.v_pos i
    rw [norm_pow_integral two_ne_zero (hf.1 I i) b,← ENNReal.ofReal_pow (mul_nonneg hd (I.size_pos _ _ _ i).le),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at a
    simp only [sq_abs] at a
    refine a.trans_eq ?_
    unfold Input.size
    rw [pow_zero,mul_one]
    norm_cast
  let y : I.Ω → Fin I.k → ℝ := fun z => Weighted.act I.G.w (kerH I) (f I z)
  have hyL : ∀ i, MemLp (fun z => y z i) 2 I.P := fun i =>
    memLp_finsetSum _ fun j _ => (hL j).const_mul _
  have hyi : ∀ i j, Integrable (fun z => (y z i - y z j)^2) I.P := fun i j =>
    ((hyL i).sub (hyL j)).integrable_sq
  have hE : Integrable (fun z => Weighted.energy I.G.w (ρ I) (f I z)) I.P :=
    integrable_finsetSum _ fun i _ => (hi i).const_mul _
  have hinc : Integrable (fun z => Weighted.increment I.G.w (ρ I) (I.T s) (y z)) I.P := by
    unfold Weighted.increment Scale.pair
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hyi i j).const_mul _).const_mul _
  have key := integral_mono hinc (hE.const_mul
    (144*Real.exp (s/8)*min 1 (Real.sqrt (s*I.t))*(I.t⁻¹)^4)) fun z =>
      increment_sq I.heat I.ht (hρ I) hs (f I z)
  have henergy : (∫ z, Weighted.energy I.G.w (ρ I) (f I z) ∂I.P) ≤ d^2*I.τ^6*I.M := by
    unfold Weighted.energy
    rw [integral_finsetSum _ fun i _ => (hi i).const_mul _,I.hs.weight.mass,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hsize i) (mul_nonneg (I.G.weight i) (hρ I i).1)).trans_eq ?_
    have := hb I i
    linear_combination (I.G.w i*d^2*I.τ^6)*this
  have hsum : ∑ i, ∑ j, I.G.w i * ρ I i / I.M * (I.G.w j * I.T s i j) * ∫ z, |y z i - y z j|^2 ∂I.P =
      (∫ z, Weighted.increment I.G.w (ρ I) (I.T s) (y z) ∂I.P)/I.M := by
    unfold Weighted.increment Scale.pair
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hyi i j).const_mul _).const_mul _,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((hyi i j).const_mul _).const_mul _,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul,integral_const_mul]
    simp only [sq_abs]
    ring
  change ∑ i, ∑ j, I.G.w i * ρ I i / I.M * (I.G.w j * I.T s i j) * ∫ z, |y z i - y z j|^2 ∂I.P ≤ _
  rw [hsum,div_le_iff₀ hM]
  refine key.trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left henergy (by positivity)).trans_eq ?_
  have e : (I.t⁻¹)^4*I.τ^6 = (I.τ^(-5:ℤ))^2 := by
    rw [← I.τ_pow,zpow_neg]
    norm_cast
    field_simp
  change 144*Real.exp (s/8)*gain s I.t*(I.t⁻¹)^4*(d^2*I.τ^6*I.M) = _
  linear_combination (144*Real.exp (s/8)*gain s I.t*d^2*I.M)*e

end Ordered.Profile.Built.Poly
end
