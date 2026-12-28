-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBack

/-! Calculus of the localized moments: domination, sums, products and positive kernels. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section BackCalculus
variable {k : ℕ} {G : Collars.Grid (Fin k)} {v : Fin k → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M : ℝ}

/-- The total weight is M and all weights are positive. -/
structure BackWeights (G : Collars.Grid (Fin k)) (v : Fin k → ℝ) (M : ℝ) : Prop where
  volume : ∀ i, 0 < G.w i
  weight : ∀ i, 0 < v i
  mass : M = ∑ i, G.w i * v i
  pos : 0 < M

namespace BackSize

variable {q : ℕ} {f g : Ω → Fin k → ℝ} {b b' : ℝ}

theorem nonneg (h : BackSize G v P M q f b) : 0 ≤ b := h.moment.1

theorem total (h : BackSize G v P M q f b) :
    Integrable (fun z => ∑ i, G.w i * v i * |f z i|^q) P ∧
      M⁻¹ * ∫ z, ∑ i, G.w i * v i * |f z i|^q ∂P ≤ b^q := by
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      Integrable (fun z => G.w i * v i * |f z i|^q) P := fun i _ => (h.moment.2.1 i).const_mul _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul]
  exact h.moment.2.2

/-- A field is controlled by an integrable bound for its weighted sum at each configuration. -/
theorem transfer (W : BackWeights G v M) (hb : 0 ≤ b)
    (hm : ∀ i, AEStronglyMeasurable (fun z => g z i) P) {F : Ω → ℝ} (hF : Integrable F P)
    (hle : ∀ z, ∑ i, G.w i * v i * |g z i|^q ≤ F z) (hi : M⁻¹ * ∫ z, F z ∂P ≤ b^q) :
    BackSize G v P M q g b := by
  have hp (i) : 0 < G.w i * v i := mul_pos (W.volume i) (W.weight i)
  have h₁ (i) : Integrable (fun z => |g z i|^q) P := by
    refine (hF.const_mul (G.w i * v i)⁻¹).mono' ((hm i).norm.pow q) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |g z i|^q)]
    have h := (Finset.single_le_sum (f := fun i => G.w i * v i * |g z i|^q)
      (fun i _ => mul_nonneg (hp i).le (by positivity)) (Finset.mem_univ i)).trans (hle z)
    rw [inv_mul_eq_div,le_div_iff₀ (hp i)]
    linarith
  refine ⟨hm,hb,h₁,le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr W.pos.le)) hi⟩
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (h₁ i).const_mul _]
  exact integral_mono (integrable_finsetSum _ fun i _ => (h₁ i).const_mul _) hF hle

theorem weaken (h : BackSize G v P M q f b) (hb : b ≤ b') : BackSize G v P M q f b' :=
  ⟨h.meas,h.nonneg.trans hb,h.moment.2.1,h.moment.2.2.trans (pow_le_pow_left₀ h.nonneg hb q)⟩

theorem dominated (W : BackWeights G v M) (h : BackSize G v P M q f b)
    (hm : ∀ i, AEStronglyMeasurable (fun z => g z i) P) (hle : ∀ z i, |g z i| ≤ |f z i|) :
    BackSize G v P M q g b :=
  transfer W h.nonneg hm h.total.1 (fun z => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hle z i) q)
      (mul_pos (W.volume i) (W.weight i)).le) h.total.2

theorem abs (h : BackSize G v P M q f b) : BackSize G v P M q (fun z i => |f z i|) b :=
  ⟨fun i => (h.meas i).norm,by simpa only [Moment,abs_abs] using h.moment⟩

/-- Uniform moments at each site. -/
theorem point (W : BackWeights G v M) (hb : 0 ≤ b)
    (hm : ∀ i, AEStronglyMeasurable (fun z => f z i) P)
    (hi : ∀ i, Integrable (fun z => |f z i|^q) P ∧ ∫ z, |f z i|^q ∂P ≤ b^q) :
    BackSize G v P M q f b := by
  refine ⟨hm,hb,fun i => (hi i).1,?_⟩
  calc
    _ ≤ M⁻¹ * ∑ i, G.w i * v i * b^q := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i).2
        (mul_pos (W.volume i) (W.weight i)).le) (inv_nonneg.mpr W.pos.le)
    _ = b^q := by
      rw [← Finset.sum_mul,← W.mass,← mul_assoc,inv_mul_cancel₀ W.pos.ne',one_mul]

theorem point_one (W : BackWeights G v M) (hb : 1 ≤ b) (hq : q ≠ 0)
    (hm : ∀ i, AEStronglyMeasurable (fun z => f z i) P)
    (hi : ∀ i, Integrable (fun z => |f z i|^q) P ∧ ∫ z, |f z i|^q ∂P ≤ b) :
    BackSize G v P M q f b :=
  point W (zero_le_one.trans hb) hm fun i => ⟨(hi i).1,(hi i).2.trans (le_self_pow₀ hb hq)⟩

theorem scale (h : BackSize G v P M q f b) {s : ℝ} (hs : 0 ≤ s) :
    BackSize G v P M q (fun z i => s * f z i) (s*b) := by
  refine ⟨fun i => (h.meas i).const_mul s,mul_nonneg hs h.nonneg,fun i => ?_,?_⟩
  · simpa only [abs_mul,mul_pow] using (h.moment.2.1 i).const_mul (|s|^q)
  · simp only [abs_mul,mul_pow,integral_const_mul,abs_of_nonneg hs]
    calc
      _ = s^q * (M⁻¹ * ∑ i, G.w i * v i * ∫ z, |f z i|^q ∂P) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.moment.2.2 (pow_nonneg hs q)

theorem add (W : BackWeights G v M) (hq : q ≠ 0) (h : BackSize G v P M q f b)
    (h' : BackSize G v P M q g b') :
    BackSize G v P M q (fun z i => f z i + g z i) (2*(b+b')) := by
  refine transfer W (mul_nonneg zero_le_two (add_nonneg h.nonneg h'.nonneg))
    (fun i => (h.meas i).add (h'.meas i)) ((h.total.1.add h'.total.1).const_mul (2^q)) (fun z => ?_) ?_
  · simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₁ : |f z i + g z i|^q ≤ 2^q * (|f z i|^q + |g z i|^q) := by
      have h₂ : |f z i + g z i| ≤ 2 * max |f z i| |g z i| := (abs_add_le _ _).trans (by
        linarith [le_max_left |f z i| |g z i|,le_max_right |f z i| |g z i|])
      refine (pow_le_pow_left₀ (abs_nonneg _) h₂ q).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total |f z i| |g z i| with h₃ | h₃
      · rw [max_eq_right h₃]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h₃]
        exact le_add_of_nonneg_right (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₁ (mul_pos (W.volume i) (W.weight i)).le]
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add h.total.1 h'.total.1,mul_pow]
    have h₁ := pow_add_pow_le h.nonneg h'.nonneg hq
    have h₂ := mul_le_mul_of_nonneg_left
      ((add_le_add h.total.2 h'.total.2).trans h₁) (by positivity : (0:ℝ) ≤ 2^q)
    linarith

/-- Hölder for two fields of order four. -/
theorem mul (W : BackWeights G v M) (hb : 0 < b) (hb' : 0 < b') (h : BackSize G v P M 4 f b)
    (h' : BackSize G v P M 4 g b') :
    BackSize G v P M 2 (fun z i => f z i * g z i) (b*b') := by
  refine transfer W (mul_pos hb hb').le (fun i => (h.meas i).mul (h'.meas i))
    ((h.total.1.const_mul (b'^2/b^2/2)).add (h'.total.1.const_mul (b^2/b'^2/2))) (fun z => ?_) ?_
  · simp only [Pi.add_apply]
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₁ : |f z i * g z i|^2 ≤ b'^2/b^2/2*|f z i|^4 + b^2/b'^2/2*|g z i|^4 := by
      have h₂ := sq_nonneg (b'/b*|f z i|^2 - b/b'*|g z i|^2)
      have h₃ : (b'/b*|f z i|^2 - b/b'*|g z i|^2)^2 =
          b'^2/b^2*|f z i|^4 + b^2/b'^2*|g z i|^4 - 2*(|f z i|^2*|g z i|^2) := by
        field_simp
        ring
      rw [abs_mul,mul_pow]
      linarith
    linarith [mul_le_mul_of_nonneg_left h₁ (mul_pos (W.volume i) (W.weight i)).le]
  · simp only [Pi.add_apply]
    rw [integral_add (h.total.1.const_mul _) (h'.total.1.const_mul _),integral_const_mul,
      integral_const_mul]
    have h₁ := mul_le_mul_of_nonneg_left h.total.2 (by positivity : 0 ≤ b'^2/b^2/2)
    have h₂ := mul_le_mul_of_nonneg_left h'.total.2 (by positivity : 0 ≤ b^2/b'^2/2)
    have h₃ : b'^2/b^2/2*b^4 + b^2/b'^2/2*b'^4 = (b*b')^2 := by
      field_simp
      ring
    linarith

/-- A symmetric positive kernel with bounded rows and weighted rows. -/
theorem kernel (W : BackWeights G v M) {N : Fin k → Fin k → ℝ} (hN : ∀ i j, 0 ≤ N i j)
    (hs : ∀ i j, N j i = N i j) {R : ℝ} (hR : 0 ≤ R) (row : ∀ i, ∑ j, G.w j * N i j ≤ R)
    (col : ∀ i, ∑ j, G.w j * N i j * v j ≤ R * v i) (hq : q = 2 ∨ q = 4)
    (h : BackSize G v P M q f b) :
    BackSize G v P M q (fun z i => ∑ j, G.w j * N i j * |f z j|) (R*b) := by
  have hw (i) := (W.volume i).le
  have hv (i) := (W.weight i).le
  have hcol (j) : (∑ i, G.w i * v i * N i j) ≤ R * v j := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (col j)
    rw [hs j i]
    ring
  have schur (y : Fin k → ℝ) := Weighted.schur hw hv hN hR row hcol y
  refine transfer W (mul_nonneg hR h.nonneg) (fun i => ?_) (h.total.1.const_mul (R^q))
    (fun z => ?_) ?_
  · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h.meas j).norm.const_mul _
  · let y := fun j => |f z j|
    change ∑ i, G.w i * v i * |Weighted.act G.w N y i|^q ≤ R^q * ∑ i, G.w i * v i * y i^q
    rcases hq with rfl | rfl
    · refine le_trans (le_of_eq ?_) ((schur y).trans (le_of_eq ?_))
      · exact Finset.sum_congr rfl fun i _ => by rw [sq_abs]
      · unfold Weighted.energy
        ring
    · have h₁ (i) : |Weighted.act G.w N y i|^4 ≤ R^2 * Weighted.act G.w N (fun j => y j^2) i^2 := by
        have h₂ := Weighted.jensen hw hN y i
        have h₃ : 0 ≤ Weighted.act G.w N (fun j => y j^2) i :=
          Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw j) (hN i j)) (sq_nonneg _)
        have h₄ := h₂.trans (mul_le_mul_of_nonneg_right (row i) h₃)
        calc
          _ = (Weighted.act G.w N y i^2)^2 := by rw [show 4 = 2*2 by norm_num,pow_mul,sq_abs]
          _ ≤ _ := (pow_le_pow_left₀ (sq_nonneg _) h₄ 2).trans_eq (by ring)
      calc
        _ ≤ R^2 * Weighted.energy G.w v (Weighted.act G.w N fun j => y j^2) := by
          rw [Weighted.energy,Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          linarith [mul_le_mul_of_nonneg_left (h₁ i) (mul_nonneg (hw i) (hv i))]
        _ ≤ R^2 * (R*R*Weighted.energy G.w v fun j => y j^2) :=
          mul_le_mul_of_nonneg_left (schur _) (sq_nonneg R)
        _ = _ := by
          unfold Weighted.energy
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  · rw [integral_const_mul,mul_pow]
    linarith [mul_le_mul_of_nonneg_left h.total.2 (pow_nonneg hR q)]

/-- The same for the signed action. -/
theorem act (W : BackWeights G v M) {N : Fin k → Fin k → ℝ} (hN : ∀ i j, 0 ≤ N i j)
    (hs : ∀ i j, N j i = N i j) {R : ℝ} (hR : 0 ≤ R) (row : ∀ i, ∑ j, G.w j * N i j ≤ R)
    (col : ∀ i, ∑ j, G.w j * N i j * v j ≤ R * v i) (hq : q = 2 ∨ q = 4)
    (h : BackSize G v P M q f b) :
    BackSize G v P M q (fun z => Weighted.act G.w N (f z)) (R*b) := by
  refine (h.kernel W hN hs hR row col hq).dominated W (fun i => ?_) fun z i => ?_
  · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h.meas j).const_mul _
  · refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans
      (le_abs_self _)
    rw [abs_mul,abs_of_nonneg (mul_nonneg (W.volume j).le (hN i j))]

end BackSize

end BackCalculus

end Ordered.Profile.Built
end
