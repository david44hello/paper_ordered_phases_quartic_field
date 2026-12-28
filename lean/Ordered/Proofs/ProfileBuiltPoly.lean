-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolyBounds

/-! Assembly of the polynomial bounds of Section 20: first polynomial, second polynomial, gradient of the mixed term. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal

variable {c : ℝ} {c' : ℕ → ℝ}

/-- The coefficients of the dotted cubic term, divided by the weight. -/
def dotCoeff : Kern c c' := fun I i j => (96*I.a i*I.κ j + 96*I.κ i*I.a j)/I.v i

theorem κ_le (I : Input c c') (i : Fin I.k) : |I.κ i| ≤ c := by
  have h := I.hs.quartic i
  rw [abs_of_nonneg ((inv_nonneg.mpr I.c_pos.le).trans h.1)]
  exact h.2

theorem full_le : ∃ D, 0 ≤ D ∧ ∀ (I : Input c c') i j, |cc (fun I => I.κ) (fun I => I.κ) I i j| ≤ D := by
  refine ⟨96*c^2,by positivity,fun I i j => ?_⟩
  unfold cc
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 96)]
  have := mul_le_mul (κ_le I i) (κ_le I j) (abs_nonneg _) I.c_pos.le
  linarith

theorem dot_le : ∃ D, 0 ≤ D ∧ ∀ (I : Input c c') i j, |dotCoeff I i j| ≤ D*(1+I.v j/I.v i) := by
  refine ⟨96*c^2,by positivity,fun I i j => ?_⟩
  have hi := I.v_pos i
  have ha := fun i => I.hs.weight.change i
  unfold dotCoeff
  rw [abs_div,abs_of_pos hi,div_le_iff₀ hi]
  have h₁ := mul_le_mul (ha i) (κ_le I j) (abs_nonneg _) (mul_nonneg I.c_pos.le hi.le)
  have h₂ := mul_le_mul (κ_le I i) (ha j) (abs_nonneg _) I.c_pos.le
  have h₃ : |96*I.a i*I.κ j + 96*I.κ i*I.a j| ≤ 96*(|I.a i| * |I.κ j|) + 96*(|I.κ i| * |I.a j|) := by
    refine (abs_add_le _ _).trans_eq ?_
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 96)]
    ring
  have h₄ : 96*c^2*(1+I.v j/I.v i)*I.v i = 96*c^2*(I.v i + I.v j) := by field_simp
  rw [h₄]
  linarith

theorem cub_dot (y : Field c c') (I : Input c c') (z : I.Ω) (i : Fin I.k) :
    (cub (cc (fun I => I.a) (fun I => I.κ)) y I z i + cub (cc (fun I => I.κ) (fun I => I.a)) y I z i) /
      I.v i = cub dotCoeff y I z i := by
  unfold cub cc dotCoeff
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The first polynomial. -/
theorem avg_p (hc : 0 ≤ c) (q : ℕ) : Avg q 3 0 (fun (I : Input c c') z => Polynomial.p I.S (I.x z)) :=
  Avg.of_tame (tame_D₁ hc (coef_full hc)) q

theorem avg_dp (hc : 0 ≤ c) (q : ℕ) : Avg q 3 0 (fun (I : Input c c') z i =>
    Polynomial.p (Polynomial.dotted I.S I.a) (I.x z) i / I.v i) :=
  Avg.of_tame (tame_D₁ hc (coef_dotted hc)).quot q

theorem r_split (I : Input c c') (z : I.Ω) (i : Fin I.k) : Polynomial.r I.S (I.x z) i =
    reg (fun I => I.κ) (fun I => I.β) (fun I => I.κ) (fun I => I.β) I z i +
      cub (cc (fun I => I.κ) (fun I => I.κ)) (fun I => I.x) I z i :=
  polarized_split (fun I => I.κ) (fun I => I.β) (fun I => I.κ) (fun I => I.β) I z i

theorem dotR_split (I : Input c c') (z : I.Ω) (i : Fin I.k) : Polynomial.dotR I.S I.a (I.x z) i =
    reg (fun I => I.a) (fun _ _ => 0) (fun I => I.κ) (fun I => I.β) I z i +
      reg (fun I => I.κ) (fun I => I.β) (fun I => I.a) (fun _ _ => 0) I z i +
      (cub (cc (fun I => I.a) (fun I => I.κ)) (fun I => I.x) I z i +
        cub (cc (fun I => I.κ) (fun I => I.a)) (fun I => I.x) I z i) := by
  have h₁ := polarized_split (fun I => I.a) (fun _ _ => 0) (fun I => I.κ) (fun I => I.β) I z i
  have h₂ := polarized_split (fun I => I.κ) (fun I => I.β) (fun I => I.a) (fun _ _ => 0) I z i
  have e : Polynomial.dotR I.S I.a (I.x z) i =
      Scale.single I.G.w (fun j => Polynomial.polarized (I.coef I.a (fun _ => 0)) (I.coef I.κ I.β) i j
        (I.x z i) (I.x z j)) +
      Scale.single I.G.w (fun j => Polynomial.polarized (I.coef I.κ I.β) (I.coef I.a (fun _ => 0)) i j
        (I.x z i) (I.x z j)) := by
    unfold Polynomial.dotR Scale.single
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
  rw [e,h₁,h₂]
  ring

theorem avg_r (hc : 0 ≤ c) (q : ℕ) (hq : 2 ≤ q) (hq' : 2*q ≤ 16) :
    Avg q 1 1 (fun (I : Input c c') z => Polynomial.r I.S (I.x z)) := by
  have a := Avg.of_tame (tame_reg (c := c) (c' := c') hc (coef_full hc) (coef_full hc) (by norm_num)) q
  obtain ⟨D,hD,h⟩ := full_le (c := c) (c' := c')
  have b := avg_cub tame_x gains_x (e := cc (fun I => I.κ) (fun I => I.κ))
    ⟨D,hD,fun I i j => (h I i j).trans (le_mul_of_one_le_right hD
      (le_add_of_nonneg_right (div_nonneg (I.v_pos j).le (I.v_pos i).le)))⟩ hq hq'
  exact (a.add (by omega) (b.weaken le_rfl zero_le_one)).congr fun I z i => (r_split I z i).symm

theorem avg_dr (hc : 0 ≤ c) (q : ℕ) (hq : 2 ≤ q) (hq' : 2*q ≤ 16) :
    Avg q 1 1 (fun (I : Input c c') z i => Polynomial.dotR I.S I.a (I.x z) i / I.v i) := by
  have a := Avg.of_tame (tame_reg (c := c) (c' := c') hc (coef_dotted hc) (coef_full hc) (by norm_num)).quot q
  have a' := Avg.of_tame (tame_reg (c := c) (c' := c') hc (coef_full hc) (coef_dotted hc) (by norm_num)).quot q
  have b := avg_cub tame_x gains_x (dot_le (c := c) (c' := c')) hq hq'
  refine ((a.add (by omega) a').add (by omega) (b.weaken le_rfl zero_le_one)).congr fun I z i => ?_
  rw [dotR_split,← cub_dot]
  ring

/-- The weight is bounded, so it may be dropped. -/
theorem Tame.drop {n : ℤ} {l : ℕ} {f : Field c c'} (hf : Tame n 1 l f) : Tame n 0 l f :=
  ⟨hf.1,fun q => by
    obtain ⟨d,hd,h⟩ := hf.2 q
    refine ⟨d*|c|,by positivity,fun I i => (h I i).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hv := (I.hs.weight.positive i).2.trans (le_abs_self c)
    have hp := I.scale_pos n l
    unfold Input.size
    rw [pow_one,pow_zero]
    have := mul_le_mul_of_nonneg_left hv (mul_nonneg hd hp.le)
    linarith⟩

/-- The input p after the squared propagator, and its dotted form. -/
def Hp : Field c c' := fun I z => Weighted.act I.G.w (kerH I) (Polynomial.p I.S (I.x z))
def Hdp : Field c c' := fun I z =>
  Weighted.act I.G.w (kerH I) (Polynomial.p (Polynomial.dotted I.S I.a) (I.x z))

theorem tame_Hp (hc : 0 ≤ c) : Tame (-5) 0 0 (Hp (c := c) (c' := c')) :=
  (Tame.kernel row_kerH (tame_D₁ (c := c) (c' := c') hc (coef_full hc)) (by norm_num)).weaken
    (by norm_num) (by norm_num)

theorem tame_Hdp (hc : 0 ≤ c) : Tame (-5) 1 0 (Hdp (c := c) (c' := c')) :=
  (Tame.kernel row_kerH (tame_D₁ (c := c) (c' := c') hc (coef_dotted hc)) le_rfl).weaken
    (by norm_num) (by norm_num)

theorem gains_Hp (hc : 0 ≤ c) : Gains (fun I : Input c c' => I.v) (-5) Hp :=
  gains_H (fun I => by simpa using I.slow 1 (by norm_num)) (tame_D₁ hc (coef_full hc))
    fun I i => by simp

theorem gains_Hdp (hc : 0 ≤ c) : Gains (fun (I : Input c c') i => (I.v i)⁻¹) (-5) Hdp :=
  gains_H (fun I => I.slow_inv) (tame_D₁ hc (coef_dotted hc)) fun I i => by
    have := (I.v_pos i).ne'
    field_simp

theorem hessian_split (h : Field c c') (I : Input c c') (z : I.Ω) (i : Fin I.k) :
    Polynomial.hessian I.S (I.x z) (h I z) i =
      regH (fun I => I.κ) (fun I => I.β) (fun I => I.κ) (fun I => I.β) h I z i +
        cub (cc (fun I => I.κ) (fun I => I.κ)) h I z i :=
  polHess_split (fun I => I.κ) (fun I => I.β) (fun I => I.κ) (fun I => I.β) h I z i

theorem dotHess_split (h : Field c c') (I : Input c c') (z : I.Ω) (i : Fin I.k) :
    dotHess I.S I.a (I.x z) (h I z) i =
      regH (fun I => I.a) (fun _ _ => 0) (fun I => I.κ) (fun I => I.β) h I z i +
        regH (fun I => I.κ) (fun I => I.β) (fun I => I.a) (fun _ _ => 0) h I z i +
        (cub (cc (fun I => I.a) (fun I => I.κ)) h I z i +
          cub (cc (fun I => I.κ) (fun I => I.a)) h I z i) := by
  have h₁ := polHess_split (fun I => I.a) (fun _ _ => 0) (fun I => I.κ) (fun I => I.β) h I z i
  have h₂ := polHess_split (fun I => I.κ) (fun I => I.β) (fun I => I.a) (fun _ _ => 0) h I z i
  have e : dotHess I.S I.a (I.x z) (h I z) i =
      Scale.single I.G.w (fun j => polHess (I.coef I.a (fun _ => 0)) (I.coef I.κ I.β) i j
        (I.x z i) (I.x z j) (h I z i) (h I z j)) +
      Scale.single I.G.w (fun j => polHess (I.coef I.κ I.β) (I.coef I.a (fun _ => 0)) i j
        (I.x z i) (I.x z j) (h I z i) (h I z j)) := by
    unfold dotHess Scale.single
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
  rw [e,h₁,h₂]
  ring

/-- (cr:gradient). -/
theorem avg_gradient (hc : 0 ≤ c) : Avg 2 (-5) 1 (fun (I : Input c c') z i =>
    dotGradient I.S (kerH I) I.a (I.x z) i / I.v i) := by
  have g₁ := Avg.tame_mul (tame_D₂ (c := c) (c' := c') hc (coef_dotted hc)).quot
    ((avg_r hc 4 (by norm_num) (by norm_num)).act_H (by norm_num))
  have g₂ := Avg.tame_mul (tame_D₂ (c := c) (c' := c') hc (coef_full hc))
    ((avg_dr hc 4 (by norm_num) (by norm_num)).act_H_over (by norm_num))
  have g₃ := Avg.of_tame (tame_regH (c := c) (c' := c') hc (coef_full hc) (coef_full hc)
    (tame_Hdp hc) (by norm_num)).quot 2
  have g₄ := avg_cub_over (tame_Hdp (c := c) (c' := c') hc).drop (gains_Hdp hc) full_le
  have g₅ := Avg.of_tame (tame_regH (c := c) (c' := c') hc (coef_dotted hc) (coef_full hc)
    (tame_Hp hc) (by norm_num)).quot 2
  have g₆ := Avg.of_tame (tame_regH (c := c) (c' := c') hc (coef_full hc) (coef_dotted hc)
    (tame_Hp hc) (by norm_num)).quot 2
  have g₇ := avg_cub (tame_Hp (c := c) (c' := c') hc) (gains_Hp hc) dot_le le_rfl (by norm_num)
  have s₁ := (g₁.weaken (n' := -5) (l' := 1) (by norm_num) (by norm_num)).add (by norm_num)
    (g₂.weaken (by norm_num) (by norm_num))
  have s₂ := (s₁.add (by norm_num) g₃).add (by norm_num) (g₄.weaken le_rfl zero_le_one)
  have s₃ := ((s₂.add (by norm_num) g₅).add (by norm_num) g₆).add (by norm_num)
    (g₇.weaken le_rfl zero_le_one)
  refine s₃.congr fun I z i => ?_
  have e : dotGradient I.S (kerH I) I.a (I.x z) i =
      D₂ (fun I => I.a) (fun _ _ => 0) I z i *
        Weighted.act I.G.w (kerH I) (Polynomial.r I.S (I.x z)) i +
      D₂ (fun I => I.κ) (fun I => I.β) I z i *
        Weighted.act I.G.w (kerH I) (Polynomial.dotR I.S I.a (I.x z)) i +
      Polynomial.hessian I.S (I.x z) (Hdp I z) i + dotHess I.S I.a (I.x z) (Hp I z) i := rfl
  rw [e,hessian_split,dotHess_split,← cub_dot]
  ring

/-- The two polynomial terms at any random input with the bounds of `Rough`. -/
theorem bounds (c : ℝ) (c' : ℕ → ℝ) : ∃ d : ℝ, ∀ {k : ℕ} (G : Collars.Grid (Fin k))
    {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {κ β a v : Fin k → ℝ} {A₀ M A : ℝ}
    (hs : Setting G L T κ β a v A₀ M A c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω},
    IsProbabilityMeasure P → ∀ t ≥ 1, ∀ x : Ω → Fin k → ℝ, Rough G T v P M t c' x →
      PolyBounds G a v P M t d (scaled G T κ β hs.heat.symm t) (square G T t) x := by
  rcases lt_or_ge c 0 with hc | hc
  · refine ⟨0,?_⟩
    intro k G L T κ β a v A₀ M A hs
    exact absurd (hs.heat.hA₀.trans_le hs.heat_le) (not_lt.mpr hc.le)
  obtain ⟨d₁,h₁,H₁⟩ := moments_three (f := fun (I : Input c c') z => Polynomial.p I.S (I.x z))
    fun q _ _ => avg_p hc q
  obtain ⟨d₂,h₂,H₂⟩ := moments_three (f := fun (I : Input c c') z i =>
    Polynomial.p (Polynomial.dotted I.S I.a) (I.x z) i / I.v i) fun q _ _ => avg_dp hc q
  obtain ⟨d₃,h₃,H₃⟩ := moments_three (f := fun (I : Input c c') z => Polynomial.r I.S (I.x z))
    (avg_r hc)
  obtain ⟨d₄,h₄,H₄⟩ := moments_three (f := fun (I : Input c c') z i =>
    Polynomial.dotR I.S I.a (I.x z) i / I.v i) (avg_dr hc)
  obtain ⟨d₅,h₅,H₅⟩ := (avg_gradient (c := c) (c' := c') hc).moment two_ne_zero
  refine ⟨d₁+d₂+d₃+d₄+d₅,?_⟩
  intro k G L T κ β a v A₀ M A hs Ω _ P hP t ht x hx
  let I : Input c c' := ⟨k,G,L,T,κ,β,a,v,A₀,M,A,hs,Ω,_,P,hP,t,ht,x,hx⟩
  have e₁ : t^(3/4:ℝ) = I.τ^(3:ℤ) := by rw [← I.τ_rpow]; norm_num; rfl
  have e₂ : t^(1/4:ℝ) = I.τ^(1:ℤ) := by rw [zpow_one]; rfl
  have e₃ : t^(-5/4:ℝ) = I.τ^(-5:ℤ) := by rw [← I.τ_rpow]; norm_num; rfl
  have hle : ∀ (e : ℝ) (n : ℤ) (l : ℕ), e ≤ d₁+d₂+d₃+d₄+d₅ →
      e*(I.τ^n * ell t^l) ≤ (d₁+d₂+d₃+d₄+d₅)*I.τ^n*ell t^l := fun e n l he => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right he (I.scale_pos n l).le
  constructor
  · intro q hq
    rw [e₁]
    exact ⟨H₁ q hq I _ (by simpa using hle d₁ 3 0 (by linarith)),
      H₂ q hq I _ (by simpa using hle d₂ 3 0 (by linarith))⟩
  · intro q hq
    rw [e₂]
    exact ⟨H₃ q hq I _ (by simpa only [pow_one] using hle d₃ 1 1 (by linarith)),
      H₄ q hq I _ (by simpa only [pow_one] using hle d₄ 1 1 (by linarith))⟩
  · refine ⟨fun z => dotGradient I.S (kerH I) I.a (I.x z),fun z b => ?_,?_⟩
    · have h := dotGradient_deriv I.S (kerH I) (fun i j => sq_symm I.heat i j) I.a (x z) b 0
      have e : Polynomial.line (x z) b 0 = x z := by
        funext i; simp [Polynomial.line]
      rw [e] at h
      refine h.congr_deriv ?_
      unfold Scale.single
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    · rw [e₃]
      exact H₅ I _ (by simpa only [pow_one] using hle d₅ (-5) 1 (by linarith))

end Ordered.Profile.Built.Poly
end
