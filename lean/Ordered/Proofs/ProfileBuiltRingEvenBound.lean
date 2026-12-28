-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingEvenFar
public import Ordered.Proofs.ProfileBuiltRingEvenGap
public import Ordered.Proofs.ProfileBuiltRingEvenTime

/-! The pointwise bound of the fourth row after the odd part is removed. The nearest image carries the singularity. Its cube multiplies only increments, which cost the distance of two rows or one power of the time distance. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Charts.Physical
open Profile.Built Thermal

section Reals

/-- One term of a nonnegative series is separated from the powers. -/
theorem even_powers {f : ℤ → ℝ} (h0 : ∀ j, 0 ≤ f j) (hf : Summable f) (l : ℤ) (k : ℕ) :
    ∃ r, ∑' j, f j^(k+1) = f l^(k+1) + r ∧ 0 ≤ r ∧ r ≤ (∑' j, if j = l then 0 else f j)^(k+1) := by
  let g := fun j => if j = l then 0 else f j
  have g0 (j) : 0 ≤ g j := by unfold g; split_ifs <;> [exact le_rfl; exact h0 j]
  have gf (j) : g j ≤ f j := by unfold g; split_ifs <;> [exact h0 j; exact le_rfl]
  have hg : Summable g := hf.of_nonneg_of_le g0 gf
  have key {u : ℤ → ℝ} (u0 : ∀ j, 0 ≤ u j) (hu : Summable u) :
      Summable (fun j => u j^(k+1)) ∧ ∑' j, u j^(k+1) ≤ (∑' j, u j)^(k+1) := by
    have hb (j) : u j^(k+1) ≤ (∑' i, u i)^k * u j := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (u0 j)
        (hu.le_tsum j fun i _ => u0 i) k) (u0 j)
    have hs : Summable (fun j => u j^(k+1)) :=
      (hu.mul_left ((∑' i, u i)^k)).of_nonneg_of_le (fun j => pow_nonneg (u0 j) _) hb
    refine ⟨hs,(hs.tsum_le_tsum hb (hu.mul_left _)).trans_eq ?_⟩
    rw [tsum_mul_left,pow_succ]
  have hh := (key h0 hf).1.tsum_eq_add_tsum_ite l
  have he : (fun j => if j = l then 0 else f j^(k+1)) = fun j => g j^(k+1) := by
    funext j
    unfold g
    split_ifs <;> simp
  refine ⟨∑' j, g j^(k+1),?_,tsum_nonneg fun j => pow_nonneg (g0 j) _,(key g0 hg).2⟩
  rw [hh]
  congr 1
  exact congrArg tsum he |>.trans rfl

theorem even_identity {a e d p q b r₃ r₄ : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (a+e)^4 - ((a*(p*q))^4+r₄)/((p^2)^2*(q^2)^2) - 4*d*(((a*(p*q))^3+r₃)/(q^2)^3) +
      ((a*(p*q))^4+r₄)*b/(2*(p^2)^2*(q^2)^3) =
    4*a^3*(e - d*(p^3/q^3)) + 6*a^2*e^2 + 4*a*e^3 + e^4 - r₄/((p^2)^2*(q^2)^2) -
      4*d*(r₃/(q^2)^3) + a^4*(b/(2*q^2)) + r₄*(b/(2*(p^2)^2*(q^2)^3)) := by
  field_simp
  ring

/-- The increment which multiplies the cube. -/
theorem even_increment {c p q J J₀ D D₀ γ τ : ℝ} (hc : 1 ≤ c) (hp : 1 ≤ p ∧ p ≤ 5)
    (hq : 1 ≤ q ∧ q ≤ 5) (hJ₀ : 0 ≤ J₀ ∧ J₀ ≤ c) (hD₀ : |D₀| ≤ c) (hτ : 0 ≤ τ)
    (hD : |D - D₀| ≤ c*γ) (hJ : |J - J₀| ≤ c*(γ+τ)) (hf : |p^2 - q^2| ≤ c*τ) :
    |J/(p*q) + D - (D₀ + J₀/p^2)*(p^3/q^3)| ≤ 2*c*γ + 152*c^2*τ := by
  obtain ⟨p1,p5⟩ := hp
  obtain ⟨q1,q5⟩ := hq
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have c0 : 0 < c := by linarith
  have hd : |q - p| ≤ c*τ := by
    have h1 : p^2 - q^2 = -((q-p)*(p+q)) := by ring
    rw [h1,abs_neg,abs_mul,abs_of_pos (by linarith : 0 < p+q)] at hf
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ p+q) (abs_nonneg (q-p))
    linarith
  have hx : |D₀ + J₀/p^2| ≤ 2*c := by
    have h1 : 0 ≤ J₀/p^2 := by have := hJ₀.1; positivity
    have h2 : J₀/p^2 ≤ c := (div_le_self hJ₀.1 (by nlinarith)).trans hJ₀.2
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h1]
    linarith
  have he : J/(p*q) + D - (D₀ + J₀/p^2)*(p^3/q^3) =
      (J-J₀)/(p*q) + J₀*((p-q)/(p^2*q)) + (D-D₀) + (D₀+J₀/p^2)*((q^3-p^3)/q^3) := by
    field_simp
    ring
  have t1 : |(J-J₀)/(p*q)| ≤ c*(γ+τ) := by
    rw [abs_div,abs_of_pos (mul_pos p0 q0)]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le p1 q1)).trans hJ
  have t2 : |J₀*((p-q)/(p^2*q))| ≤ c*(c*τ) := by
    rw [abs_mul,abs_of_nonneg hJ₀.1,abs_div,abs_of_pos (by positivity : 0 < p^2*q),abs_sub_comm]
    refine mul_le_mul hJ₀.2 ((div_le_self (abs_nonneg _) ?_).trans hd) (by positivity) c0.le
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ p1) q1
  have t3 : |(D₀+J₀/p^2)*((q^3-p^3)/q^3)| ≤ 2*c*(75*(c*τ)) := by
    rw [abs_mul]
    refine mul_le_mul hx ?_ (abs_nonneg _) (by linarith)
    rw [abs_div,abs_of_pos (pow_pos q0 3)]
    refine (div_le_self (abs_nonneg _) (one_le_pow₀ q1)).trans ?_
    rw [show q^3-p^3 = (q^2+q*p+p^2)*(q-p) by ring,abs_mul,abs_of_pos (by positivity)]
    exact mul_le_mul (by nlinarith) hd (abs_nonneg _) (by norm_num)
  rw [he]
  have h1 := abs_add_le ((J-J₀)/(p*q) + J₀*((p-q)/(p^2*q)) + (D-D₀)) ((D₀+J₀/p^2)*((q^3-p^3)/q^3))
  have h2 := abs_add_le ((J-J₀)/(p*q) + J₀*((p-q)/(p^2*q))) (D-D₀)
  have h3 := abs_add_le ((J-J₀)/(p*q)) (J₀*((p-q)/(p^2*q)))
  have h4 : c*τ ≤ c^2*τ := mul_le_mul_of_nonneg_right (by nlinarith) hτ
  nlinarith

theorem even_eight {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ : ℝ} (t₁ : |x₁| ≤ b₁)
    (t₂ : |x₂| ≤ b₂) (t₃ : |x₃| ≤ b₃) (t₄ : |x₄| ≤ b₄) (t₅ : |x₅| ≤ b₅) (t₆ : |x₆| ≤ b₆)
    (t₇ : |x₇| ≤ b₇) (t₈ : |x₈| ≤ b₈) :
    |x₁ + x₂ + x₃ + x₄ - x₅ - x₆ + x₇ + x₈| ≤ b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ := by
  rw [abs_le] at *
  constructor <;> linarith [t₁.1,t₂.1,t₃.1,t₄.1,t₅.1,t₆.1,t₇.1,t₈.1,
    t₁.2,t₂.2,t₃.2,t₄.2,t₅.2,t₆.2,t₇.2,t₈.2]

/-- The value of the image is replaced by the resolvent, and all constants by one. -/
theorem even_absorb {a c C γ : ℝ} (hc : 1 ≤ c) (ha : 0 ≤ a) (hC : 0 ≤ C) (haC : a ≤ C + 2*c)
    (γ0 : 0 ≤ γ) (γc : γ ≤ c) :
    (8*c*(a^3*γ) + 608*c^3*a^2) + 24*c^2*a^2 + 32*c^3*(a^2+1) + 16*c^4 + c + 8*c^2 +
        c^3*a^2 + c^4 ≤ 10000*c^5*(C^3*γ + C^2 + 1) := by
  have c0 : 0 < c := by linarith
  have a2 : a^2 ≤ 2*C^2 + 8*c^2 := by
    have := pow_le_pow_left₀ ha haC 2
    nlinarith [sq_nonneg (C-2*c)]
  have a3 : a^3 ≤ 4*C^3 + 32*c^3 := by
    have h1 := pow_le_pow_left₀ ha haC 3
    have h2 : 0 ≤ (C+2*c)*(C-2*c)^2 := by positivity
    nlinarith
  have a3' : a^3*γ ≤ 4*(C^3*γ) + 32*c^4 := by
    have h1 := mul_le_mul_of_nonneg_right a3 γ0
    have h2 := mul_le_mul_of_nonneg_left γc (by positivity : 0 ≤ 32*c^3)
    calc
      _ ≤ (4*C^3+32*c^3)*γ := h1
      _ = 4*(C^3*γ) + 32*c^3*γ := by ring
      _ ≤ 4*(C^3*γ) + 32*c^3*c := by linarith
      _ = _ := by ring
  have w1 : c ≤ c^5 := le_self_pow₀ hc (by norm_num)
  have w2 : c^2 ≤ c^5 := pow_le_pow_right₀ hc (by norm_num)
  have w3 : c^3 ≤ c^5 := pow_le_pow_right₀ hc (by norm_num)
  have w4 : c^4 ≤ c^5 := pow_le_pow_right₀ hc (by norm_num)
  have w23 : c^2 ≤ c^3 := pow_le_pow_right₀ hc (by norm_num)
  have C3 : 0 ≤ C^3*γ := by positivity
  have s1 := mul_le_mul_of_nonneg_left a3' (by positivity : 0 ≤ 8*c)
  have s2 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 665*c^3)
  have s3 := mul_le_mul_of_nonneg_right w23 (sq_nonneg a)
  have s4 := mul_le_mul_of_nonneg_right w1 C3
  have s5 := mul_le_mul_of_nonneg_right w3 (sq_nonneg C)
  have z1 := mul_nonneg (pow_pos c0 5).le C3
  have z2 := mul_nonneg (pow_pos c0 5).le (sq_nonneg C)
  have z3 := (pow_pos c0 5).le
  calc
    _ ≤ 8*c*(a^3*γ) + 665*c^3*a^2 + (32*c^3 + 16*c^4 + c + 8*c^2 + c^4) := by linarith
    _ ≤ 8*c*(4*(C^3*γ) + 32*c^4) + 665*c^3*(2*C^2+8*c^2) +
        (32*c^3 + 16*c^4 + c + 8*c^2 + c^4) := by linarith
    _ = 32*(c*(C^3*γ)) + 1330*(c^3*C^2) + 5576*c^5 + (32*c^3 + 17*c^4 + c + 8*c^2) := by ring
    _ ≤ 10000*(c^5*(C^3*γ)) + 10000*(c^5*C^2) + 10000*c^5 := by linarith
    _ = _ := by ring

/-- The inequality in real numbers. The value of the nearest image is a·p·q. -/
theorem even_reals {c a p q J J₀ D D₀ γ τ b r₃ r₄ : ℝ} (hc : 1 ≤ c) (hp : 1 ≤ p ∧ p ≤ 5)
    (hq : 1 ≤ q ∧ q ≤ 5) (ha : 0 ≤ a) (hJ' : 0 ≤ J ∧ J ≤ c) (hJ₀ : 0 ≤ J₀ ∧ J₀ ≤ c)
    (hD' : |D| ≤ c) (hD₀ : |D₀| ≤ c) (hγ : 0 ≤ γ ∧ γ ≤ c) (hτ : 0 ≤ τ ∧ τ ≤ c)
    (hD : |D - D₀| ≤ c*γ) (hJ : |J - J₀| ≤ c*(γ+τ)) (hf : |p^2 - q^2| ≤ c*τ)
    (hI : a*(p*q)*τ ≤ c) (hb : |b| ≤ c*τ^2) (h₃ : 0 ≤ r₃ ∧ r₃ ≤ c) (h₄ : 0 ≤ r₄ ∧ r₄ ≤ c)
    (hC : 0 ≤ a + (J/(p*q) + D)) :
    |(a+(J/(p*q) + D))^4 - ((a*(p*q))^4+r₄)/((p^2)^2*(q^2)^2) -
      4*(D₀ + J₀/p^2)*(((a*(p*q))^3+r₃)/(q^2)^3) +
      ((a*(p*q))^4+r₄)*b/(2*(p^2)^2*(q^2)^3)| ≤
    10000*c^5*((a+(J/(p*q) + D))^3*γ + (a+(J/(p*q) + D))^2 + 1) := by
  have hi := even_increment hc hp hq hJ₀ hD₀ hτ.1 hD hJ hf
  obtain ⟨p1,p5⟩ := hp
  obtain ⟨q1,q5⟩ := hq
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have c0 : 0 < c := by linarith
  have pq1 : 1 ≤ p*q := one_le_mul_of_one_le_of_one_le p1 q1
  have hx : |D₀ + J₀/p^2| ≤ 2*c := by
    have h1 : 0 ≤ J₀/p^2 := by have := hJ₀.1; positivity
    have h2 : J₀/p^2 ≤ c := (div_le_self hJ₀.1 (one_le_pow₀ p1)).trans hJ₀.2
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h1]
    linarith
  have he : |J/(p*q) + D| ≤ 2*c := by
    have h1 : 0 ≤ J/(p*q) := by have := hJ'.1; positivity
    have h2 : J/(p*q) ≤ c := (div_le_self hJ'.1 pq1).trans hJ'.2
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg h1]
    linarith
  rw [even_identity p0.ne' q0.ne']
  generalize J/(p*q) + D = e at *
  generalize D₀ + J₀/p^2 = d at *
  obtain ⟨γ0,γc⟩ := hγ
  obtain ⟨τ0,τc⟩ := hτ
  have haτ : a*τ ≤ c := by
    refine le_trans ?_ hI
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha pq1) τ0
  have haτ0 : 0 ≤ a*τ := mul_nonneg ha τ0
  -- the eight terms
  have t1 : |4*a^3*(e - d*(p^3/q^3))| ≤ 8*c*(a^3*γ) + 608*c^3*a^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*a^3)]
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    have h1 : a^2*(a*τ) ≤ a^2*c := mul_le_mul_of_nonneg_left haτ (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 608*c^2)
    calc
      _ = 8*c*(a^3*γ) + 608*c^2*(a^2*(a*τ)) := by ring
      _ ≤ 8*c*(a^3*γ) + 608*c^2*(a^2*c) := by linarith
      _ = _ := by ring
  have e2 : e^2 ≤ 4*c^2 := by
    have := pow_le_pow_left₀ (abs_nonneg e) he 2
    rw [sq_abs] at this
    linarith
  have e3 : |e|^3 ≤ 8*c^3 := (pow_le_pow_left₀ (abs_nonneg e) he 3).trans_eq (by ring)
  have t2 : |6*a^2*e^2| ≤ 24*c^2*a^2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 6*a^2)]
  have t3 : |4*a*e^3| ≤ 32*c^3*(a^2+1) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*a),abs_pow]
    have h1 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ 4*a)
    have h2 : a ≤ a^2+1 := by nlinarith [sq_nonneg (a-1)]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 32*c^3)
    linarith
  have t4 : |e^4| ≤ 16*c^4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg e) he 4).trans_eq (by ring)
  have t5 : |r₄/((p^2)^2*(q^2)^2)| ≤ c := by
    rw [abs_of_nonneg (by have := h₄.1; positivity)]
    exact (div_le_self h₄.1 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ p1))
      (one_le_pow₀ (one_le_pow₀ q1)))).trans h₄.2
  have t6 : |4*d*(r₃/(q^2)^3)| ≤ 8*c^2 := by
    have h1 : 0 ≤ r₃/(q^2)^3 := by have := h₃.1; positivity
    have h2 : r₃/(q^2)^3 ≤ c := (div_le_self h₃.1 (one_le_pow₀ (one_le_pow₀ q1))).trans h₃.2
    rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have h3 := mul_le_mul hx h2 h1 (by linarith)
    nlinarith
  have t7 : |a^4*(b/(2*q^2))| ≤ c^3*a^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a^4),abs_div,
      abs_of_pos (by positivity : 0 < 2*q^2)]
    have h1 : |b|/(2*q^2) ≤ c*τ^2 := (div_le_self (abs_nonneg _) (by nlinarith)).trans hb
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h2 := pow_le_pow_left₀ haτ0 haτ 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c*a^2)
    calc
      _ = c*a^2*(a*τ)^2 := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have t8 : |r₄*(b/(2*(p^2)^2*(q^2)^3))| ≤ c^4 := by
    rw [abs_mul,abs_of_nonneg h₄.1,abs_div,abs_of_pos (by positivity : 0 < 2*(p^2)^2*(q^2)^3)]
    have h0 : 1 ≤ 2*(p^2)^2*(q^2)^3 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (one_le_pow₀ p1)))
      (one_le_pow₀ (one_le_pow₀ q1))
    have h1 : |b|/(2*(p^2)^2*(q^2)^3) ≤ c*c^2 := ((div_le_self (abs_nonneg _) h0).trans hb).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ τ0 τc 2) c0.le)
    exact (mul_le_mul h₄.2 h1 (by positivity) c0.le).trans_eq (by ring)
  refine (even_eight t1 t2 t3 t4 t5 t6 t7 t8).trans ?_
  exact even_absorb hc ha hC (by linarith [neg_abs_le e]) γ0 γc

end Reals

variable (P : Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

/-- The pointwise bound. -/
theorem sr_even_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ (n m N : ℕ) [NeZero m] [NeZero N], 2 ≤ n → 2 ≤ N →
    let F := P.smoothFactor ℓ hℓ hT
    let G := P.ringModel F n m N
    ∀ x y, |P.srEven F x y| ≤ c * (G.C x y^3 * P.srGap F x y + G.C x y^2 + 1) := by
  obtain ⟨B,hB⟩ := P.image_bound
  obtain ⟨c₁,h₁,hfar⟩ := P.even_far
  obtain ⟨c₂,h₂,hgap⟩ := P.even_gap hℓ hT
  obtain ⟨c₃,h₃,hreg⟩ := P.even_regular hℓ hT
  obtain ⟨c₄,h₄,htime⟩ := P.even_time
  obtain ⟨c₅,h₅,hfac⟩ := P.even_factor hℓ hT
  let c := 1 + |B| + |B|^3 + |B|^4 + c₁*(c₂+1) + c₃ + c₄ + c₅
  have hB0 := abs_nonneg B
  have hB3 : 0 ≤ |B|^3 := by positivity
  have hB4 : 0 ≤ |B|^4 := by positivity
  have h₁₂ : 0 ≤ c₁*(c₂+1) := by positivity
  have hc1 : 1 ≤ c := by unfold c; linarith
  refine ⟨10000*c^5,by positivity,?_⟩
  intro n m N _ _ hn hN F G x y
  obtain ⟨l,-,hl,-,hJB⟩ := hB n m N hn hN x y
  obtain ⟨l',-,-,hl',hJB'⟩ := hB n m N hn hN x x
  rw [hl' rfl] at hJB'
  let f := fun j => P.ringImage n m N j x y
  have f0 (j) : 0 ≤ f j := P.image_nonneg hn m N j x y
  have hsum := P.image_periodic hn hN m x y
  have hsum' := P.image_periodic hn hN m x x
  obtain ⟨r₄,e₄,r40,r4B⟩ := even_powers f0 hsum.summable l 3
  obtain ⟨r₃,e₃,r30,r3B⟩ := even_powers f0 hsum.summable l 2
  let J := P.evenFar x y l
  let J₀ := P.evenFar x x 0
  have J0 : 0 ≤ J := tsum_nonneg fun j => by split_ifs <;> [exact le_rfl; exact f0 j]
  have J00 : 0 ≤ J₀ := tsum_nonneg fun j => by
    split_ifs <;> [exact le_rfl; exact P.image_nonneg hn m N j x x]
  have JB : J ≤ |B| := hJB.trans (le_abs_self B)
  have J0B : J₀ ≤ |B| := hJB'.trans (le_abs_self B)
  have eC : (P.ring_valid n m N).C x y = f l + J := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.tsum_eq_add_tsum_ite l
  have eC' : (P.ring_valid n m N).C x x = P.ringImage n m N 0 x x + J₀ := by
    rw [← hsum'.tsum_eq]
    exact hsum'.summable.tsum_eq_add_tsum_ite 0
  let p := F.u (P.instant x.1)
  let q := F.u (P.instant y.1)
  have hp : 1 ≤ p ∧ p ≤ 5 := P.root_one hℓ hT _
  have hq : 1 ≤ q ∧ q ≤ 5 := P.root_one hℓ hT _
  have p0 : 0 < p := by linarith [hp.1]
  have q0 : 0 < q := by linarith [hq.1]
  have fx : G.f x = p^2 := rfl
  have fy : G.f y = q^2 := rfl
  have kxy : G.KT x y = (f l + J)/(p*q) := by
    change (P.ring_valid n m N).C x y / √(p^2*q^2) = _
    rw [eC,← mul_pow,sqrt_sq (mul_pos p0 q0).le]
  have kxx : G.KT x x = (P.ringImage n m N 0 x x + J₀)/p^2 := by
    change (P.ring_valid n m N).C x x / √(p^2*p^2) = _
    rw [eC',← sq,sqrt_sq (pow_pos p0 2).le]
  obtain ⟨g₁,g₂,g₃⟩ := hreg n m N hn hN x y
  obtain ⟨g₁',-,-⟩ := hreg n m N hn hN x x
  let D := G.C x y - G.KT x y
  let D₀ := G.C x x - G.KT x x
  let γ := P.srGap F x y
  let τ := P.evenTime x y l
  let a := f l/(p*q)
  have hpq := (mul_pos p0 q0).ne'
  have ea : a*(p*q) = f l := div_mul_cancel₀ _ hpq
  have γ0 : 0 ≤ γ := sqrt_nonneg _
  have τ0 : 0 ≤ τ := abs_nonneg _
  have cC : G.C x y = a + (J/(p*q) + D) := by
    change _ = f l/(p*q) + (J/(p*q) + (G.C x y - G.KT x y))
    rw [kxy]
    ring
  have cd : P.srDiag F x = D₀ + J₀/p^2 := by
    change G.C x x - P.ringImage n m N 0 x x / p^2 = G.C x x - G.KT x x + J₀/p^2
    rw [kxx]
    ring
  have hC0 : 0 ≤ G.C x y := by
    have hp' := P.chart_heat hℓ hT hn m N
    have hC : freeResolvent G.mesh.kernel 1 = G.C := G.ok.free_eq hp'
    rw [← hC]
    exact freeResolvent_nonneg hp' x y
  obtain ⟨i₁,i₂⟩ := htime n m N hn hN x y l hl
  obtain ⟨j₁,j₂⟩ := hfac n m N x y l hl
  have hfar' : |J - J₀| ≤ c₁*(c₂+1)*(γ+τ) := by
    refine (hfar n m N hn hN x y l hl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h₁
    have := hgap n m N hn hN x y l hl
    change P.evenGap x y ≤ c₂*(γ+τ) at this
    change P.evenGap x y + τ ≤ _
    linarith
  have hh := even_reals (c := c) (a := a) (p := p) (q := q) (J := J) (J₀ := J₀) (D := D) (D₀ := D₀)
    (γ := γ) (τ := τ) (b := P.srBend F (P.instant x.1) (P.instant y.1)) (r₃ := r₃) (r₄ := r₄)
    hc1 hp hq (div_nonneg (f0 l) (mul_pos p0 q0).le)
    ⟨J0,JB.trans (by unfold c; linarith)⟩ ⟨J00,J0B.trans (by unfold c; linarith)⟩
    (g₁.trans (by unfold c; linarith)) (g₁'.trans (by unfold c; linarith))
    ⟨γ0,g₂.trans (by unfold c; linarith)⟩ ⟨τ0,i₂.trans (by unfold c; linarith)⟩
    (g₃.trans (mul_le_mul_of_nonneg_right (by unfold c; linarith) γ0))
    (hfar'.trans (mul_le_mul_of_nonneg_right (by unfold c; linarith) (add_nonneg γ0 τ0)))
    (j₁.trans (mul_le_mul_of_nonneg_right (by unfold c; linarith) τ0))
    (by rw [ea]; exact i₁.trans (by unfold c; linarith))
    (j₂.trans (mul_le_mul_of_nonneg_right (by unfold c; linarith) (sq_nonneg _)))
    ⟨r30,(r3B.trans (pow_le_pow_left₀ J0 JB 3)).trans (by unfold c; linarith)⟩
    ⟨r40,(r4B.trans (pow_le_pow_left₀ J0 JB 4)).trans (by unfold c; linarith)⟩
    (by rw [← cC]; exact hC0)
  rw [← cC,ea] at hh
  have e₄' : (∑' j, P.ringImage n m N j x y^4) = f l^4 + r₄ := e₄
  have e₃' : (∑' j, P.ringImage n m N j x y^3) = f l^3 + r₃ := e₃
  change |G.C x y^4 - (∑' j, P.ringImage n m N j x y^4)/((p^2)^2*(q^2)^2) -
    4*P.srDiag F x*((∑' j, P.ringImage n m N j x y^3)/(q^2)^3) +
    (∑' j, P.ringImage n m N j x y^4)*P.srBend F (P.instant x.1) (P.instant y.1)/
      (2*(p^2)^2*(q^2)^3)| ≤ _
  rw [e₄',e₃',cd]
  exact hh

end Ordered.Charts.Physical
end
