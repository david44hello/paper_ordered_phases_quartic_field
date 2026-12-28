-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRowsDyadic

/-! Rows of powers of the resolvent near a site. The square and the power 5/2 are integrable and have a small mass at small distance. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Rows
open Scale ScaleEvolution Thermal

lemma pow_case {y t : ℝ} (hy : 0 ≤ y) (h : y ≤ 2*t) (ht : 0 ≤ t) (h1 : t ≤ 1) (m : ℕ) :
    y^(m+1) ≤ 2^(m+1)*t := by
  refine (pow_le_pow_left₀ hy h _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ht h1 (Nat.succ_ne_zero m)) (by positivity)

lemma ratio {s e t : ℝ} (hs : 0 < s) (he : 0 < e) (h : e ≤ 2*s*t) : 0 ≤ e/s ∧ e/s ≤ 2*t :=
  ⟨by positivity,(div_le_iff₀ hs).mpr (h.trans_eq (by ring))⟩

section Scalar
variable {s e t x a b : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (ht : 0 < t)
  (ht1 : t ≤ 1) (hc : s ≤ e*t ∨ e ≤ 2*s*t) (ha : 0 ≤ a) (hb : 0 ≤ b)
include hs hs1 he he1 ht ht1 hc ha hb

omit ht1 in
lemma scalar_square (h1 : x ≤ a*s^8) (h2 : x ≤ b*e^4*s^4) : x/s^4 ≤ (a+2*b)*(e*t) := by
  have het := mul_pos he ht
  rcases hc with h | h
  · calc
      _ ≤ a*s^8/s^4 := by gcongr
      _ = a*(s*s^3) := by field_simp
      _ ≤ a*(e*t*1) := by
        gcongr
        exact pow_le_one₀ hs.le hs1
      _ ≤ _ := by nlinarith [mul_nonneg hb het.le]
  · calc
      _ ≤ b*e^4*s^4/s^4 := by gcongr
      _ = b*(e*(e*e^2)) := by field_simp
      _ ≤ b*(e*(2*1*t*1)) := by
        gcongr
        · exact h.trans (by gcongr)
        · exact pow_le_one₀ he.le he1
      _ ≤ _ := by nlinarith [mul_nonneg ha het.le]

lemma scalar_half (h1 : x ≤ a*s^8) (h2 : x ≤ b*e^4*s^4) : x/s^6 ≤ (a+4*b)*(e*t) := by
  have het := mul_pos he ht
  rcases hc with h | h
  · calc
      _ ≤ a*s^8/s^6 := by gcongr
      _ = a*(s*s) := by field_simp
      _ ≤ a*(e*t*1) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hb het.le]
  · obtain ⟨h0,hy⟩ := ratio hs he h
    have hp := pow_case h0 hy ht.le ht1 1
    norm_num at hp
    calc
      _ ≤ b*e^4*s^4/s^6 := by gcongr
      _ = b*(e*e*(e/s)^2) := by field_simp
      _ ≤ b*(e*1*(4*t)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg ha het.le]

omit he1 ht1 in
/-- The product of a row and an increment, for any weight in Young's inequality. -/
lemma scalar_increment {y j : ℝ} (hj : 0 ≤ j) (h1 : x ≤ a*s^8) (h2 : x ≤ b*e^4*s^4)
    (hy : ∀ m : ℝ, 0 < m → y ≤ (m*x + j*s^12/m)/2) : y/s^8 ≤ (a+b+2*j)*(e*t) := by
  have het := mul_pos he ht
  rcases hc with h | h
  · calc
      _ ≤ (s^2*(a*s^8) + j*s^12/s^2)/2/s^8 := by
        gcongr
        exact (hy (s^2) (by positivity)).trans (by gcongr)
      _ = (a+j)/2*(s*s) := by field_simp
      _ ≤ (a+j)/2*(e*t*1) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg ha het.le,mul_nonneg hb het.le,mul_nonneg hj het.le]
  · calc
      _ ≤ (s^4/e^2*(b*e^4*s^4) + j*s^12/(s^4/e^2))/2/s^8 := by
        gcongr
        exact (hy (s^4/e^2) (by positivity)).trans (by gcongr)
      _ = (b+j)/2*(e*e) := by field_simp
      _ ≤ (b+j)/2*(e*(2*1*t)) := by
        gcongr
        exact h.trans (by gcongr)
      _ ≤ _ := by nlinarith [mul_nonneg ha het.le,mul_nonneg hb het.le,mul_nonneg hj het.le]

lemma scalar_moment (h1 : x ≤ a*s^16 ∨ s = 1) (h2 : x ≤ b*e^12*s^4) :
    x/s^12 ≤ (a+256*b)*(e*t) := by
  have het := mul_pos he ht
  rcases hc with h | h
  · rcases h1 with h1 | h1
    · calc
        _ ≤ a*s^16/s^12 := by gcongr
        _ = a*(s*s^3) := by field_simp
        _ ≤ a*(e*t*1) := by
          gcongr
          exact pow_le_one₀ hs.le hs1
        _ ≤ _ := by nlinarith [mul_nonneg hb het.le]
    · subst h1
      have h10 : e^12 ≤ 1 := pow_le_one₀ he.le he1
      have hbe : b*e^12 ≤ b*(e*t) := mul_le_mul_of_nonneg_left (h10.trans h) hb
      norm_num at h2 ⊢
      nlinarith [mul_nonneg ha het.le,mul_nonneg hb het.le]
  · obtain ⟨h0,hy⟩ := ratio hs he h
    have hp := pow_case h0 hy ht.le ht1 7
    norm_num at hp
    calc
      _ ≤ b*e^12*s^4/s^12 := by gcongr
      _ = b*(e*e^3*(e/s)^8) := by field_simp
      _ ≤ b*(e*1*(256*t)) := by
        gcongr
        exact pow_le_one₀ he.le he1
      _ ≤ _ := by nlinarith [mul_nonneg ha het.le]

end Scalar

variable {I : Type} [Fintype I] {w : I → ℝ} {L : I → I → ℝ} {T : ℝ → I → I → ℝ}
  {A V M r₁ η₀ η : ℝ} {K ρ : I → I → ℝ}

def squareBound (A M : ℝ) := 13*(2*(16*A)*(4+2*(4*M)))
def halfBound (A M : ℝ) := 13*(5*(16*A*Real.sqrt (16*A))*(4+4*(4*M)))

lemma radius_root (n : ℕ) : 0 < root (Scale.radius n) ∧ root (Scale.radius n) ≤ 1 ∧
    root (Scale.radius n)^4 = Scale.radius n :=
  ⟨root_pos (Scale.radius_pos n),root_le_one (Scale.radius_le_one n),
    root_four (Scale.radius_pos n).le⟩

variable (h : RowInput w L T A V M r₁ η₀ K ρ) (hr : r₁ ≤ 1) (h0 : 0 < η) (hη : η₀ ≤ η)
  (h1 : η ≤ r₁)
include h hr h0 hη h1

/-- The mass of one slice near a site in terms of the fourth roots of radius and distance. -/
lemma slice_bounds (n : ℕ) (i : I) :
    let x := ∑ j, RowInput.close w ρ η i j * Windows.slice T n i j
    x ≤ 4*root (Scale.radius n)^8 ∧ x ≤ 4*M*root η^4*root (Scale.radius n)^4 := by
  have e1 := (radius_root n).2.2
  have hM := h.nonneg (h0.le.trans h1) i
  refine ⟨(h.slice_small η n i).trans_eq ?_,
    (h.slice_large hM h0 hη (h1.trans hr) n i).trans_eq ?_⟩
  · rw [show root (Scale.radius n)^8 = (root (Scale.radius n)^4)^2 by ring,e1]
  · rw [e1,root_four h0.le]

theorem square_row (i : I) :
    ∑ j, RowInput.close w ρ η i j * freeResolvent T 1 i j^2 ≤ squareBound A M*root η := by
  have ha := h.heat.hA₀
  have hM := h.nonneg (h0.le.trans h1) i
  have he := root_pos h0
  obtain ⟨k,hk⟩ := exists_scale h0 (h1.trans hr)
  have hs := sum_limit (RowInput.close_nonneg h.heat ρ η i) (f := fun n j => Windows.slice T n i j)
    (fun j => Windows.series h.heat i j) (F := fun x => x^2) (by fun_prop)
    (fun n => 2*(2*(8*A)/Scale.radius n))
    (fun j N => prefix_function (by positivity) (fun n => Windows.nonneg h.heat n i j)
      (fun n => Windows.sup h.heat n i j) (fun x => x^2) (fun u => 2*u) (by norm_num)
      (fun a b u ha hab hbu => by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbu)]) N)
    (B := 2*(16*A)*(4+2*(4*M))*root η) (by positivity) k (fun n => ?_)
  · exact hs.trans_eq (by unfold squareBound; ring)
  obtain ⟨b1,b2⟩ := slice_bounds h hr h0 hη h1 n i
  obtain ⟨q0,q1,q2⟩ := radius_root n
  have hh := scalar_square q0 q1 he (root_le_one (h1.trans hr)) (decay_pos k n) (hk n)
    (by norm_num) (by positivity : 0 ≤ 4*M) b1 b2
  rw [q2] at hh
  calc
    _ = 2*(16*A)*((∑ j, RowInput.close w ρ η i j * Windows.slice T n i j)/Scale.radius n) := by ring
    _ ≤ 2*(16*A)*((4+2*(4*M))*(root η*decay k n)) := by gcongr
    _ = _ := by ring

theorem half_row (i : I) :
    ∑ j, RowInput.close w ρ η i j * (freeResolvent T 1 i j^2*Real.sqrt (freeResolvent T 1 i j)) ≤
      halfBound A M*root η := by
  have ha := h.heat.hA₀
  have hM := h.nonneg (h0.le.trans h1) i
  have he := root_pos h0
  obtain ⟨k,hk⟩ := exists_scale h0 (h1.trans hr)
  have hs := sum_limit (RowInput.close_nonneg h.heat ρ η i) (f := fun n j => Windows.slice T n i j)
    (fun j => Windows.series h.heat i j) (F := fun x => x^2*Real.sqrt x) (by fun_prop)
    (fun n => 5*(2*(8*A)/Scale.radius n*Real.sqrt (2*(8*A)/Scale.radius n)))
    (fun j N => prefix_function (by positivity) (fun n => Windows.nonneg h.heat n i j)
      (fun n => Windows.sup h.heat n i j) (fun x => x^2*Real.sqrt x) (fun u => 5*(u*Real.sqrt u))
      (by norm_num) half_increment N)
    (B := 5*(16*A*Real.sqrt (16*A))*(4+4*(4*M))*root η) (by positivity) k (fun n => ?_)
  · exact hs.trans_eq (by unfold halfBound; ring)
  obtain ⟨b1,b2⟩ := slice_bounds h hr h0 hη h1 n i
  obtain ⟨q0,q1,q2⟩ := radius_root n
  have hh := scalar_half q0 q1 he (root_le_one (h1.trans hr)) (decay_pos k n) (decay_le k n) (hk n)
    (by norm_num) (by positivity : 0 ≤ 4*M) b1 b2
  have hq : 2*(8*A)/Scale.radius n*Real.sqrt (2*(8*A)/Scale.radius n) =
      16*A*Real.sqrt (16*A)/root (Scale.radius n)^6 := by
    have hp : Real.sqrt (Scale.radius n) = root (Scale.radius n)^2 :=
      (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    rw [Real.sqrt_div (by positivity),show 2*(8*A) = 16*A by ring,hp]
    nth_rw 1 [← q2]
    field_simp
  rw [hq]
  calc
    _ = 5*(16*A*Real.sqrt (16*A))*((∑ j, RowInput.close w ρ η i j * Windows.slice T n i j)/
        root (Scale.radius n)^6) := by ring
    _ ≤ 5*(16*A*Real.sqrt (16*A))*((4+4*(4*M))*(root η*decay k n)) := by gcongr
    _ = _ := by ring

/-- The square row of the bounded kernel. -/
lemma change_row (i : I) :
    ∑ j, RowInput.close w ρ η i j * (K i j-freeResolvent T 1 i j)^2 ≤ 9*M^2*root η :=
  (h.change_square (h.nonneg (h0.le.trans h1) i) hr h0 hη h1 i).trans
    (mul_le_mul_of_nonneg_left (le_root h0.le (h1.trans hr)) (by positivity))

end Ordered.Profile.Built.Rows
end
