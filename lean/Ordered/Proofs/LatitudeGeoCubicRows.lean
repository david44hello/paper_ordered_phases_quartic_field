-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoCubicCompare

/-! Splitting of the cube row at a flat ball, and the uniform row bounds. -/
@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Set
open scoped Topology Classical
namespace Ordered.CubicWindow
open Charts Thermal
namespace Flat

variable {I : Type*} [Fintype I] {G : Mesh I} {h : ℝ} {site : I → Lattice} {on : I → Prop}
  {Z : Set Lattice} (X : Flat G h site on Z) {A : ℝ}

include X

/-- Sums over the lattice ball are sums over the vertices of the ball. -/
theorem ball_sum {i : I} {ρ : ℝ} (hroom : Room h site Z i ρ) (F : Lattice → ℝ) :
    ∑ z ∈ (gap_finite X.pos 0 (ρ^2)).toFinset, F z =
      ∑ j ∈ univ.filter (Near h site on i ρ), F (site j - site i) := by
  symm
  have hg (z : Lattice) : gap h 0 (z - site i) = gap h (center h site i) z := by
    apply Finset.sum_congr rfl
    intro k _
    simp [center]
    ring
  apply Finset.sum_bij (fun j _ => site j - site i)
  · intro j hj
    have hj' : Near h site on i ρ j := by simpa using hj
    simpa [hg] using hj'.2
  · intro j hj k hk he
    have hj' : Near h site on i ρ j := by simpa using hj
    have hk' : Near h site on i ρ k := by simpa using hk
    exact X.inj _ _ hj'.1 hk'.1 (sub_left_injective he)
  · intro z hz
    have hz' : gap h 0 z < ρ^2 := by simpa using hz
    have h1 : gap h (center h site i) (z + site i) < ρ^2 := by
      rw [← hg,add_sub_cancel_right]
      exact hz'
    obtain ⟨j,hj,hs⟩ := X.node _ (hroom _ h1)
    refine ⟨j,?_,by rw [hs,add_sub_cancel_right]⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hj,by rwa [hs]⟩
  · intros; rfl

/-- The cube difference at a point, split at a flat ball. -/
theorem split (hh1 : h ≤ 1) (C : I → I → ℝ) {i : I} {ρ : ℝ} (hρ : 0 < ρ) (hh : h ≤ ρ/2)
    (hroom : Room h site Z i ρ) :
    h^3*∑' z, E h z^3 - ∑ j, G.w j*C i j^3 = cubeTail h ρ +
      ∑ j, G.w j*(if Near h site on i ρ j then E h (site j - site i)^3 - C i j^3 else -C i j^3) := by
  rw [cube_split X.pos hh1 hρ hh,X.ball_sum hroom,Finset.sum_filter]
  have : ∑ j, G.w j*(if Near h site on i ρ j then E h (site j - site i)^3 - C i j^3 else -C i j^3) =
      ∑ j, (if Near h site on i ρ j then h^3*E h (site j - site i)^3 else 0) - ∑ j, G.w j*C i j^3 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rename_i hj
      rw [X.weight j hj.1 (hroom _ hj.2)]
      ring
    · ring
  rw [this]
  ring

variable (hp : MarkovHeatSemigroup G.w G.matrix G.kernel A)
include hp

omit X hp [Fintype I] in
theorem cube_gap {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : |b-a| ≤ M) :
    |a^3 - b^3| ≤ 5*M*a^2 + 3*M^3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have h1 : b ≤ a+M := by linarith [(abs_le.mp hM).2]
  have h2 : a^3 - b^3 = (a-b)*(a^2+a*b+b^2) := by ring
  rw [h2,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a^2+a*b+b^2),abs_sub_comm]
  have h3 : a^2+a*b+b^2 ≤ 5*a^2+3*M^2 := by nlinarith [sq_nonneg (a-M),mul_le_mul_of_nonneg_left h1 ha]
  calc
    _ ≤ M*(5*a^2+3*M^2) := mul_le_mul hM h3 (by positivity) hM0
    _ = _ := by ring

omit X in
theorem green_mass (g : G.Valid) (i : I) : ∑ j, G.w j*g.C i j = 1 := by
  rw [← Mesh.Valid.free_eq hp g]
  have := freeResolvent_row_sum hp (v := 1) one_pos i
  rwa [div_one] at this

/-- Uniform bound of the cube difference. -/
theorem cube_bound {ρ W : ℝ} (hρ : 0 < ρ) (hW : ∑ j, G.w j ≤ W) (g : G.Valid) {i : I} (hi : on i)
    (hh : h ≤ ρ/4) (hh1 : h ≤ 1) (hroom : Room h site Z i (2*ρ)) {K T : ℝ}
    (hK : ∀ S : Finset Lattice, (∀ z ∈ S, gap h 0 z < ρ^2) → ∑ z ∈ S, h^3*E h z^2 ≤ K)
    (hT : |cubeTail h ρ| ≤ T) :
    |h^3*∑' z, E h z^3 - ∑ j, G.w j*g.C i j^3| ≤
      T + 5*compareConst A ρ*K + 3*compareConst A ρ^3*W + compareConst A ρ^2 := by
  have hpos := X.pos
  let M := compareConst A ρ
  have hM : 0 ≤ M := compare_nn hp hρ
  have hroom' : Room h site Z i ρ := fun z hz => hroom z (hz.trans_le (pow_le_pow_left₀ hρ.le (by linarith) 2))
  rw [X.split hh1 g.C hρ (by linarith) hroom']
  have hterm (j : I) : |G.w j*(if Near h site on i ρ j then E h (site j - site i)^3 - g.C i j^3 else -g.C i j^3)| ≤
      5*M*(if Near h site on i ρ j then h^3*E h (site j - site i)^2 else 0) + 3*M^3*G.w j + M^2*(G.w j*g.C i j) := by
    have hw := (g.pos j).le
    have hC := green_nn hp g i j
    have h3 : 0 ≤ M^2*(G.w j*g.C i j) := by positivity
    rw [abs_mul,abs_of_nonneg hw]
    split
    · rename_i hj
      have h1 := X.compare hp g hi hρ hh hroom (site j) hj.2
      rw [error,X.lift_at _ hj.1] at h1
      have h2 := cube_gap (E_nn hpos (site j - site i)) hC h1
      rw [X.weight j hj.1 (hroom' _ hj.2)] at hw h3 ⊢
      have := mul_le_mul_of_nonneg_left h2 hw
      calc
        _ ≤ _ := this
        _ = 5*M*(h^3*E h (site j - site i)^2) + 3*M^3*h^3 := by unfold M; ring
        _ ≤ _ := by linarith
    · rename_i hj
      have h1 := X.outside hp g hi hρ hh hroom j hj
      have h2 : g.C i j^3 ≤ M^2*g.C i j := by
        have := pow_le_pow_left₀ hC h1 2
        calc
          _ = g.C i j^2*g.C i j := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this hC
      rw [abs_neg,abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left h2 hw
      have h4 : 0 ≤ 3*M^3*G.w j := by positivity
      linarith
  have hsum : |∑ j, G.w j*(if Near h site on i ρ j then E h (site j - site i)^3 - g.C i j^3 else -g.C i j^3)| ≤
      5*M*K + 3*M^3*W + M^2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans ?_)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
      green_mass hp g i,mul_one,← Finset.sum_filter,← X.ball_sum hroom' (fun z => h^3*E h z^2)]
    have h1 := hK (gap_finite X.pos 0 (ρ^2)).toFinset fun z hz => show gap h 0 z < ρ^2 by simpa using hz
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 5*M)
    have h3 := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 3*M^3)
    linarith
  have := abs_add_le (cubeTail h ρ) (∑ j, G.w j*(if Near h site on i ρ j then E h (site j - site i)^3 - g.C i j^3 else -g.C i j^3))
  change _ ≤ T + 5*M*K + 3*M^3*W + M^2
  linarith

/-- The increment of a coupling which is Lipschitz in the flat ball and bounded outside. -/
theorem increment_bound {ρ W K : ℝ} (hρ : 0 < ρ) (hW : ∑ j, G.w j ≤ W) (g : G.Valid) {i : I} (hi : on i)
    (hh : h ≤ ρ/4) (hroom : Room h site Z i (2*ρ))
    (hK : ∀ S : Finset Lattice, (∀ z ∈ S, gap h 0 z < ρ^2) → ∑ z ∈ S, h^3*E h z^2 ≤ K)
    (q : I → ℝ) {Q Λ : ℝ} (hQ : ∀ j, |q j| ≤ Q) (hΛ : 0 ≤ Λ)
    (hq : ∀ j, Near h site on i ρ j → |q i - q j| ≤ Λ*‖pt h (site j - site i)‖) :
    |G.increment g.C q i| ≤ 4*Λ*(34992*K + compareConst A ρ^3*ρ*W) + 2*Q*compareConst A ρ^2 := by
  have hpos := X.pos
  let M := compareConst A ρ
  have hM : 0 ≤ M := compare_nn hp hρ
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ i)
  have hroom' : Room h site Z i ρ := fun z hz => hroom z (hz.trans_le (pow_le_pow_left₀ hρ.le (by linarith) 2))
  have hterm (j : I) : |G.w j*(q i - q j)*g.C i j^3| ≤
      4*Λ*34992*(if Near h site on i ρ j then h^3*E h (site j - site i)^2 else 0) + 4*Λ*(M^3*ρ)*G.w j +
        2*Q*M^2*(G.w j*g.C i j) := by
    have hw := (g.pos j).le
    have hC := green_nn hp g i j
    have h3 : 0 ≤ 2*Q*M^2*(G.w j*g.C i j) := by positivity
    have h4 : 0 ≤ 4*Λ*(M^3*ρ)*G.w j := by positivity
    rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg (by positivity : 0 ≤ g.C i j^3)]
    split
    · rename_i hj
      have h1 := X.compare hp g hi hρ hh hroom (site j) hj.2
      rw [error,X.lift_at _ hj.1] at h1
      let e := E h (site j - site i)
      let d := ‖pt h (site j - site i)‖
      have he : 0 ≤ e := E_nn hpos _
      have hd : 0 ≤ d := norm_nonneg _
      have hdr : d ≤ ρ := by
        apply le_of_sq_le_sq _ hρ.le
        rw [← gap_origin]
        refine le_trans (le_of_eq ?_) hj.2.le
        apply Finset.sum_congr rfl
        intro k _
        simp [center]
        ring
      have hed : e*d ≤ 34992 := by
        have := E_near hpos (le_refl 0) (site j - site i) (pt h (site j - site i)) fun k => by simp [pt_apply]
        linarith
      have h5 : g.C i j ≤ e+M := by linarith [(abs_le.mp h1).2]
      have h6 : g.C i j^3 ≤ 4*(e^3+M^3) := by
        refine (pow_le_pow_left₀ hC h5 3).trans ?_
        nlinarith [mul_nonneg (add_nonneg he hM) (sq_nonneg (e-M))]
      have h7 : d*g.C i j^3 ≤ 4*(34992*e^2+M^3*ρ) := by
        calc
          _ ≤ d*(4*(e^3+M^3)) := mul_le_mul_of_nonneg_left h6 hd
          _ = 4*((e*d)*e^2 + M^3*d) := by ring
          _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right hed (sq_nonneg e)
            have := mul_le_mul_of_nonneg_left hdr (by positivity : 0 ≤ M^3)
            linarith
      have h8 : |q i - q j| * g.C i j^3 ≤ Λ*(4*(34992*e^2+M^3*ρ)) := by
        calc
          _ ≤ Λ*d*g.C i j^3 := mul_le_mul_of_nonneg_right (hq j hj) (by positivity)
          _ = Λ*(d*g.C i j^3) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h7 hΛ
      have h9 := mul_le_mul_of_nonneg_left h8 hw
      rw [X.weight j hj.1 (hroom' _ hj.2)] at h9 h3 h4 ⊢
      calc
        _ = h^3*(|q i - q j| * g.C i j^3) := by ring
        _ ≤ _ := h9
        _ = 4*Λ*34992*(h^3*e^2) + 4*Λ*(M^3*ρ)*h^3 := by ring
        _ ≤ _ := by linarith
    · rename_i hj
      have h1 := X.outside hp g hi hρ hh hroom j hj
      have h2 := pow_le_pow_left₀ hC h1 2
      have h5 : |q i - q j| ≤ 2*Q := by linarith [abs_sub (q i) (q j),hQ i,hQ j]
      rw [mul_zero,zero_add]
      calc
        _ = |q i - q j| * g.C i j^2*(G.w j*g.C i j) := by ring
        _ ≤ 2*Q*M^2*(G.w j*g.C i j) := mul_le_mul_of_nonneg_right
          (mul_le_mul h5 h2 (sq_nonneg _) (by positivity)) (mul_nonneg hw hC)
        _ ≤ _ := by linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    green_mass hp g i,mul_one,← Finset.sum_filter,← X.ball_sum hroom' (fun z => h^3*E h z^2)]
  have h1 := hK (gap_finite X.pos 0 (ρ^2)).toFinset fun z hz => show gap h 0 z < ρ^2 by simpa using hz
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4*Λ*34992)
  have h3 := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 4*Λ*(M^3*ρ))
  change _ ≤ 4*Λ*(34992*K + M^3*ρ*W) + 2*Q*M^2
  linarith

end Flat

/-- The exterior lattice cube is bounded uniformly in the spacing. -/
theorem tail_bounded {r : ℝ} (hr : 0 < r) : ∃ T : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ r/2 → |cubeTail h r| ≤ T := by
  obtain ⟨K,-,hK⟩ := tail_major hr
  refine ⟨∫ x : Pt, K*(1+‖x‖)^(-(6:ℝ)),fun h hh h1 h2 => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (major_int K) (ae_of_all _ (hK h hh h1 h2))

end Ordered.CubicWindow
end
