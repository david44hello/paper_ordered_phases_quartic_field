-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRowsNear

/-! Second part of the row lemma. After one squared edge is replaced the triangle has total degree five. It is bounded by products of two edges of degree 5/2, and each of them has a small row. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Rows
open Scale ScaleEvolution Thermal

variable {I : Type} [Fintype I] {w : I → ℝ} {L : I → I → ℝ} {T : ℝ → I → I → ℝ}
  {A V M r₁ η₀ η : ℝ} {K ρ : I → I → ℝ}

/-- The power 5/2. -/
def half (x : ℝ) := x^2*Real.sqrt x
lemma half_nonneg (x : ℝ) : 0 ≤ half x := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

lemma half_add {a : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) : half (a+M) ≤ 8*(half a+half M) := by
  have hm {b : ℝ} (hb : 0 ≤ b) (h : a+M ≤ 2*b) : half (a+M) ≤ 8*half b := by
    unfold half
    have h1 : (a+M)^2 ≤ (2*b)^2 := pow_le_pow_left₀ (add_nonneg ha hM) h 2
    have h2 : Real.sqrt (a+M) ≤ 2*Real.sqrt b := by
      refine (Real.sqrt_le_sqrt (h.trans (by linarith : 2*b ≤ 2^2*b))).trans_eq ?_
      rw [Real.sqrt_mul (by positivity),Real.sqrt_sq zero_le_two]
    calc
      _ ≤ (2*b)^2*(2*Real.sqrt b) := by gcongr
      _ = _ := by ring
  rcases le_total a M with h | h
  · exact (hm hM (by linarith)).trans (by linarith [half_nonneg a])
  · exact (hm ha (by linarith)).trans (by linarith [half_nonneg M])

lemma young {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : p*q^3*r ≤ p^5+q^5+r^5 := by
  have hm {m : ℝ} (h1 : p ≤ m) (h2 : q ≤ m) (h3 : r ≤ m) : p*q^3*r ≤ m^5 := by
    have h0 := hp.trans h1
    calc
      _ ≤ m*m^3*m := by gcongr
      _ = _ := by ring
  have p5 := pow_nonneg hp 5
  have q5 := pow_nonneg hq 5
  have r5 := pow_nonneg hr 5
  rcases le_total p q with h | h <;> rcases le_total q r with h' | h' <;>
    rcases le_total p r with h'' | h''
  all_goals first
    | exact (hm (m := r) (by linarith) (by linarith) le_rfl).trans (by linarith)
    | exact (hm (m := q) (by linarith) le_rfl (by linarith)).trans (by linarith)
    | exact (hm (m := p) le_rfl (by linarith) (by linarith)).trans (by linarith)

/-- One edge of degree one and two edges of degree two. -/
lemma degree_five {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b^2*c^2 ≤ half a*half b+half b*half c+half c*half a := by
  have hx := Real.sqrt_nonneg a
  have hy := Real.sqrt_nonneg b
  have hz := Real.sqrt_nonneg c
  have h := young (mul_nonneg hx hy) (mul_nonneg hy hz) (mul_nonneg hz hx)
  unfold half
  have ea := Real.sq_sqrt ha
  have eb := Real.sq_sqrt hb
  have ec := Real.sq_sqrt hc
  set x := Real.sqrt a
  set y := Real.sqrt b
  set z := Real.sqrt c
  rw [← ea,← eb,← ec]
  calc
    _ = x*y*(y*z)^3*(z*x) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- The size of an edge of either kernel. -/
def size (k c : ℝ) := c+|k-c|

lemma edge_change {k c : ℝ} (hc : 0 ≤ c) (h : |k-c| ≤ M) :
    |k^2-c^2| ≤ 2*M*size k c ∧ k^2 ≤ size k c^2 ∧ c^2 ≤ size k c^2 ∧ 0 ≤ size k c := by
  have hd := abs_nonneg (k-c)
  have h0 : 0 ≤ size k c := add_nonneg hc hd
  have hk : |k| ≤ size k c := by
    unfold size
    conv_lhs => rw [show k = c+(k-c) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hc])
  refine ⟨?_,?_,pow_le_pow_left₀ hc (le_add_of_nonneg_right hd) 2,h0⟩
  · rw [show k^2-c^2 = (k-c)*(k+c) by ring,abs_mul]
    have hs : |k+c| ≤ 2*size k c := (abs_add_le _ _).trans (by
      rw [abs_of_nonneg hc]
      have : c ≤ size k c := le_add_of_nonneg_right hd
      linarith)
    calc
      _ ≤ M*(2*size k c) := by
        have := hd.trans h
        gcongr
      _ = _ := by ring
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hk 2

lemma triangle_change {k₁ k₂ k₃ c₁ c₂ c₃ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) (h3 : 0 ≤ c₃)
    (hM : 0 ≤ M) (e1 : |k₁-c₁| ≤ M) (e2 : |k₂-c₂| ≤ M) (e3 : |k₃-c₃| ≤ M) :
    |k₁^2*k₂^2*k₃^2-c₁^2*c₂^2*c₃^2| ≤ 6*M*(half (size k₁ c₁)*half (size k₂ c₂)+
      half (size k₂ c₂)*half (size k₃ c₃)+half (size k₃ c₃)*half (size k₁ c₁)) := by
  obtain ⟨a1,b1,d1,p1⟩ := edge_change h1 e1
  obtain ⟨a2,b2,d2,p2⟩ := edge_change h2 e2
  obtain ⟨a3,b3,d3,p3⟩ := edge_change h3 e3
  set x := size k₁ c₁
  set y := size k₂ c₂
  set z := size k₃ c₃
  have he : k₁^2*k₂^2*k₃^2-c₁^2*c₂^2*c₃^2 = (k₁^2-c₁^2)*(k₂^2*k₃^2)+
      (k₂^2-c₂^2)*(c₁^2*k₃^2)+(k₃^2-c₃^2)*(c₁^2*c₂^2) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul (k₁^2-c₁^2),abs_mul (k₂^2-c₂^2),abs_mul (k₃^2-c₃^2),
    abs_of_nonneg (by positivity : 0 ≤ k₂^2*k₃^2),
    abs_of_nonneg (by positivity : 0 ≤ c₁^2*k₃^2),abs_of_nonneg (by positivity : 0 ≤ c₁^2*c₂^2)]
  calc
    _ ≤ 2*M*x*(y^2*z^2)+2*M*y*(x^2*z^2)+2*M*z*(x^2*y^2) := by gcongr
    _ = 2*M*(x*y^2*z^2+y*z^2*x^2+z*x^2*y^2) := by ring
    _ ≤ 2*M*((half x*half y+half y*half z+half z*half x)+
        (half y*half z+half z*half x+half x*half y)+
        (half z*half x+half x*half y+half y*half z)) := by
      gcongr
      · exact degree_five p1 p2 p3
      · exact degree_five p2 p3 p1
      · exact degree_five p3 p1 p2
    _ = _ := by ring

def edgeBound (A M : ℝ) := 8*(halfBound A M+Real.sqrt M*(9*M^2))
def triangleBound (A M : ℝ) := 18*M*edgeBound A M^2

variable (h : RowInput w L T A V M r₁ η₀ K ρ) (hr : r₁ ≤ 1) (h0 : 0 < η) (hη : η₀ ≤ η)
  (h1 : η ≤ r₁) (hM : 0 ≤ M)
include h hr h0 hη h1 hM

omit hM in
lemma edge_row (i : I) :
    ∑ j, RowInput.close w ρ η i j*half (size (K i j) (freeResolvent T 1 i j)) ≤
      edgeBound A M*root η := by
  have hc (j : I) := RowInput.close_nonneg h.heat ρ η i j
  calc
    _ ≤ ∑ j, RowInput.close w ρ η i j*(8*(half (freeResolvent T 1 i j)+
        Real.sqrt M*(K i j-freeResolvent T 1 i j)^2)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [RowInput.close_mul,RowInput.close_mul]
      split
      · rename_i hj
        refine mul_le_mul_of_nonneg_left ?_ (h.weight j)
        refine (half_add (freeResolvent_nonneg h.heat i j) (abs_nonneg _)).trans ?_
        have hh : half |K i j-freeResolvent T 1 i j| ≤
            Real.sqrt M*(K i j-freeResolvent T 1 i j)^2 := by
          rw [half,sq_abs,mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h.bounded i j (hj.trans h1)))
            (sq_nonneg _)
        gcongr
      · exact le_rfl
    _ = 8*(∑ j, RowInput.close w ρ η i j*half (freeResolvent T 1 i j)+
        Real.sqrt M*∑ j, RowInput.close w ρ η i j*(K i j-freeResolvent T 1 i j)^2) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 8*(halfBound A M*root η+Real.sqrt M*(9*M^2*root η)) := by
      gcongr
      · exact half_row h hr h0 hη h1 i
      · exact change_row h hr h0 hη h1 i
    _ = _ := by unfold edgeBound; ring

theorem triangle_row :
    ∑ i, w i * |∑ j, ∑ l, if ρ i j ≤ η ∧ ρ j l ≤ η ∧ ρ l i ≤ η then
      w j * w l * (K i j^2*K j l^2*K l i^2 - freeResolvent T 1 i j^2*freeResolvent T 1 j l^2*
        freeResolvent T 1 l i^2) else 0| ≤ triangleBound A M*V*root η := by
  have ha := h.heat.hA₀
  have hη1 := h1.trans hr
  let G (i j : I) := RowInput.close w ρ η i j*half (size (K i j) (freeResolvent T 1 i j))
  have hG (i j : I) : 0 ≤ G i j := mul_nonneg (RowInput.close_nonneg h.heat ρ η i j) (half_nonneg _)
  have hE : 0 ≤ edgeBound A M := by
    unfold edgeBound halfBound
    positivity
  have hrt := (root_pos h0).le
  have hE' := mul_nonneg hE hrt
  have hR (i : I) : ∑ j, G i j ≤ edgeBound A M*root η := edge_row h hr h0 hη h1 i
  have hp (i j l : I) : |if ρ i j ≤ η ∧ ρ j l ≤ η ∧ ρ l i ≤ η then
      w j * w l * (K i j^2*K j l^2*K l i^2 - freeResolvent T 1 i j^2*freeResolvent T 1 j l^2*
        freeResolvent T 1 l i^2) else 0| ≤
      6*M*(G i j*G j l+G i l*G l j+G i j*G i l) := by
    split
    · rename_i hh
      obtain ⟨u,v,x⟩ := hh
      have hn1 : RowInput.close w ρ η i j = w j := ite_eq_left u
      have hn2 : RowInput.close w ρ η j l = w l := ite_eq_left v
      have hn3 : RowInput.close w ρ η i l = w l := ite_eq_left ((h.dist_symm l i).trans_le x)
      have hn4 : RowInput.close w ρ η l j = w j := ite_eq_left ((h.dist_symm j l).trans_le v)
      have hw := mul_nonneg (h.weight j) (h.weight l)
      rw [abs_mul,abs_of_nonneg hw]
      refine (mul_le_mul_of_nonneg_left (triangle_change (freeResolvent_nonneg h.heat i j)
        (freeResolvent_nonneg h.heat j l) (freeResolvent_nonneg h.heat l i) hM
        (h.bounded i j (u.trans h1)) (h.bounded j l (v.trans h1))
        (h.bounded l i (x.trans h1))) hw).trans_eq ?_
      unfold G
      rw [hn1,hn2,hn3,hn4,freeResolvent_symm h.heat 1 l j,freeResolvent_symm h.heat 1 i l,
        h.symm j l,h.symm l i]
      ring
    · rw [abs_zero]
      have := hG i j
      have := hG j l
      have := hG i l
      have := hG l j
      positivity
  have hq (i : I) : |∑ j, ∑ l, if ρ i j ≤ η ∧ ρ j l ≤ η ∧ ρ l i ≤ η then
      w j * w l * (K i j^2*K j l^2*K l i^2 - freeResolvent T 1 i j^2*freeResolvent T 1 j l^2*
        freeResolvent T 1 l i^2) else 0| ≤ 18*M*edgeBound A M^2*root η := by
    have chain (i : I) : ∑ j, ∑ l, G i j*G j l ≤ (edgeBound A M*root η)^2 := by
      calc
        _ = ∑ j, G i j*∑ l, G j l := Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _ |>.symm
        _ ≤ ∑ j, G i j*(edgeBound A M*root η) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hR j) (hG i j)
        _ ≤ _ := by
          rw [← Finset.sum_mul,sq]
          exact mul_le_mul_of_nonneg_right (hR i) hE'
    have swap : ∑ j, ∑ l, G i l*G l j ≤ (edgeBound A M*root η)^2 := by
      rw [Finset.sum_comm]
      exact chain i
    have pair : ∑ j, ∑ l, G i j*G i l ≤ (edgeBound A M*root η)^2 := by
      rw [← Finset.sum_mul_sum,sq]
      exact mul_le_mul (hR i) (hR i) (Finset.sum_nonneg fun j _ => hG i j) hE'
    calc
      _ ≤ ∑ j, ∑ l, 6*M*(G i j*G j l+G i l*G l j+G i j*G i l) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hp i j l))
      _ = 6*M*(∑ j, ∑ l, G i j*G j l+∑ j, ∑ l, G i l*G l j+∑ j, ∑ l, G i j*G i l) := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      _ ≤ 6*M*((edgeBound A M*root η)^2+(edgeBound A M*root η)^2+
          (edgeBound A M*root η)^2) := by
        gcongr
        · exact chain i
      _ = 18*M*edgeBound A M^2*(root η*root η) := by ring
      _ ≤ 18*M*edgeBound A M^2*(root η*1) := by
        gcongr
        exact root_le_one hη1
      _ = _ := by ring
  calc
    _ ≤ ∑ i, w i*(18*M*edgeBound A M^2*root η) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i) (h.weight i)
    _ ≤ V*(18*M*edgeBound A M^2*root η) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right h.volume (by positivity)
    _ = _ := by unfold triangleBound; ring

end Ordered.Profile.Built.Rows
end
