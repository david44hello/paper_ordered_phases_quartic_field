-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRowsNear

/-! First part of the row lemma. The cubic term with the increment of the bounded kernel is estimated by the energy of the resolvent on each heat slice, all other terms by the square row. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Rows
open Scale ScaleEvolution Thermal

variable {I : Type} [Fintype I] {w : I → ℝ} {L : I → I → ℝ} {T : ℝ → I → I → ℝ}
  {A V M r₁ η₀ η : ℝ} {K ρ : I → I → ℝ}

/-- Distance of two rows of the resolvent. -/
def increment (w : I → ℝ) (T : ℝ → I → I → ℝ) (i j : I) : ℝ :=
  Real.sqrt (∑ l, w l * (freeResolvent T 1 i l - freeResolvent T 1 j l)^2)

def incrementBound (A M : ℝ) := 13*(3*(16*A)^2*(4+4*M+2*(100*A)))
def fourthBound (A M : ℝ) := 16*M*incrementBound A M + 16*M^2*squareBound A M + 60*M^2*(9*M^2)

/-- The pointwise expansion in D = K - C. -/
lemma fourth_expand {k c D d g : ℝ} (hD : k-c = D) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (h1 : |D| ≤ M) (h2 : |d| ≤ M) (h3 : |D-d| ≤ M*g) :
    |k^4-c^4-4*d*k^3| ≤ 16*M*(c^3*g) + 16*M^2*c^2 + 60*M^2*D^2 := by
  have hk : |k| ≤ c+|D| := by
    rw [show k = c+D by linarith]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hc])
  have hd : |D-d| ≤ 2*M := (abs_sub _ _).trans (by linarith)
  have hk0 := abs_nonneg k
  have hd0 := abs_nonneg (D-d)
  have hD0 := abs_nonneg D
  have hs := sq_abs D
  set b := |D|
  have hb2 : b^2 ≤ M^2 := pow_le_pow_left₀ hD0 h1 2
  have hk3 : |k|^3 ≤ 4*(c^3+b^3) := by
    refine (pow_le_pow_left₀ hk0 hk 3).trans ?_
    nlinarith [mul_nonneg (add_nonneg hc hD0) (sq_nonneg (c-b))]
  have hk2 : |k|^2 ≤ 2*(c^2+b^2) := by
    refine (pow_le_pow_left₀ hk0 hk 2).trans ?_
    nlinarith [sq_nonneg (c-b)]
  have e1 : |4*k^3*(D-d)| ≤ 16*M*(c^3*g)+32*M^2*b^2 := by
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ 4*(4*(c^3+b^3))*|D-d| := by gcongr
      _ = 16*(c^3*|D-d|)+16*(b*b^2*|D-d|) := by ring
      _ ≤ 16*(c^3*(M*g))+16*(M*b^2*(2*M)) := by gcongr
      _ = _ := by ring
  have e2 : |6*k^2*D^2| ≤ 12*M^2*c^2+12*M^2*b^2 := by
    rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
    calc
      _ ≤ 6*(2*(c^2+b^2))*b^2 := by gcongr
      _ = 12*(b^2*(c^2+b^2)) := by ring
      _ ≤ 12*(M^2*(c^2+b^2)) := by gcongr
      _ = _ := by ring
  have e3 : |4*k*D^3| ≤ 2*M^2*c^2+6*M^2*b^2 := by
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ 4*(c+b)*b^3 := by gcongr
      _ = b^2*(4*c*b+4*b^2) := by ring
      _ ≤ b^2*(2*c^2+6*b^2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c-b)]) (sq_nonneg b)
      _ ≤ M^2*(2*c^2+6*b^2) := by gcongr
      _ = _ := by ring
  have e4 : |D^4| ≤ M^2*b^2 := by
    rw [abs_pow]
    calc
      _ = b^2*b^2 := by ring
      _ ≤ _ := by gcongr
  have he : k^4-c^4-4*d*k^3 = 4*k^3*(D-d)-6*k^2*D^2+4*k*D^3-D^4 := by
    rw [← hD]
    ring
  rw [he]
  have h6 : M^2*D^2 = M^2*b^2 := by rw [hs]
  have t1 := abs_sub (4*k^3*(D-d)-6*k^2*D^2+4*k*D^3) (D^4)
  have t2 := abs_add_le (4*k^3*(D-d)-6*k^2*D^2) (4*k*D^3)
  have t3 := abs_sub (4*k^3*(D-d)) (6*k^2*D^2)
  have h4 : 0 ≤ M^2*b^2 := by positivity
  have h5 : 0 ≤ M^2*c^2 := by positivity
  linarith

variable (h : RowInput w L T A V M r₁ η₀ K ρ)
include h

/-- The energy estimate on one slice, summed over the free point. -/
lemma increment_energy (n : ℕ) :
    ∑ i, ∑ j, w i * w j * (Windows.slice T n i j * increment w T i j^2) ≤
      100*A*V*Scale.radius n^3 := by
  have ha := h.heat.hA₀
  have hr := Scale.radius_pos n
  have he : ∑ i, ∑ j, w i * w j * (Windows.slice T n i j * increment w T i j^2) =
      ∑ l, w l * Scale.pair w (fun i j => Windows.slice T n i j *
        (freeResolvent T 1 l i - freeResolvent T 1 l j)^2) := by
    simp only [Scale.pair,Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [increment,Real.sq_sqrt (Finset.sum_nonneg fun l _ => mul_nonneg (h.weight l) (sq_nonneg _)),
      Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [freeResolvent_symm h.heat 1 l i,freeResolvent_symm h.heat 1 l j]
    ring
  rw [he]
  calc
    _ ≤ ∑ l, w l * (100*A*Scale.radius n^3) := Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (Windows.jump h.heat n l) (h.weight l)
    _ ≤ V*(100*A*Scale.radius n^3) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right h.volume (by positivity)
    _ = _ := by ring

variable (hr : r₁ ≤ 1) (h0 : 0 < η) (hη : η₀ ≤ η) (h1 : η ≤ r₁) (hM : 0 ≤ M)
include hr h0 hη h1 hM

/-- Only this term of the fourth row is not square integrable. -/
theorem increment_row :
    ∑ i, w i * ∑ j, RowInput.close w ρ η i j * (freeResolvent T 1 i j^3*increment w T i j) ≤
      incrementBound A M*V*root η := by
  have ha := h.heat.hA₀
  have hV := h.volume_nonneg
  have hrt := root_pos h0
  have hg (i j : I) : 0 ≤ increment w T i j := Real.sqrt_nonneg _
  obtain ⟨k,hk⟩ := exists_scale h0 (h1.trans hr)
  have hs := sum_limit (J := I × I) (v := fun p => w p.1*RowInput.close w ρ η p.1 p.2*increment w T p.1 p.2)
    (fun p => mul_nonneg (mul_nonneg (h.weight _) (RowInput.close_nonneg h.heat ρ η _ _)) (hg _ _))
    (f := fun n p => Windows.slice T n p.1 p.2)
    (fun p => Windows.series h.heat p.1 p.2) (F := fun x => x^3) (by fun_prop)
    (fun n => 3*(2*(8*A)/Scale.radius n)^2)
    (fun p N => prefix_function (by positivity) (fun n => Windows.nonneg h.heat n p.1 p.2)
      (fun n => Windows.sup h.heat n p.1 p.2) (fun x => x^3) (fun u => 3*u^2) (by norm_num)
      (fun a b u ha hab hbu => by simpa using pow_increment ha hab hbu 3) N)
    (B := 3*(16*A)^2*(4*V+4*M*V+2*(100*A*V))*root η) (by positivity) k (fun n => ?_)
  · refine Eq.trans_le ?_ (hs.trans_eq (by unfold incrementBound; ring))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨q0,q1,q2⟩ := radius_root n
  have hx : ∀ {c : ℝ}, 0 ≤ c → (∀ i, ∑ j, RowInput.close w ρ η i j * Windows.slice T n i j ≤ c) →
      ∑ i, w i * ∑ j, RowInput.close w ρ η i j * Windows.slice T n i j ≤ V*c := by
    intro c hc hi
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (h.weight i)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h.volume hc
  have hh := scalar_increment q0 q1 hrt (decay_pos k n) (hk n)
    (a := 4*V) (b := 4*M*V) (j := 100*A*V)
    (x := ∑ i, w i * ∑ j, RowInput.close w ρ η i j * Windows.slice T n i j)
    (y := ∑ p : I × I, w p.1*RowInput.close w ρ η p.1 p.2*increment w T p.1 p.2 *
      Windows.slice T n p.1 p.2)
    (by positivity) (by positivity) (by positivity)
    ((hx (by positivity) fun i => (slice_bounds h hr h0 hη h1 n i).1).trans_eq (by ring))
    ((hx (by positivity) fun i => (slice_bounds h hr h0 hη h1 n i).2).trans_eq (by ring))
    (fun m hm => ?_)
  · have hq : 3*(2*(8*A)/Scale.radius n)^2 = 3*(16*A)^2/root (Scale.radius n)^8 := by
      rw [show root (Scale.radius n)^8 = (root (Scale.radius n)^4)^2 by ring,q2]
      ring
    rw [hq]
    calc
      _ = 3*(16*A)^2*((∑ p : I × I, w p.1*RowInput.close w ρ η p.1 p.2*increment w T p.1 p.2 *
        Windows.slice T n p.1 p.2)/root (Scale.radius n)^8) := by ring
      _ ≤ 3*(16*A)^2*((4*V+4*M*V+2*(100*A*V))*(root η*decay k n)) := by gcongr
      _ = _ := by ring
  have hE := increment_energy h n
  rw [show Scale.radius n^3 = root (Scale.radius n)^12 by
    rw [show root (Scale.radius n)^12 = (root (Scale.radius n)^4)^3 by ring,q2]] at hE
  have hE' := div_le_div_of_nonneg_right hE hm.le
  refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add_right hE' _) zero_le_two)
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have hn := RowInput.close_nonneg h.heat ρ η i j
  have hc := Windows.nonneg h.heat n i j
  have hw := h.weight i
  have hy : increment w T i j ≤ (m+increment w T i j^2/m)/2 := by
    rw [le_div_iff₀ zero_lt_two,← sub_nonneg]
    have he : m+increment w T i j^2/m-increment w T i j*2 = (m-increment w T i j)^2/m := by
      field_simp
      ring
    rw [he]
    positivity
  calc
    _ = w i*(RowInput.close w ρ η i j*Windows.slice T n i j)*increment w T i j := by ring
    _ ≤ w i*(RowInput.close w ρ η i j*Windows.slice T n i j)*((m+increment w T i j^2/m)/2) := by
      gcongr
    _ = (m*(w i*(RowInput.close w ρ η i j*Windows.slice T n i j)) +
        w i*RowInput.close w ρ η i j*(Windows.slice T n i j*increment w T i j^2)/m)/2 := by ring
    _ ≤ _ := by
      gcongr
      exact RowInput.close_le h.heat ρ η i j

theorem fourth_row :
    ∑ i, w i * |∑ j, if ρ i j ≤ η then w j * (K i j^4 - freeResolvent T 1 i j^4 -
      4*(K i i - freeResolvent T 1 i i)*K i j^3) else 0| ≤ fourthBound A M*V*root η := by
  have hp (i : I) : |∑ j, if ρ i j ≤ η then w j * (K i j^4 - freeResolvent T 1 i j^4 -
      4*(K i i - freeResolvent T 1 i i)*K i j^3) else 0| ≤
      16*M*(∑ j, RowInput.close w ρ η i j * (freeResolvent T 1 i j^3*increment w T i j)) +
        (16*M^2*(squareBound A M*root η)+60*M^2*(9*M^2*root η)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, RowInput.close w ρ η i j * (16*M*(freeResolvent T 1 i j^3*increment w T i j) +
          16*M^2*freeResolvent T 1 i j^2+60*M^2*(K i j-freeResolvent T 1 i j)^2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [RowInput.close_mul]
        split
        · rename_i hj
          rw [abs_mul,abs_of_nonneg (h.weight j)]
          refine mul_le_mul_of_nonneg_left ?_ (h.weight j)
          exact fourth_expand rfl (freeResolvent_nonneg h.heat i j) hM
            (h.bounded i j (hj.trans h1)) (h.bounded i i ((h.dist_self i).trans_le (h0.le.trans h1)))
            (h.regular i j (hj.trans h1))
        · simp
      _ = 16*M*(∑ j, RowInput.close w ρ η i j * (freeResolvent T 1 i j^3*increment w T i j)) +
          (16*M^2*(∑ j, RowInput.close w ρ η i j*freeResolvent T 1 i j^2)+
            60*M^2*∑ j, RowInput.close w ρ η i j*(K i j-freeResolvent T 1 i j)^2) := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
        gcongr
        · exact square_row h hr h0 hη h1 i
        · exact change_row h hr h0 hη h1 i
  have ha := h.heat.hA₀
  have hrt := root_pos h0
  have hB : 0 ≤ 16*M^2*(squareBound A M*root η)+60*M^2*(9*M^2*root η) := by
    unfold squareBound
    positivity
  calc
    _ ≤ ∑ i, w i*(16*M*(∑ j, RowInput.close w ρ η i j * (freeResolvent T 1 i j^3*increment w T i j)) +
        (16*M^2*(squareBound A M*root η)+60*M^2*(9*M^2*root η))) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (h.weight i)
    _ = 16*M*(∑ i, w i*∑ j, RowInput.close w ρ η i j * (freeResolvent T 1 i j^3*increment w T i j)) +
        (∑ i, w i)*(16*M^2*(squareBound A M*root η)+60*M^2*(9*M^2*root η)) := by
      rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 16*M*(incrementBound A M*V*root η) +
        V*(16*M^2*(squareBound A M*root η)+60*M^2*(9*M^2*root η)) := by
      gcongr
      · exact increment_row h hr h0 hη h1 hM
      · exact h.volume
    _ = _ := by unfold fourthBound; ring

end Ordered.Profile.Built.Rows
end
