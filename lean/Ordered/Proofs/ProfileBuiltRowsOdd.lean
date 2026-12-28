-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRowsNear

/-! Third part of the row lemma. The odd multiplier is symmetrized and becomes quadratic in the distance. The walk displacement on each heat slice then bounds the fourth power of the resolvent. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Rows
open Scale ScaleEvolution Thermal

variable {I : Type} [Fintype I] {w : I → ℝ} {L : I → I → ℝ} {T : ℝ → I → I → ℝ}
  {A V M r₁ η₀ η : ℝ} {K ρ : I → I → ℝ}

def momentBound (A M : ℝ) := 13*(4*(16*A)^3*(16*M+256*(4*M)))
def oddBound (A M : ℝ) := M^3*momentBound A M

/-- Symmetrization of the multiplier. -/
lemma odd_pair {u v f g r : ℝ} (hf : f ∈ Icc 1 M) (hg : g ∈ Icc 1 M) (hu : |u| ≤ M)
    (h1 : |u-v| ≤ M*r) (h2 : |f-g| ≤ M*r) :
    |u*(f/g-1)+v*(g/f-1)| ≤ 2*M^3*r^2 := by
  have hf0 := zero_lt_one.trans_le hf.1
  have hg0 := zero_lt_one.trans_le hg.1
  have hM : 0 ≤ M := (abs_nonneg _).trans hu
  have hr := (abs_nonneg _).trans h2
  have he : u*(f/g-1)+v*(g/f-1) = (f-g)*(u*(f-g)+(u-v)*g)/(f*g) := by
    field_simp
    ring
  have hfg : 1 ≤ f*g := one_le_mul_of_one_le_of_one_le hf.1 hg.1
  rw [he,abs_div,abs_of_pos (zero_lt_one.trans_le hfg)]
  refine (div_le_self (abs_nonneg _) hfg).trans ?_
  rw [abs_mul]
  have hs : |u*(f-g)+(u-v)*g| ≤ M*(M*r)+M*r*M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hg0]
    have := hg.2
    gcongr
  calc
    _ ≤ M*r*(M*(M*r)+M*r*M) := by gcongr
    _ = _ := by ring

variable (h : RowInput w L T A V M r₁ η₀ K ρ)
include h

/-- The walk displacement on one slice with times below one. -/
lemma slice_walk {n : ℕ} (hn : n ≠ 0) (hM : 0 ≤ M) (i : I) :
    ∑ j, w j*(Windows.slice T n i j*ρ i j^2) ≤ 16*M*Scale.radius n^4 := by
  have hi (j : I) : IntegrableOn (fun t => w j*ρ i j^2*(Real.exp (-t)*T t i j)) (Windows.window n) :=
    (Windows.integrable h.heat n i j).const_mul _
  have hr0 := Scale.radius_pos n
  have hr1 : 4*Scale.radius n^2 ≤ 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hm : Scale.radius (m+1) ≤ 1/2 := by
      unfold Scale.radius
      rw [pow_succ]
      have := Scale.radius_le_one m
      unfold Scale.radius at this
      linarith
    have := Scale.radius_pos (m+1)
    rw [Nat.succ_eq_add_one] at *
    nlinarith
  have hw {t : ℝ} (ht : t ∈ Windows.window n) : 0 < t ∧ t ≤ 4*Scale.radius n^2 := by
    refine ⟨mem_Ioi.mp (Windows.subset n ht),?_⟩
    rw [Windows.window,ite_eq_right hn] at ht
    exact ht.2
  calc
    _ = ∫ t in Windows.window n, ∑ j, w j*ρ i j^2*(Real.exp (-t)*T t i j) := by
      rw [Thermal.setIntegral_finset_sum_fn _ fun j _ => hi j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul,Windows.slice]
      ring
    _ ≤ ∫ t in Windows.window n, Real.exp (-t)*(M*(4*Scale.radius n^2)) := by
      refine setIntegral_mono_on (Thermal.integrableOn_finset_sum_fn _ fun j _ => hi j)
        ((Windows.Size.exp_integrable n).mul_const _) (Windows.measurable n) fun t ht => ?_
      obtain ⟨ht0,ht1⟩ := hw ht
      calc
        _ = Real.exp (-t)*∑ j, w j*T t i j*ρ i j^2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ Real.exp (-t)*(M*t) := by
          gcongr
          exact h.walk t ⟨ht0,ht1.trans hr1⟩ i
        _ ≤ _ := by gcongr
    _ ≤ 4*Scale.radius n^2*(M*(4*Scale.radius n^2)) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (Windows.Size.mass n) (by positivity)
    _ = _ := by ring

variable (hr : r₁ ≤ 1) (h0 : 0 < η) (hη : η₀ ≤ η) (h1 : η ≤ r₁)
include hr h0 hη h1

theorem moment_row (i : I) : ∑ j, RowInput.close w ρ η i j*ρ i j^2*freeResolvent T 1 i j^4 ≤
    momentBound A M*root η := by
  have ha := h.heat.hA₀
  have hM := h.nonneg (h0.le.trans h1) i
  have hrt := root_pos h0
  have hn (j : I) : 0 ≤ RowInput.close w ρ η i j*ρ i j^2 :=
    mul_nonneg (RowInput.close_nonneg h.heat ρ η i j) (sq_nonneg _)
  obtain ⟨k,hk⟩ := exists_scale h0 (h1.trans hr)
  have hs := sum_limit hn (f := fun n j => Windows.slice T n i j)
    (fun j => Windows.series h.heat i j) (F := fun x => x^4) (by fun_prop)
    (fun n => 4*(2*(8*A)/Scale.radius n)^3)
    (fun j N => prefix_function (by positivity) (fun n => Windows.nonneg h.heat n i j)
      (fun n => Windows.sup h.heat n i j) (fun x => x^4) (fun u => 4*u^3) (by norm_num)
      (fun a b u ha hab hbu => by simpa using pow_increment ha hab hbu 4) N)
    (B := 4*(16*A)^3*(16*M+256*(4*M))*root η) (by positivity) k (fun n => ?_)
  · exact hs.trans_eq (by unfold momentBound; ring)
  obtain ⟨q0,q1,q2⟩ := radius_root n
  have he4 := root_four h0.le
  have hsmall : ∑ j, RowInput.close w ρ η i j*ρ i j^2*Windows.slice T n i j ≤
      16*M*root (Scale.radius n)^16 ∨ root (Scale.radius n) = 1 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · right
      simp [Scale.radius,root]
    · left
      rw [show root (Scale.radius n)^16 = (root (Scale.radius n)^4)^4 by ring,q2]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (slice_walk h hn0 hM i)
      have hc := Windows.nonneg h.heat n i j
      calc
        _ = RowInput.close w ρ η i j*(Windows.slice T n i j*ρ i j^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (RowInput.close_le h.heat ρ η i j) (by positivity)
  have hlarge : ∑ j, RowInput.close w ρ η i j*ρ i j^2*Windows.slice T n i j ≤
      4*M*root η^12*root (Scale.radius n)^4 := by
    rw [q2,show root η^12 = (root η^4)^3 by ring,he4]
    calc
      _ ≤ ∑ j, η^2*(RowInput.close w ρ η i j*Windows.slice T n i j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hc := Windows.nonneg h.heat n i j
        unfold RowInput.close
        split
        · rename_i hj
          have hp := pow_le_pow_left₀ (h.dist_nonneg i j) hj 2
          have hw := h.weight j
          calc
            _ = ρ i j^2*(w j*Windows.slice T n i j) := by ring
            _ ≤ _ := by gcongr
        · simp
      _ ≤ η^2*(4*M*η*Scale.radius n) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h.slice_large hM h0 hη (h1.trans hr) n i) (sq_nonneg _)
      _ = _ := by ring
  have hh := scalar_moment q0 q1 (root_pos h0) (root_le_one (h1.trans hr)) (decay_pos k n)
    (decay_le k n) (hk n) (by positivity : 0 ≤ 16*M) (by positivity : 0 ≤ 4*M) hsmall hlarge
  have hq : 4*(2*(8*A)/Scale.radius n)^3 = 4*(16*A)^3/root (Scale.radius n)^12 := by
    rw [show root (Scale.radius n)^12 = (root (Scale.radius n)^4)^3 by ring,q2]
    ring
  rw [hq]
  calc
    _ = 4*(16*A)^3*((∑ j, RowInput.close w ρ η i j*ρ i j^2*Windows.slice T n i j)/
        root (Scale.radius n)^12) := by ring
    _ ≤ 4*(16*A)^3*((16*M+256*(4*M))*(root η*decay k n)) := by gcongr
    _ = _ := by ring

theorem odd_row (hM : 0 ≤ M) {u f : I → ℝ} (hu : ∀ i, |u i| ≤ M) (hf : ∀ i, f i ∈ Icc 1 M)
    (hl : ∀ i j, ρ i j ≤ r₁ → |u i - u j| ≤ M*ρ i j ∧ |f i - f j| ≤ M*ρ i j) :
    |∑ i, ∑ j, if ρ i j ≤ η then w i*w j*(u i*(f i/f j-1))*freeResolvent T 1 i j^4 else 0| ≤
      oddBound A M*V*root η := by
  have ha := h.heat.hA₀
  have hrt := root_pos h0
  let F (i j : I) := if ρ i j ≤ η then w i*w j*(u i*(f i/f j-1))*freeResolvent T 1 i j^4 else 0
  have hF : ∑ i, ∑ j, F i j = (∑ i, ∑ j, (F i j+F j i))/2 := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => F j i)]
    ring
  have hp (i j : I) : |F i j+F j i| ≤
      2*M^3*(w i*(RowInput.close w ρ η i j*ρ i j^2*freeResolvent T 1 i j^4)) := by
    unfold F RowInput.close
    rw [h.dist_symm i j]
    split
    · rename_i hj
      obtain ⟨l1,l2⟩ := hl i j (hj.trans h1)
      have hw := mul_nonneg (h.weight i) (h.weight j)
      rw [freeResolvent_symm h.heat 1 j i,
        show w i*w j*(u i*(f i/f j-1))*freeResolvent T 1 i j^4+
          w j*w i*(u j*(f j/f i-1))*freeResolvent T 1 i j^4 =
          w i*w j*freeResolvent T 1 i j^4*(u i*(f i/f j-1)+u j*(f j/f i-1)) by ring,
        abs_mul,abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (odd_pair (hf i) (hf j) (hu i) l1 l2)
        (by positivity)).trans_eq ?_
      ring
    · simp
  change |∑ i, ∑ j, F i j| ≤ _
  rw [hF,abs_div,show |(2:ℝ)| = 2 from abs_of_pos zero_lt_two,div_le_iff₀ zero_lt_two]
  calc
    _ ≤ ∑ i, ∑ j, 2*M^3*(w i*(RowInput.close w ρ η i j*ρ i j^2*freeResolvent T 1 i j^4)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hp i j))
    _ = 2*M^3*∑ i, w i*∑ j, RowInput.close w ρ η i j*ρ i j^2*freeResolvent T 1 i j^4 := by
      simp only [Finset.mul_sum]
    _ ≤ 2*M^3*∑ i, w i*(momentBound A M*root η) := by
      gcongr with i
      · exact h.weight i
      · exact moment_row h hr h0 hη h1 i
    _ ≤ 2*M^3*(V*(momentBound A M*root η)) := by
      rw [← Finset.sum_mul]
      have hB : 0 ≤ momentBound A M := by unfold momentBound; positivity
      gcongr
      exact h.volume
    _ = _ := by unfold oddBound; ring

end Ordered.Profile.Built.Rows
end
