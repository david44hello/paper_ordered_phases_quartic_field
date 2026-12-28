-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRowsFourth

/-! Uniform integrability. Powers of the resolvent which are not bounded in L¹ alone become uniformly integrable with a factor of small energy. No distance enters. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.SrEnergy
open Rows Scale ScaleEvolution Thermal

lemma geometric (N M : ℕ) : ∑ n ∈ Finset.range M, (if n < N then 0 else step^n) ≤
    7*step^N - 7*step^(max N M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases h : M < N
    · rw [ite_eq_left h,add_zero]
      rw [max_eq_left (Nat.succ_le_of_lt h)]
      rwa [max_eq_left h.le] at ih
    · push Not at h
      rw [ite_eq_right (not_lt.mpr h),max_eq_right (h.trans (Nat.le_succ M)),pow_succ]
      rw [max_eq_right h] at ih
      have hp := pow_pos step_pos M
      nlinarith [step_le]

/-- The slices below N are bounded, the slices above N have a geometric sum. -/
lemma tail_limit {J : Type*} [Fintype J] {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) {f : ℕ → J → ℝ}
    {C : J → ℝ} (hs : ∀ j, HasSum (fun n => f n j) (C j)) {F : ℝ → ℝ} (hF : Continuous F)
    {D U : ℕ → ℝ} (hD : ∀ n, 0 ≤ D n) (hU : ∀ n, 0 ≤ U n) (hf : ∀ n j, f n j ≤ U n)
    (h : ∀ j N, F (prefixSum (fun n => f n j) N) ≤ ∑ n ∈ Finset.range N, D n * f n j)
    {E : ℝ} (hE : 0 ≤ E) (hb : ∀ n, D n * ∑ j, v j * f n j ≤ E * step^n) (N : ℕ) :
    ∑ j, v j * F (C j) ≤ (∑ n ∈ Finset.range N, D n * U n) * ∑ j, v j + 7*E*step^N := by
  have hS : 0 ≤ ∑ j, v j := Finset.sum_nonneg fun j _ => hv j
  have hl : Tendsto (fun N => ∑ j, v j * F (prefixSum (fun n => f n j) N)) atTop
      (𝓝 (∑ j, v j * F (C j))) :=
    tendsto_finsetSum _ fun j _ => ((hF.tendsto _).comp (hs j).tendsto_sum_nat).const_mul _
  refine le_of_tendsto' hl fun M => ?_
  let a := fun n => D n * U n * ∑ j, v j
  have ha (n) : 0 ≤ a n := mul_nonneg (mul_nonneg (hD n) (hU n)) hS
  calc
    _ ≤ ∑ j, v j * ∑ n ∈ Finset.range M, D n * f n j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j M) (hv j)
    _ = ∑ n ∈ Finset.range M, D n * ∑ j, v j * f n j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ n ∈ Finset.range M, ((if n < N then a n else 0) + E*(if n < N then 0 else step^n)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases hn : n < N
      · rw [ite_eq_left hn,ite_eq_left hn,mul_zero,add_zero]
        change _ ≤ D n * U n * ∑ j, v j
        rw [mul_assoc,Finset.mul_sum (f := v)]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (hD n)
        rw [mul_comm (U n)]
        exact mul_le_mul_of_nonneg_left (hf n j) (hv j)
      · rw [ite_eq_right hn,ite_eq_right hn,zero_add]
        exact hb n
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      refine add_le_add ?_ ?_
      · rw [← Finset.sum_filter,Finset.sum_mul]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_range.mpr
          (Finset.mem_filter.mp hn).2) fun n _ _ => ha n
      · have hg := (geometric N M).trans (sub_le_self _ (mul_nonneg (by norm_num)
          (pow_pos step_pos _).le))
        calc
          _ ≤ E*(7*step^N) := mul_le_mul_of_nonneg_left hg hE
          _ = _ := by ring

variable {I : Type} [Fintype I] {w : I → ℝ} {L : I → I → ℝ} {T : ℝ → I → I → ℝ} {A V : ℝ}

lemma radius_step (n : ℕ) : Real.sqrt (Scale.radius n) ≤ step^n := by
  rw [step_pow,root]
  refine Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le ?_)
  have h0 := (Scale.radius_pos n).le
  have h1 := Scale.radius_le_one n
  nlinarith

def cubeHead (A : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, 3*(2*(8*A)/Scale.radius n)^2 * (8*A/Scale.radius n)
def cubeTail (A V E : ℝ) : ℝ := 3*(16*A)^2*((4*V+E)/2)

lemma cubeHead_nonneg (hA : 0 ≤ A) (N : ℕ) : 0 ≤ cubeHead A N :=
  Finset.sum_nonneg fun n _ => by have := Scale.radius_pos n; positivity

/-- The cube of the resolvent with a factor g of energy r³ on the slice of radius r. -/
theorem cube_uniform (h : MarkovHeatSemigroup w L T A) (hV : ∑ i, w i ≤ V) {g β : I → I → ℝ}
    {G E : ℝ} (hE : 0 ≤ E) (hg : ∀ i j, 0 ≤ g i j) (hG : ∀ i j, g i j ≤ G)
    (h0 : ∀ i j, 0 ≤ β i j) (h1 : ∀ i j, β i j ≤ 1)
    (he : ∀ n, ∑ i, ∑ j, w i * w j * (Windows.slice T n i j * g i j^2) ≤ E*Scale.radius n^3) (N : ℕ) :
    ∑ i, ∑ j, w i * w j * β i j * (freeResolvent T 1 i j^3 * g i j) ≤
      cubeHead A N * G * (∑ i, ∑ j, w i * w j * β i j) + 7*cubeTail A V E*step^N := by
  have hA := h.hA₀
  have hw (i) : 0 ≤ w i := (h.hω i).le
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun i _ => hw i).trans hV
  have hww (i j) : 0 ≤ w i * w j * β i j := mul_nonneg (mul_nonneg (hw i) (hw j)) (h0 i j)
  have ht := tail_limit (J := I × I) (v := fun p => w p.1 * w p.2 * β p.1 p.2 * g p.1 p.2)
    (fun p => mul_nonneg (hww _ _) (hg _ _)) (f := fun n p => Windows.slice T n p.1 p.2)
    (fun p => Windows.series h p.1 p.2) (F := fun x => x^3) (by fun_prop)
    (D := fun n => 3*(2*(8*A)/Scale.radius n)^2) (U := fun n => 8*A/Scale.radius n)
    (fun n => by positivity) (fun n => by have := Scale.radius_pos n; positivity)
    (fun n p => Windows.sup h n p.1 p.2)
    (fun p N => prefix_function (by positivity) (fun n => Windows.nonneg h n p.1 p.2)
      (fun n => Windows.sup h n p.1 p.2) (fun x => x^3) (fun u => 3*u^2) (by norm_num)
      (fun a b u ha hab hbu => by simpa using pow_increment ha hab hbu 3) N)
    (E := cubeTail A V E) (by unfold cubeTail; positivity) (fun n => ?_) N
  · rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at ht
    have e₁ : ∑ i, ∑ j, w i * w j * β i j * (freeResolvent T 1 i j^3 * g i j) =
        ∑ i, ∑ j, w i * w j * β i j * g i j * freeResolvent T 1 i j^3 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e₁]
    refine ht.trans (add_le_add_left ?_ _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (cubeHead_nonneg hA.le N)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm G]
    exact mul_le_mul_of_nonneg_left (hG i j) (hww i j)
  · have hr := Scale.radius_pos n
    have hs := Real.sqrt_pos.mpr hr
    have hq := Real.sq_sqrt hr.le
    set q := Real.sqrt (Scale.radius n)
    have hrow : ∑ i, ∑ j, w i * w j * Windows.slice T n i j ≤ V*(4*Scale.radius n^2) := by
      calc
        _ = ∑ i, w i * Scale.single w (Windows.slice T n i) := by
          simp only [Scale.single,Finset.mul_sum,mul_assoc]
        _ ≤ ∑ i, w i * (4*Scale.radius n^2) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Windows.row h n i) (hw i)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hV (by positivity)
    have hsum : ∑ p : I × I, w p.1 * w p.2 * β p.1 p.2 * g p.1 p.2 * Windows.slice T n p.1 p.2 ≤
        (q*(V*(4*Scale.radius n^2)) + E*Scale.radius n^3/q)/2 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left hrow hs.le) (div_le_div_of_nonneg_right (he n) hs.le)) zero_le_two)
      rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hc := Windows.nonneg h n i j
      have hw1 := mul_nonneg (hw i) (hw j)
      have hy : g i j ≤ (q+g i j^2/q)/2 := by
        rw [le_div_iff₀ zero_lt_two,← sub_nonneg]
        have hh : q+g i j^2/q-g i j*2 = (q-g i j)^2/q := by
          field_simp
          ring
        rw [hh]
        positivity
      calc
        _ = w i*w j*Windows.slice T n i j*(β i j*g i j) := by ring
        _ ≤ w i*w j*Windows.slice T n i j*((q+g i j^2/q)/2) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hw1 hc)
          exact (mul_le_of_le_one_left (hg i j) (h1 i j)).trans hy
        _ = _ := by ring
    calc
      _ ≤ 3*(2*(8*A)/Scale.radius n)^2 * ((q*(V*(4*Scale.radius n^2)) + E*Scale.radius n^3/q)/2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = cubeTail A V E * q := by
        unfold cubeTail
        rw [← hq]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (radius_step n) (by unfold cubeTail; positivity)

/-- The energy of the increment of the resolvent. -/
theorem increment_uniform (h : MarkovHeatSemigroup w L T A) (hV : ∑ i, w i ≤ V) (n : ℕ) :
    ∑ i, ∑ j, w i * w j * (Windows.slice T n i j * increment w T i j^2) ≤
      100*A*V*Scale.radius n^3 := by
  have ha := h.hA₀
  have hr := Scale.radius_pos n
  have hw (i) : 0 ≤ w i := (h.hω i).le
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
    rw [increment,Real.sq_sqrt (Finset.sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _)),
      Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [freeResolvent_symm h 1 l i,freeResolvent_symm h 1 l j]
    ring
  rw [he]
  calc
    _ ≤ ∑ l, w l * (100*A*Scale.radius n^3) := Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (Windows.jump h n l) (hw l)
    _ ≤ V*(100*A*Scale.radius n^3) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hV (by positivity)
    _ = _ := by ring

def halfHead (A : ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.range N,
  5*(2*(8*A)/Scale.radius n*Real.sqrt (2*(8*A)/Scale.radius n)) * (8*A/Scale.radius n)
def halfTail (A : ℝ) : ℝ := 5*(16*A*Real.sqrt (16*A))*4

/-- One row of the power 5/2 of the resolvent. -/
theorem half_uniform (h : MarkovHeatSemigroup w L T A) {β : I → ℝ}
    (h0 : ∀ j, 0 ≤ β j) (h1 : ∀ j, β j ≤ 1) (i : I) (N : ℕ) :
    ∑ j, w j * β j * (freeResolvent T 1 i j^2 * Real.sqrt (freeResolvent T 1 i j)) ≤
      halfHead A N * (∑ j, w j * β j) + 7*halfTail A*step^N := by
  have hA := h.hA₀
  have hw (i) : 0 ≤ w i := (h.hω i).le
  refine tail_limit (J := I) (v := fun j => w j * β j)
    (fun j => mul_nonneg (hw j) (h0 j)) (f := fun n j => Windows.slice T n i j)
    (fun j => Windows.series h i j) (F := fun x => x^2*Real.sqrt x) (by fun_prop)
    (D := fun n => 5*(2*(8*A)/Scale.radius n*Real.sqrt (2*(8*A)/Scale.radius n)))
    (U := fun n => 8*A/Scale.radius n)
    (fun n => by have := Scale.radius_pos n; positivity)
    (fun n => by have := Scale.radius_pos n; positivity)
    (fun n j => Windows.sup h n i j)
    (fun j N => prefix_function (by positivity) (fun n => Windows.nonneg h n i j)
      (fun n => Windows.sup h n i j) (fun x => x^2*Real.sqrt x) (fun u => 5*(u*Real.sqrt u)) (by norm_num)
      half_increment N)
    (E := halfTail A) (by unfold halfTail; positivity) (fun n => ?_) N
  have hr := Scale.radius_pos n
  have hs := Real.sqrt_pos.mpr hr
  have hq := Real.sq_sqrt hr.le
  have hrow : ∑ j, w j * β j * Windows.slice T n i j ≤ 4*Scale.radius n^2 := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans (Windows.row h n i)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Windows.nonneg h n i j) (h1 j)) (hw j)
  have hroot : Real.sqrt (2*(8*A)/Scale.radius n) = Real.sqrt (16*A)/Real.sqrt (Scale.radius n) := by
    rw [show 2*(8*A) = 16*A by ring,Real.sqrt_div (by positivity)]
  calc
    _ ≤ 5*(2*(8*A)/Scale.radius n*Real.sqrt (2*(8*A)/Scale.radius n)) * (4*Scale.radius n^2) :=
      mul_le_mul_of_nonneg_left hrow (by positivity)
    _ = halfTail A * Real.sqrt (Scale.radius n) := by
      rw [hroot]
      unfold halfTail
      set q := Real.sqrt (Scale.radius n)
      rw [← hq]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (radius_step n) (by unfold halfTail; positivity)

end Ordered.Profile.Built.SrEnergy
end
