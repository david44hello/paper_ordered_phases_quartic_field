-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRowsClose

/-! Sums over the dyadic heat slices for the row lemma. A two-sided geometric weight around the scale of the distance bounds every sum, and a power of the resolvent is a sum of slices with the matching power of the radius. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Rows
open Scale ScaleEvolution

/-- The fourth root. -/
def root (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)
lemma root_pos {x : ℝ} (hx : 0 < x) : 0 < root x := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
lemma root_mono {x y : ℝ} (h : x ≤ y) : root x ≤ root y := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
lemma root_le_one {x : ℝ} (h : x ≤ 1) : root x ≤ 1 :=
  Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr h)
lemma root_four {x : ℝ} (hx : 0 ≤ x) : root x ^ 4 = x := by
  rw [root,show Real.sqrt (Real.sqrt x)^4 = (Real.sqrt (Real.sqrt x)^2)^2 by ring,
    Real.sq_sqrt (Real.sqrt_nonneg x),Real.sq_sqrt hx]
lemma root_unique {x : ℝ} (hx : 0 ≤ x) : root (x^4) = x := by
  rw [root,show x^4 = (x^2)^2 by ring,Real.sqrt_sq (sq_nonneg x),Real.sqrt_sq hx]
lemma le_root {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : x ≤ root x := by
  conv_lhs => rw [← root_four hx]
  exact pow_le_of_le_one (Real.sqrt_nonneg _) (root_le_one h) (by norm_num)

/-- The ratio of the fourth roots of two successive radii. -/
def step : ℝ := root (1/2)
lemma step_pos : 0 < step := root_pos (by norm_num)
lemma step_four : step^4 = 1/2 := root_four (by norm_num)
lemma step_le : step ≤ 6/7 := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) ?_
  rw [step_four]
  norm_num

lemma step_pow (n : ℕ) : step ^ n = root (Scale.radius n) := by
  rw [Scale.radius,← step_four,← pow_mul,mul_comm 4 n,pow_mul,root_unique (pow_pos step_pos n).le]

/-- Two-sided geometric weight around the scale k. -/
def decay (k n : ℕ) : ℝ := step ^ ((n-k)+(k-n))
lemma decay_pos (k n : ℕ) : 0 < decay k n := pow_pos step_pos _
lemma decay_le (k n : ℕ) : decay k n ≤ 1 :=
  pow_le_one₀ step_pos.le (step_le.trans (by norm_num))

lemma decay_before (k : ℕ) : ∀ N ≤ k, ∑ n ∈ Finset.range N, decay k n ≤ 6 * step ^ (k-N) := by
  intro N
  induction N with
  | zero => intro _; simpa using (pow_pos step_pos k).le
  | succ N ih =>
    intro hN
    have hi := ih (by omega)
    have he : k-N = (k-(N+1))+1 := by omega
    have hd : decay k N = step ^ (k-N) := by
      rw [decay,show N-k = 0 by omega,zero_add]
    rw [Finset.sum_range_succ,hd]
    rw [he,pow_succ] at hi ⊢
    have hp := pow_pos step_pos (k-(N+1))
    nlinarith [step_le]

lemma decay_after (k m : ℕ) :
    ∑ n ∈ Finset.range (k+m), decay k n ≤ 13 - 7 * step ^ m := by
  induction m with
  | zero =>
    have hi := decay_before k k le_rfl
    rw [Nat.sub_self,pow_zero] at hi
    simpa using hi.trans (by norm_num : (6:ℝ)*1 ≤ 13-7*1)
  | succ m ih =>
    have hd : decay k (k+m) = step ^ m := by
      rw [decay,show k+m-k = m by omega,show k-(k+m) = 0 by omega,add_zero]
    rw [← add_assoc,Finset.sum_range_succ,hd,pow_succ]
    have hp := pow_pos step_pos m
    nlinarith [step_le]

lemma decay_sum (k N : ℕ) : ∑ n ∈ Finset.range N, decay k n ≤ 13 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.le_add_left N k))
    fun n _ _ => (decay_pos k n).le).trans ((decay_after k N).trans ?_)
  have hp := pow_pos step_pos N
  linarith

/-- The scale of a distance. Every radius is on one of the two sides. -/
lemma exists_scale {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) : ∃ k : ℕ, ∀ n,
    root (Scale.radius n) ≤ root η * decay k n ∨
      root η ≤ 2 * root (Scale.radius n) * decay k n := by
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near_of_lt_one h0 h1 (by norm_num : (0:ℝ)<1/2) (by norm_num)
  refine ⟨m+1,fun n => ?_⟩
  rcases le_or_gt (m+1) n with hn | hn
  · left
    have he : n = (m+1)+(n-(m+1)) := by omega
    rw [decay,show m+1-n = 0 by omega,add_zero,← step_pow]
    conv_lhs => rw [he,pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (pow_pos step_pos _).le
    rw [step_pow]
    exact root_mono hm.le
  · right
    have he : m = n+(m-n) := by omega
    rw [decay,show n-(m+1) = 0 by omega,zero_add,← step_pow]
    have hs : root η ≤ step ^ m := by
      rw [step_pow]
      exact root_mono hm'
    refine hs.trans ?_
    rw [show m+1-n = (m-n)+1 by omega]
    conv_lhs => rw [he,pow_add]
    have h2 : 1 ≤ 2*step := by
      have hh := pow_le_of_le_one step_pos.le (step_le.trans (by norm_num)) (by norm_num : 4 ≠ 0)
      rw [step_four] at hh
      linarith
    have hp := mul_pos (pow_pos step_pos n) (pow_pos step_pos (m-n))
    rw [pow_succ]
    nlinarith

/-- A function of the resolvent is bounded slice by slice. -/
lemma prefix_function {f : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d) (hf : ∀ n, 0 ≤ f n)
    (hb : ∀ n, f n ≤ d / Scale.radius n) (F D : ℝ → ℝ) (h0 : F 0 = 0)
    (hF : ∀ a b u, 0 ≤ a → a ≤ b → b ≤ u → F b - F a ≤ D u * (b-a)) (N : ℕ) :
    F (prefixSum f N) ≤ ∑ n ∈ Finset.range N, D (2*d/Scale.radius n) * f n := by
  induction N with
  | zero => simp [prefixSum,h0]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have ht : prefixSum f (N+1) ≤ 2*d/Scale.radius N := by
      rw [prefix_succ]
      exact (add_le_add (prefix_bound hd hb N) (hb N)).trans_eq (by ring)
    have he : prefixSum f N ≤ prefixSum f (N+1) := by
      rw [prefix_succ]
      exact le_add_of_nonneg_right (hf N)
    have hi := hF _ _ _ (prefix_nonneg hf N) he ht
    rw [show prefixSum f (N+1) - prefixSum f N = f N by rw [prefix_succ]; ring] at hi
    linarith

lemma half_increment (a b u : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbu : b ≤ u) :
    b^2*Real.sqrt b - a^2*Real.sqrt a ≤ 5*(u*Real.sqrt u)*(b-a) := by
  have hb := ha.trans hab
  have hs := Real.sqrt_nonneg a
  have hst := Real.sqrt_le_sqrt hab
  have htu := Real.sqrt_le_sqrt hbu
  have ht := Real.sqrt_nonneg b
  have h5 := pow_increment hs hst le_rfl 5
  have ea := Real.sq_sqrt ha
  have eb := Real.sq_sqrt hb
  have eu := Real.sq_sqrt (hb.trans hbu)
  set x := Real.sqrt a
  set y := Real.sqrt b
  set z := Real.sqrt u
  rw [← ea,← eb,← eu]
  norm_num at h5
  have h3 : y^3 ≤ z^3 := pow_le_pow_left₀ ht htu 3
  calc
    _ = y^5-x^5 := by ring
    _ ≤ 5*y^4*(y-x) := by linarith
    _ ≤ 5*y^3*((y-x)*(y+x)) := by
      have hp : 0 ≤ y^3*((y-x)*x) := mul_nonneg (pow_nonneg ht 3)
        (mul_nonneg (sub_nonneg.mpr hst) hs)
      linarith [show 5*y^3*((y-x)*(y+x)) = 5*y^4*(y-x) + 5*(y^3*((y-x)*x)) by ring]
    _ ≤ 5*z^3*((y-x)*(y+x)) := mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (sub_nonneg.mpr hst) (add_nonneg ht hs))
    _ = _ := by ring

/-- Exchange a finite sum and the slices, with the geometric weight. -/
lemma sum_limit {J : Type*} [Fintype J] {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) {f : ℕ → J → ℝ}
    {C : J → ℝ} (hs : ∀ j, HasSum (fun n => f n j) (C j)) {F : ℝ → ℝ} (hF : Continuous F)
    (D : ℕ → ℝ) (h : ∀ j N, F (prefixSum (fun n => f n j) N) ≤ ∑ n ∈ Finset.range N, D n * f n j)
    {B : ℝ} (hB : 0 ≤ B) (k : ℕ) (hb : ∀ n, D n * ∑ j, v j * f n j ≤ B * decay k n) :
    ∑ j, v j * F (C j) ≤ 13*B := by
  have hl : Tendsto (fun N => ∑ j, v j * F (prefixSum (fun n => f n j) N)) atTop
      (𝓝 (∑ j, v j * F (C j))) :=
    tendsto_finsetSum _ fun j _ => ((hF.tendsto _).comp (hs j).tendsto_sum_nat).const_mul _
  refine le_of_tendsto' hl fun N => ?_
  calc
    _ ≤ ∑ j, v j * ∑ n ∈ Finset.range N, D n * f n j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j N) (hv j)
    _ = ∑ n ∈ Finset.range N, D n * ∑ j, v j * f n j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ n ∈ Finset.range N, B * decay k n := Finset.sum_le_sum fun n _ => hb n
    _ ≤ B*13 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (decay_sum k N) hB
    _ = _ := mul_comm _ _

end Ordered.Profile.Built.Rows
end
