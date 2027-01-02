-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineWalkSummation
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section
noncomputable section

namespace Ordered.LineWalk

open Filter Topology Finset Real

/-! ## Exact periodization for arbitrary circumference -/

variable {N : ℕ} [NeZero N] {ε s : ℝ}

theorem residue_sum (N : ℕ) [NeZero N] (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    HasSum (residue N m (heat ε s)) (cyclic N ε s m) := by
  let a (i : ℕ) := N * (i+2)
  have hL (i : ℕ) : i+2 ≤ a i := Nat.le_mul_of_pos_left _ (NeZero.pos N)
  have ha : Tendsto a atTop atTop := tendsto_atTop_mono hL stages
  have h₂ (i) : 2 ≤ a i := (show 2 ≤ i+2 by omega).trans (hL i)
  have hn (i) : N ∣ a i := dvd_mul_right N (i+2)
  have : ∀ i, NeZero (a i) := fun i => ⟨by have := h₂ i; omega⟩
  let F (i : ℕ) := residue N m (lifted (a i) ε s)
  have ht (k : ℤ) : Tendsto (fun i => F i k) atTop (𝓝 (residue N m (heat ε s) k)) := by
    by_cases h : (k : ZMod N) = m
    · simpa [F,residue,h] using! lifted_limit ha he hs k
    · simp only [F,residue,h,↓reduceIte]
      exact tendsto_const_nhds
  have hb (i : ℕ) (k : ℤ) : ‖F i k‖ ≤ major ε s k := by
    have h₀ := lifted_nonneg (a i) he hs
    rw [Real.norm_of_nonneg (residue_nonneg h₀ N m k)]
    exact (residue_le h₀ N m k).trans (lifted_bound (h₂ i) he hs k)
  have hl := tendsto_tsum_of_dominated_convergence (major_summable ε s) ht
    (Eventually.of_forall hb)
  have hv : Tendsto (fun i => ∑' k, F i k) atTop (𝓝 (cyclic N ε s m)) :=
    tendsto_const_nhds.congr (fun i => (project (h₂ i) he (hn i) s m).tsum_eq.symm)
  have hi : Summable (residue N m (heat ε s)) :=
    .of_nonneg_of_le (residue_nonneg (nonneg he hs) N m)
      (residue_le (nonneg he hs) N m) (mass he hs).summable
  rw [← tendsto_nhds_unique hl hv]
  exact hi.hasSum

/-- The line walk projected modulo N, including the one-point quotient. -/
theorem periodization (N : ℕ) [NeZero N] (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    HasSum (fun j : ℤ => heat ε s (m + j*N)) (TimeWalk.heat ε s (0:ZMod N) (m:ZMod N)) := by
  let f (j : ℤ) := m + j*N
  have hn : (N:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne N)
  have hf : Function.Injective f := by
    intro i j h
    exact mul_right_cancel₀ hn (add_left_cancel h)
  have h₀ (k : ℤ) (hk : k ∉ Set.range f) : residue N m (heat ε s) k = 0 := by
    apply ite_eq_right
    intro heq
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub m k N).mp (Eq.symm heq)
    obtain ⟨j,hj⟩ := hd
    exact hk ⟨j,by unfold f; linarith⟩
  have hr := (hf.hasSum_iff h₀).mpr (residue_sum N he hs m)
  exact hr.congr_fun fun j => by simp [residue,f]

theorem sum_images_le (N : ℕ) [NeZero N] (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ)
    (F : Finset ℤ) :
    ∑ j ∈ F, heat ε s (m + j*N) ≤ cyclic N ε s m :=
  sum_le_hasSum F (fun _ _ => nonneg he hs _) (periodization N he hs m)

theorem cyclic_bound (he : 0 < ε) (hP : 1 ≤ (N:ℝ)*ε) (hs : 0 < s) (m : ℤ) :
    cyclic N ε s m ≤ 3 * (1 + (√s)⁻¹) := by
  by_cases hN : 2 ≤ N
  · exact TimeWalk.diagonal hN he hP hs 0 _
  have hn : N = 1 := by have := NeZero.pos N; omega
  have hh : ε⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa [hn] using hP)
  have h₁ := hasSum_le (residue_le (nonneg he hs.le) N m) (residue_sum N he hs.le m)
    (mass he hs.le)
  linarith [show 0 ≤ (√s)⁻¹ by positivity]

/-- Uniform finite image sums at the half time in the folding estimates. -/
theorem bound (he : 0 < ε) (hP : 1 ≤ (N:ℝ)*ε) (hs : 0 < s) (m : ℤ) (F : Finset ℤ) :
    ∑ j ∈ F, heat ε (s/2) (m + j*N) ≤ 6 * (1 + (√s)⁻¹) := by
  refine ((sum_images_le N he (half_pos hs).le m F).trans
    (cyclic_bound he hP (half_pos hs) m)).trans ?_
  rw [Real.sqrt_div hs.le, inv_div, div_eq_mul_inv]
  have h₂ : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
  linarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (√s)⁻¹)]

end Ordered.LineWalk
