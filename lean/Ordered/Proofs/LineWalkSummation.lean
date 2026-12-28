-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineWalkLimit
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Ordered.Proofs.TimeWalkEnergy

@[expose] public section
noncomputable section

namespace Ordered.LineWalk

open Filter Topology Finset Real

/-! ## Conservation and second moment in the limit

On every finite cover the weighted mass is exactly one, and each
nonzero representative is bounded pointwise by the second moment
divided by the square of its displacement. The resulting summable
majorant suffices for taking the limit even in individual residue sums.
-/

variable {N : ℕ} [NeZero N] {ε s t : ℝ}

def major (ε s : ℝ) (m : ℤ) : ℝ :=
  (if m = 0 then ε⁻¹ else 0) + (2*s/ε^3) * (1 / (m:ℝ)^2)

theorem major_summable (ε s : ℝ) : Summable (major ε s) :=
  (hasSum_ite_eq (0:ℤ) ε⁻¹).summable.add
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left (2*s/ε^3))

theorem lifted_bound (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    lifted N ε s m ≤ major ε s m := by
  by_cases hm : m = 0
  · have hu := (lifted_le N he hs m).trans (TimeWalk.heat_le_inv hN he hs 0 _)
    simpa [major,hm] using hu
  have h₀ := lifted_nonneg N he hs
  obtain ⟨hi,hb⟩ := lifted_moment hN he hs
  have hp := hi.le_tsum m (fun k _ => mul_nonneg (sq_nonneg _) (h₀ k))
  have hx := (mul_le_mul_of_nonneg_left hp he.le).trans hb
  rw [major, ite_eq_right hm, zero_add, ← mul_div_assoc, mul_one, div_div,
    le_div_iff₀ (by positivity)]
  linarith

theorem heat_le_inv (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) : heat ε s m ≤ ε⁻¹ :=
  (le_cyclic (N := 2) le_rfl he hs m).trans (TimeWalk.heat_le_inv le_rfl he hs 0 _)

/-- Discrete heat density on εℤ has total mass one. -/
theorem mass (he : 0 < ε) (hs : 0 ≤ s) : HasSum (heat ε s) ε⁻¹ := by
  have hd (i : ℕ) (m : ℤ) : ‖lifted (i+2) ε s m‖ ≤ major ε s m := by
    rw [Real.norm_of_nonneg (lifted_nonneg _ he hs _)]
    exact lifted_bound (by omega) he hs m
  have ht := tendsto_tsum_of_dominated_convergence (major_summable ε s)
    (lifted_limit stages he hs) (Eventually.of_forall hd)
  have heq (i : ℕ) : ∑' m, lifted (i+2) ε s m = ε⁻¹ :=
    (lifted_mass (by omega) he s).tsum_eq
  have ht' : Tendsto (fun i : ℕ => ∑' m, lifted (i+2) ε s m) atTop (𝓝 ε⁻¹) :=
    tendsto_const_nhds.congr (fun i => (heq i).symm)
  have hi : Summable (heat ε s) := .of_norm_bounded (major_summable ε s)
    (fun m => le_of_tendsto (lifted_limit stages he hs m).norm
      (Eventually.of_forall fun i => hd i m))
  rw [← tendsto_nhds_unique ht ht']
  exact hi.hasSum

theorem markov (he : 0 < ε) (hs : 0 ≤ s) :
    Summable (heat ε s) ∧ ε * (∑' m, heat ε s m) = 1 :=
  ⟨(mass he hs).summable, by rw [(mass he hs).tsum_eq,mul_inv_cancel₀ he.ne']⟩

theorem second_moment (he : 0 < ε) (hs : 0 ≤ s) :
    Summable (fun k : ℤ => ((k:ℝ)*ε)^2 * heat ε s k) ∧
    ε * (∑' k : ℤ, ((k:ℝ)*ε)^2 * heat ε s k) ≤ 2*s := by
  let F (k : ℤ) := ((k:ℝ)*ε)^2 * heat ε s k
  have h₀ : 0 ≤ F := fun k => mul_nonneg (sq_nonneg _) (nonneg he hs k)
  have hb (S : Finset ℤ) : ∑ k ∈ S, F k ≤ 2*s/ε := by
    apply le_of_tendsto (tendsto_finsetSum S fun k _ =>
      (lifted_limit stages he hs k).const_mul (((k:ℝ)*ε)^2))
    refine Eventually.of_forall fun i => ?_
    obtain ⟨hi,hh⟩ := lifted_moment (N := i+2) (by omega) he hs
    refine (hi.sum_le_tsum S (fun k _ => mul_nonneg (sq_nonneg _)
      (lifted_nonneg _ he hs k))).trans ?_
    exact (le_div_iff₀ he).mpr (by rw [mul_comm]; exact hh)
  exact ⟨summable_of_sum_le h₀ hb, by
    rw [mul_comm]; exact (le_div_iff₀ he).mp (Real.tsum_le_of_sum_le h₀ hb)⟩

/-- Absolute upper bound, with no upper bound on the circumference. -/
theorem diagonal (he : 0 < ε) (hs : 0 < s) (m : ℤ) :
    heat ε s m ≤ 3 * (1 + (√s)⁻¹) := by
  obtain ⟨i,hi⟩ := exists_nat_gt (1/ε)
  have hP : 1 ≤ (↑(i+2) : ℝ)*ε := by
    push_cast
    rw [div_lt_iff₀ he] at hi
    linarith
  exact (le_cyclic (N := i+2) (by omega) he hs.le m).trans
    (TimeWalk.diagonal (by omega) he hP hs 0 _)

/-- Full two-time convolution, with the measure factor shown separately. -/
theorem convolution (he : 0 < ε) (hs : 0 ≤ s) (ht : 0 ≤ t) (m : ℤ) :
    heat ε (s+t) m = ε * ∑' j : ℤ, heat ε s j * heat ε t (m-j) := by
  let F (i : ℕ) (j : ℤ) := lifted (i+2) ε s j * cyclic (i+2) ε t (m-j)
  have hF (j : ℤ) : Tendsto (fun i => F i j) atTop (𝓝 (heat ε s j * heat ε t (m-j))) :=
    (lifted_limit stages he hs j).mul (cyclic_limit stages he ht (m-j))
  have hb (i : ℕ) (j : ℤ) : ‖F i j‖ ≤ major ε s j * ε⁻¹ := by
    have h₀ := lifted_nonneg (i+2) he hs j
    have h₁ := cyclic_nonneg (i+2) he ht (m-j)
    have h₂ := lifted_bound (N := i+2) (by omega) he hs j
    unfold F
    rw [Real.norm_of_nonneg (mul_nonneg h₀ h₁)]
    exact mul_le_mul h₂ (TimeWalk.heat_le_inv (by omega) he ht _ _) h₁ (h₀.trans h₂)
  have hsum := tendsto_tsum_of_dominated_convergence ((major_summable ε s).mul_right ε⁻¹)
    hF (Eventually.of_forall hb)
  have hrow (i : ℕ) : ε * (∑' j, F i j) = cyclic (i+2) ε (s+t) m := by
    unfold F
    rw [(lifted_sum (i+2) ε s (fun j => cyclic (i+2) ε t (m-j))).tsum_eq, mul_sum, cyclic,
      ← TimeWalk.semigroup (by omega) he]
    refine sum_congr rfl fun j _ => ?_
    rw [cyclic, Int.cast_sub, ZMod.coe_valMinAbs,
      TimeWalk.trans_inv (by omega) he t j (m : ZMod (i+2))]
    ring
  exact tendsto_nhds_unique (cyclic_limit stages he (add_nonneg hs ht) m)
    ((hsum.const_mul ε).congr hrow)

/-- Continuity also holds from the right at the initial point mass. -/
theorem continuous_initial (he : 0 < ε) (m : ℤ) :
    ContinuousWithinAt (fun s => heat ε s m) (Set.Ioi 0) 0 := by
  have h : ContinuousOn (fun s => heat ε s m) (Set.Icc 0 1) := by
    refine (uniform stages he m 1).continuousOn (Eventually.frequently
      (Eventually.of_forall fun i s _ => ?_))
    exact (cyclic_deriv (by omega) he s m).continuousAt.continuousWithinAt
  exact (h 0 ⟨le_rfl,zero_le_one⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))) fun s h =>
        ⟨le_of_lt h.1,le_of_lt h.2⟩)

theorem initial_deriv (he : 0 < ε) (m : ℤ) :
    HasDerivWithinAt (fun s => heat ε s m) (diffusion ε (heat ε 0) m) (Set.Ici 0) 0 := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun s hs => (heat_deriv he hs m).differentiableAt.differentiableWithinAt)
    (continuous_initial he m) self_mem_nhdsWithin
  have h (k : ℤ) : Tendsto (fun s => heat ε s k) (𝓝[>] (0:ℝ)) (𝓝 (heat ε 0 k)) :=
    continuous_initial he k
  refine ((((h (m+1)).add (h (m-1))).sub ((h m).const_mul 2)).div_const (ε^2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (heat_deriv he hs m).deriv.symm

/-- Strict positivity follows from the differential equation and
conservation, without using a closed formula for the transition law. -/
theorem positive (he : 0 < ε) (hs : 0 < s) (m : ℤ) : 0 < heat ε s m := by
  have hz (k : ℤ) (hk : heat ε s k = 0) :
      heat ε s (k+1) = 0 ∧ heat ε s (k-1) = 0 := by
    have hm : IsLocalMin (fun u => heat ε u k) s := by
      filter_upwards [lt_mem_nhds hs] with u hu
      exact hk.trans_le (nonneg he hu.le k)
    have hd := hm.hasDerivAt_eq_zero (heat_deriv he hs k)
    simp only [diffusion,hk,mul_zero,sub_zero,div_eq_zero_iff,
      ne_of_gt (sq_pos_of_pos he), or_false] at hd
    constructor <;> linarith [nonneg he hs.le (k+1), nonneg he hs.le (k-1)]
  by_contra! hn
  have h₀ := le_antisymm hn (nonneg he hs.le m)
  have ha (j : ℤ) : heat ε s (m+j) = 0 := by
    induction j using Int.induction_on with
    | zero => simpa using h₀
    | succ n ih => simpa [add_assoc] using (hz _ ih).1
    | pred n ih => simpa [sub_eq_add_neg, add_assoc] using (hz _ ih).2
  have hb (k : ℤ) : heat ε s k = 0 := by simpa using ha (k-m)
  have ht := (mass he hs.le).tsum_eq
  simp [hb] at ht
  exact he.ne ht

/-- Absolute convergence of the Chapman--Kolmogorov series with the
measure factor included in each term. -/
theorem semigroup (he : 0 < ε) (hs : 0 ≤ s) (ht : 0 ≤ t) (m : ℤ) :
    HasSum (fun j => ε * heat ε s j * heat ε t (m-j)) (heat ε (s+t) m) := by
  have h : Summable (fun j => heat ε s j * heat ε t (m-j)) :=
    .of_nonneg_of_le (fun j => mul_nonneg (nonneg he hs _) (nonneg he ht _))
      (fun j => mul_le_mul_of_nonneg_left (heat_le_inv he ht _) (nonneg he hs j))
      ((mass he hs).summable.mul_right ε⁻¹)
  rw [convolution he hs ht]
  exact (h.hasSum.mul_left ε).congr_fun fun _ => mul_assoc _ _ _

end Ordered.LineWalk
