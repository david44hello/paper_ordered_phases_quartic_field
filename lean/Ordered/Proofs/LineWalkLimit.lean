-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LineWalkCover
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section
noncomputable section

namespace Ordered.LineWalk

open Filter Topology Finset Real

/-! ## The heat kernel on εℤ as the limit of finite cycles

The infimum formula is used only at nonnegative times. The comparison
on a common multiple shows that the infimum is attained in the limit
along every sequence of sizes tending to infinity. Convergence is
uniform on bounded time intervals for each fixed offset.
-/

open TimeWalk

variable {N : ℕ} [NeZero N] {ε s : ℝ}

def heat (ε s : ℝ) (m : ℤ) : ℝ :=
  sInf (Set.range (fun i : ℕ => cyclic (i+2) ε s m))

theorem nonneg (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) : 0 ≤ heat ε s m := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨i,rfl⟩
  exact cyclic_nonneg _ he hs _

theorem le_cyclic (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    heat ε s m ≤ cyclic N ε s m := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact cyclic_nonneg _ he hs _
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hN
    rw [add_comm] at hi
    subst N
    exact Set.mem_range_self i

theorem cyclic_error (hN : 2 ≤ N) (he : 0 < ε) (hs : 0 ≤ s)
    (m : ℤ) (hm : 2 * m.natAbs ≤ N) :
    |heat ε s m - cyclic N ε s m| ≤ 8*s / ((N:ℝ)^2 * ε^3) := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_cyclic hN he hs m)),
    sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨i,rfl⟩
  exact sub_le_iff_le_add.mpr (compare (K := i+2) hN he hs m hm)

theorem uniform {a : ℕ → ℕ} [∀ i, NeZero (a i)] (ha : Tendsto a atTop atTop)
    (he : 0 < ε) (m : ℤ) (T : ℝ) :
    TendstoUniformlyOn (fun i s => cyclic (a i) ε s m) (fun s => heat ε s m)
      atTop (Set.Icc 0 T) := by
  have hlim : Tendsto (fun i => (8*T / ε^3) / (a i : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp ha))
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hd => ?_
  filter_upwards [ha.eventually (eventually_ge_atTop 2),
    ha.eventually (eventually_ge_atTop (2*m.natAbs)),hlim.eventually (gt_mem_nhds hd)]
    with i h₁ h₂ h₃ s hs
  rw [Real.dist_eq]
  refine (cyclic_error h₁ he hs.1 m h₂).trans_lt (lt_of_le_of_lt ?_ h₃)
  rw [mul_comm ((a i:ℝ)^2), div_mul_eq_div_div]
  gcongr
  exact hs.2

theorem cyclic_limit {a : ℕ → ℕ} [∀ i, NeZero (a i)] (ha : Tendsto a atTop atTop)
    (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    Tendsto (fun i => cyclic (a i) ε s m) atTop (𝓝 (heat ε s m)) :=
  (uniform ha he m s).tendsto_at (Set.right_mem_Icc.mpr hs)

theorem lifted_limit {a : ℕ → ℕ} [∀ i, NeZero (a i)] (ha : Tendsto a atTop atTop)
    (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) :
    Tendsto (fun i => lifted (a i) ε s m) atTop (𝓝 (heat ε s m)) := by
  apply (cyclic_limit ha he hs m).congr'
  filter_upwards [ha.eventually (eventually_gt_atTop (2*m.natAbs))] with i hi
  exact (ite_eq_left ((ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by omega, by omega⟩)).symm

theorem stages : Tendsto (fun i : ℕ => i+2) atTop atTop :=
  tendsto_atTop_mono (fun i => Nat.le_add_right i 2) tendsto_id

theorem even (he : 0 < ε) (hs : 0 ≤ s) (m : ℤ) : heat ε s (-m) = heat ε s m := by
  refine tendsto_nhds_unique (cyclic_limit stages he hs (-m))
    ((cyclic_limit stages he hs m).congr (fun i => ?_))
  have hN : 2 ≤ i+2 := by omega
  rw [cyclic, cyclic, Int.cast_neg, TimeWalk.heat_symm hN he s,
    TimeWalk.trans_inv hN he s (m:ZMod (i+2)) 0, zero_sub]

theorem heat_zero (he : 0 < ε) (m : ℤ) :
    heat ε 0 m = if m = 0 then ε⁻¹ else 0 := by
  refine tendsto_nhds_unique (lifted_limit stages he le_rfl m)
    (tendsto_const_nhds.congr (fun i => ?_))
  by_cases hm : m = 0
  · simp [hm,lifted,cyclic,TimeWalk.heat_zero]
  rw [ite_eq_right hm, lifted]
  split
  next h =>
    have hn : (0 : ZMod (i+2)) ≠ m := by
      intro hx
      rw [← hx, ZMod.valMinAbs_zero] at h
      exact hm h.symm
    simp [cyclic,TimeWalk.heat_zero,hn]
  · rfl

def diffusion (ε : ℝ) (f : ℤ → ℝ) (m : ℤ) :=
  (f (m+1) + f (m-1) - 2*f m) / ε^2

theorem cyclic_deriv (hN : 2 ≤ N) (he : 0 < ε) (s : ℝ) (m : ℤ) :
    HasDerivAt (fun u => cyclic N ε u m) (diffusion ε (cyclic N ε s) m) s := by
  have h := TimeWalk.heat_evolves ε (0:ZMod N) s (m:ZMod N)
  simp only [TimeWalk.generator_apply] at h
  simp only [cyclic, diffusion, Int.cast_add, Int.cast_sub, Int.cast_one,
    TimeWalk.heat_symm hN he _ 0]
  exact h

/-- The line kernel solves the nearest-neighbor heat equation. -/
theorem heat_deriv (he : 0 < ε) (hs : 0 < s) (m : ℤ) :
    HasDerivAt (fun u => heat ε u m) (diffusion ε (heat ε s) m) s := by
  have hu (k : ℤ) := (uniform stages he k (s+1)).mono
    (Set.Ioo_subset_Icc_self : Set.Ioo 0 (s+1) ⊆ _)
  have hU : TendstoUniformlyOn (fun i : ℕ => fun t => diffusion ε (cyclic (i+2) ε t) m)
      (fun t => diffusion ε (heat ε t) m) atTop (Set.Ioo 0 (s+1)) :=
    (uniformContinuous_div_const' (ε^2)).comp_tendstoUniformlyOn
      (((hu (m+1)).add (hu (m-1))).sub
        ((Real.uniformContinuous_const_mul (x := 2)).comp_tendstoUniformlyOn (hu m)))
  exact hasDerivAt_of_tendstoUniformlyOn (f := fun i u => cyclic (i+2) ε u m)
    isOpen_Ioo hU (Eventually.of_forall fun i t _ => cyclic_deriv (by omega) he t m)
    (fun u hu => cyclic_limit stages he hu.1.le m) ⟨hs, by linarith⟩

theorem continuousOn_heat (he : 0 < ε) (m : ℤ) :
    ContinuousOn (fun u => heat ε u m) (Set.Ioi 0) :=
  fun _ hs => (heat_deriv he hs m).continuousAt.continuousWithinAt

end Ordered.LineWalk
