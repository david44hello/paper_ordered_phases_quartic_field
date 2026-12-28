-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsStrong
public import Ordered.Proofs.FreeIntervalsCompact

/-! §23. Recover all constant-segment powers at an arbitrary real length
from the ordinary spectral identity for integer powers of a self-adjoint
operator. The floor comparison uses only local boundedness and the
semigroup law. No functional calculus with real exponents is used. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox.FreeIntervals
open Pressure MeridianDensity SlabTransfer MeridianDensity.Rings LineOperator

variable {Ω Λ E ι : Type} [MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Λ} [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι}

namespace Flow
variable (F : Flow S ν) (V : Energy S) (D : Profile ν (F.density (fun _ => V)))

theorem locally_bounded (s : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 s, ‖F.semigroup V D t‖ ≤ M := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  let m := n+1
  let C := max 1 (max 1 ‖F.semigroup V D 1‖ ^ 3)
  have hC : 1 ≤ C := le_max_left _ _
  have hpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C^m,by positivity,fun t ht => ?_⟩
  have hm : (0:ℝ) < m := by unfold m; positivity
  let u := t / m
  have hu : 0 ≤ u := div_nonneg ht.1 hm.le
  have he : u ≤ 2 := by
    apply (div_le_iff₀ hm).mpr
    unfold m
    push_cast
    linarith [ht.2,ht.1]
  have hb : ‖F.semigroup V D u‖ ≤ C := by
    rcases hu.eq_or_lt with h|h
    · rw [← h,F.semigroup_zero]
      exact ContinuousLinearMap.norm_id_le.trans hC
    exact Strong.near_bound (F.doubles V D) (F.magnitude V D) h he
  have hk (j : ℕ) : ‖F.semigroup V D u ^ j‖ ≤ C^j := by
    induction j with
    | zero => rw [pow_zero,pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ j ih =>
      rw [pow_succ,pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hb (norm_nonneg _) (by positivity))
  have hh := hk m
  rw [← F.semigroup_nat V D m hu,show (m:ℝ)*u = t from mul_div_cancel₀ _ hm.ne'] at hh
  exact hh

variable {s t : ℝ}

theorem finite_rank_limit (ht : 0 < t) : Approximable (F.semigroup V D t) :=
  approximable (F.represents D ht) (F.kernel_mem D ht)

theorem spectral {n : ℕ} (ht : 0 < t) (hn : 0 < n) (i : ℕ) :
    singular (F.semigroup V D t ^ n) i = singular (F.semigroup V D t) i ^ n :=
  singular_power (F.self_adjoint V D ht) (F.finite_rank_limit V D ht) hn i

theorem scale_le (hs : 0 < s) (ht : 0 < t) (i : ℕ) :
    singular (F.semigroup V D t) i ≤ singular (F.semigroup V D s) i ^ (t/s) := by
  obtain ⟨M,hM,hb⟩ := F.locally_bounded V D s
  let a := t/s
  let k (n : ℕ) := ⌊a * n⌋₊
  let X := singular (F.semigroup V D t) i
  let Y := singular (F.semigroup V D s) i
  have hx : 0 ≤ X := singular_nonneg _ _
  have hy : 0 ≤ Y := singular_nonneg _ _
  have ha : 0 < a := div_pos ht hs
  have hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have h₁ := (Real.continuousAt_const_rpow' (a := Y) ha.ne').tendsto.comp hk
  have h₂ := (Real.continuousAt_const_rpow (a := M) (b := 0) hM.ne').tendsto.comp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0))
  have h₃ := h₁.mul h₂
  rw [Real.rpow_zero,mul_one] at h₃
  refine ge_of_tendsto h₃ ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_nat_floor_mul_atTop a ha).eventually (eventually_gt_atTop 0)] with n hn hn'
  change 0 < k n at hn'
  change X ≤ Y ^ ((k n : ℝ) / n) * M ^ ((1:ℝ)/n)
  have hne : (n:ℝ) ≠ 0 := by positivity
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast hy,← Real.rpow_mul_natCast hM.le,
    div_mul_cancel₀ _ hne,div_mul_cancel₀ _ hne,Real.rpow_natCast,Real.rpow_one]
  let r := (n:ℝ)*t - k n*s
  have he : a * n * s = (n:ℝ)*t := by unfold a; field_simp
  have hr : r ∈ Icc 0 s := by
    have lo : (k n : ℝ) ≤ a*n := Nat.floor_le (by positivity)
    have hi : a*n < (k n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h₄ := mul_le_mul_of_nonneg_right lo hs.le
    have h₅ := mul_lt_mul_of_pos_right hi hs
    unfold r
    constructor <;> linarith
  unfold X Y
  rw [← F.spectral V D ht hn,← F.spectral V D hs hn',
    ← F.semigroup_nat V D _ ht.le,← F.semigroup_nat V D _ hs.le]
  have hsplit : F.semigroup V D ((n:ℝ)*t) =
      F.semigroup V D ((k n:ℝ)*s) * F.semigroup V D r := by
    rw [← F.semigroup_add V D (by positivity) hr.1]
    unfold r
    rw [add_sub_cancel]
  rw [hsplit]
  exact (singular_mul _ _ _).trans
    (mul_le_mul_of_nonneg_left (hb _ hr) (singular_nonneg _ _))

theorem scale (hs : 0 < s) (ht : 0 < t) (i : ℕ) :
    singular (F.semigroup V D s) i ^ (t/s) = singular (F.semigroup V D t) i := by
  refine le_antisymm ?_ (F.scale_le V D hs ht i)
  refine (Real.rpow_le_rpow (singular_nonneg _ _) (F.scale_le V D ht hs i)
    (div_pos ht hs).le).trans_eq ?_
  rw [← Real.rpow_mul (singular_nonneg _ _),show s / t * (t / s) = 1 by field_simp,
    Real.rpow_one]

namespace Regular
variable {F : Flow S ν} {W : ℝ → Energy S} (G : F.Regular W) {R : ℝ} {T : Traces}

theorem trace_of_reference (hR : 0 < R)
    (href : ∀ a ∈ Icc 0 (halfTime R), HasSum (fun i =>
      singular (F.semigroup (W a) (G.frozen a) (halfTime R)) i) (T.short (rise R a))) :
    G.ConstantTrace R T := by
  intro a b ha h hb
  rw [F.translation (W a) (G.frozen a) h]
  simp_rw [F.scale (W a) (G.frozen a) (sub_pos.mpr h) (halfTime_pos hR)]
  exact href a ⟨ha,h.le.trans hb⟩

end Regular
end Flow

end Ordered.MeridianApprox.FreeIntervals
end
