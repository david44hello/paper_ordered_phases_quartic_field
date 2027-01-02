-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsSemigroup

/-! §22. No uniform norm assumption at macroscopic lengths is necessary.
Bound the dyadics by doubling, then approach each time from above on
bounded vectors, which have already been proved continuous at zero. -/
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

theorem dyadics (t : ℝ) (ht : t ∈ Icc (1:ℝ) 2) :
    ∃ k : ℕ → ℕ, (∀ n, 0 < k n ∧ k n ≤ 2^n*3) ∧
      Tendsto (fun n => k n / (2:ℝ)^n - t) atTop (𝓝[>] 0) := by
  let k := fun n : ℕ => ⌊t * (2:ℝ)^n⌋₊ + 1
  have hu (n : ℕ) : (k n : ℝ) ≤ t * (2:ℝ)^n + 1 := by
    have hn : 0 ≤ t := zero_le_one.trans ht.1
    simp only [k,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have hl (n : ℕ) : 0 < k n / (2:ℝ)^n - t := by
    rw [sub_pos,lt_div_iff₀ (by positivity)]
    simp only [k,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨k,fun n => ⟨Nat.succ_pos _,?_⟩,tendsto_nhdsWithin_iff.mpr ⟨?_,
    Eventually.of_forall hl⟩⟩
  · have hc : (k n:ℝ) ≤ (2:ℝ)^n * 3 := by
      have hh := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ (2:ℝ)^n by positivity)
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n),hu n]
    exact_mod_cast hc
  have h0 : Tendsto (fun n : ℕ => (1:ℝ) / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine squeeze_zero (fun n => (hl n).le) (fun n => ?_) h0
  rw [sub_le_iff_le_add]
  have hd : 0 < (2:ℝ)^n := by positivity
  field_simp
  linarith [hu n]

theorem magnitude (t : ℝ) (ht : t ∈ Icc (1:ℝ) 2) :
    ‖F.semigroup V D t‖ ≤ max 1 ‖F.semigroup V D 1‖ ^ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply (Lp.simpleFunc.denseRange (μ := μ) (E := ℂ) (p := 2) ENNReal.ofNat_ne_top).induction_on
    (p := fun x => ‖F.semigroup V D t x‖ ≤ max 1 ‖F.semigroup V D 1‖ ^ 3 * ‖x‖) u
    (isClosed_le (by fun_prop) (by fun_prop))
  intro z
  let v : H μ := z
  have hb : ∃ c : ℝ, ∀ᵐ x ∂μ, ‖v x‖ ≤ c := by
    obtain ⟨c,hm⟩ := (Lp.simpleFunc.toSimpleFunc z).exists_forall_norm_le
    exact ⟨c,(Lp.simpleFunc.toSimpleFunc_eq_toFun z).mono fun x hx => hx ▸ hm x⟩
  obtain ⟨k,hk,hlim⟩ := dyadics t ht
  have hc := (Strong.strong_test (F.doubles V D) (F.weak D v hb)).comp hlim
  have hh := ((F.semigroup V D t).continuous.tendsto v).comp hc
  refine le_of_tendsto hh.norm ?_
  filter_upwards [hlim.eventually self_mem_nhdsWithin] with n hn
  let s := k n / (2:ℝ)^n
  have hs : 0 < s - t := hn
  change ‖F.semigroup V D t (F.semigroup V D (s-t) v)‖ ≤ _
  have he : F.semigroup V D t * F.semigroup V D (s-t) = F.semigroup V D s := by
    rw [← F.semigroup_add V D (zero_le_one.trans ht.1) hs.le,add_sub_cancel]
  change ‖(F.semigroup V D t * F.semigroup V D (s-t)) v‖ ≤ _
  rw [he]
  exact (F.semigroup V D s).le_of_opNorm_le (F.dyadic_bound V D n _ (hk n).1 (hk n).2) v

theorem strong (u : H μ) : Tendsto (fun t => F.semigroup V D t u)
    (𝓝[>] (0:ℝ)) (𝓝 u) :=
  Strong.at_zero (F.doubles V D) (F.magnitude V D) (F.weak D) u

end Flow

end Ordered.MeridianApprox.FreeIntervals
end
