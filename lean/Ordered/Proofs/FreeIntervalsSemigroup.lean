-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsOrigin

/-! §22. Constant profiles. Symmetry, the semigroup law, positivity and
strong continuity at zero in the ordinary slice Hilbert space. -/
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

def semigroup (t : ℝ) := F.U D 0 t

omit [IsProbabilityMeasure ν] in
theorem product_power (a : ℝ) {d : ℝ} (hd : 0 < d) (i : ℕ) :
    Mesh.product (fun _ => V) a hd i =
      ((V.step (show 0 < d / ((i+1:ℕ):ℝ) by positivity)).op zero_shift) ^ (i+1) := by
  simp [Mesh.product,Mesh.sampled,Mesh.midpoint,Mesh.transfer]

omit [IsProbabilityMeasure ν] in
theorem product_star (a : ℝ) {d : ℝ} (hd : 0 < d) (i : ℕ) :
    star (Mesh.product (fun _ => V) a hd i) = Mesh.product (fun _ => V) a hd i := by
  have hs {y : ℝ} (hy : 0 < y) : star ((V.step hy).op zero_shift) =
      (V.step hy).op zero_shift := (V.step hy).reverse_eq zero_shift
  rw [product_power,star_pow,hs]

theorem translation {a b : ℝ} (h : a < b) :
    F.U D a b = F.semigroup V D (b-a) := by
  have h' := sub_pos.mpr h
  refine tendsto_nhds_unique (F.convergence D h).2
    ((F.convergence D h').2.congr fun i => ?_)
  rw [product_power,product_power]
  simp only [sub_zero]

theorem semigroup_zero : F.semigroup V D 0 = 1 := F.diag D 0

theorem semigroup_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F.semigroup V D (a+b) = F.semigroup V D a * F.semigroup V D b := by
  rcases hb.eq_or_lt with rfl|h
  · rw [add_zero,F.semigroup_zero,mul_one]
  have h' := lt_add_of_pos_right a h
  change F.U D 0 (a+b) = F.U D 0 a * _
  rw [← F.split D ha h'.le,F.translation V D h',add_sub_cancel_left]

theorem self_adjoint {t : ℝ} (ht : 0 < t) :
    (F.semigroup V D t).adjoint = F.semigroup V D t := by
  have hc := (F.convergence D ht).2
  have ha : Tendsto (fun i => (Mesh.product (fun _ => V) 0 (sub_pos.mpr ht) i).adjoint)
      atTop (𝓝 (F.semigroup V D t).adjoint) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp hc
  exact tendsto_nhds_unique (ha.congr (product_star V _ _)) hc

theorem doubles : Strong.Doubles (F.semigroup V D) := by
  intro d hd
  rw [F.self_adjoint V D hd,F.semigroup_add V D hd.le hd.le]

theorem positive {d : ℝ} (hd : 0 < d) (u : H μ) :
    (⟪u,F.semigroup V D d u⟫_ℂ).re = ‖F.semigroup V D (d/2) u‖^2 := by
  have he := F.doubles V D _ (half_pos hd)
  rw [add_halves] at he
  rw [he]
  change (⟪u,(F.semigroup V D (d/2)).adjoint (F.semigroup V D (d/2) u)⟫_ℂ).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (F.semigroup V D (d/2) u)

theorem semigroup_nat (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    F.semigroup V D (n*t) = F.semigroup V D t ^ n := by
  induction n with
  | zero => simp [F.semigroup_zero V D]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,F.semigroup_add V D (by positivity) ht,ih,pow_succ]

theorem double_norm (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ‖F.semigroup V D ((2:ℝ)^n*s)‖ = ‖F.semigroup V D s‖ ^ (2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,two_mul,F.doubles V D _ (by positivity)]
    have he (A : Op μ) : ‖A‖ ^ 2 = ‖A.adjoint * A‖ := CStarRing.norm_sq
    rw [← he,ih,← pow_mul,pow_succ]

/-- All dyadic points of [0,3] have a common bound, using just one
fixed positive transfer and repeated doubling. -/
theorem dyadic_bound (n k : ℕ) (hk : 0 < k) (h : k ≤ 2^n * 3) :
    ‖F.semigroup V D (k / (2:ℝ)^n)‖ ≤ max 1 ‖F.semigroup V D 1‖ ^ 3 := by
  let M := max 1 ‖F.semigroup V D 1‖
  have hM : 1 ≤ M := le_max_left _ _
  have hm (m : ℕ) : ‖F.semigroup V D ((m:ℝ) * 1)‖ ≤ M^m := by
    rw [F.semigroup_nat V D _ zero_le_one]
    induction m with
    | zero => rw [pow_zero,pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ m ih =>
      rw [pow_succ,pow_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul ih (le_max_right _ _) (norm_nonneg _) (by positivity))
  apply le_of_pow_le_pow_left₀ (show (2:ℕ)^n ≠ 0 by positivity) (by positivity)
  rw [← F.double_norm V D _ (by positivity),mul_div_cancel₀ _ (by positivity),← pow_mul,
    mul_comm 3]
  exact (by simpa using hm k : ‖F.semigroup V D (k:ℝ)‖ ≤ M^k).trans
    (pow_le_pow_right₀ hM h)

end Flow

end Ordered.MeridianApprox.FreeIntervals
end
