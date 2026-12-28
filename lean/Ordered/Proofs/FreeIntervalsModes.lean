-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.FreeIntervalsContinuity
public import Ordered.Proofs.FreeIntervalsClock

/-! §22. Ordinary two-time matrix elements of degree-one slice vectors.
Only the Fourier coefficients of single-slice linear readings enter. -/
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

open scoped Real

theorem coeff_even (P : Rings E) (x y : E) (t : ℝ) (k : ℤ) :
    P.coeff x y t (-k) = P.coeff x y t k := by
  simp only [coeff,covariance,basis,omega,eigen,pencil,Int.cast_neg,neg_sq]

theorem series_even (P : Rings E) (x y : E) (t z : ℝ) :
    series (P.coeff x y t) (-z : ℝ) = series (P.coeff x y t) z := by
  rw [series,series,← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro k
  simp [coeff_even,wave]

namespace Flow

variable (F : Flow S ν)

theorem inner_time (a b : ℝ) (u v : H μ) :
    ⟪F.pull a u,F.pull b v⟫_ℂ =
      ⟪S.J.symm u,(evolution P (a-b)).second (S.J.symm v)⟫_ℂ := by
  have aux (s t : ℝ) (h : s < t) (w z : H μ) :
      ⟪F.pull s w,F.pull t z⟫_ℂ =
        ⟪S.J.symm w,(P.free (sub_pos.mpr h).le).second (S.J.symm z)⟫_ℂ := by
    rw [F.pull_inner h,untwisted,transport_apply,← S.J.symm.inner_map_map w,
      S.J.symm_apply_apply]
  rcases lt_trichotomy a b with h|rfl|h
  · have he : |a-b| = b-a := (abs_sub_comm a b).trans (abs_of_pos (sub_pos.mpr h))
    rw [aux a b h]
    simp only [evolution,he]
  · rw [sub_self,evolution_zero,(F.pull a).inner_map_map,S.J.symm.inner_map_map]
  rw [← inner_conj_symm,aux b a h,inner_conj_symm,← ContinuousLinearMap.adjoint_inner_left]
  have ha : (P.free (sub_pos.mpr h).le).second.adjoint =
      (P.free (sub_pos.mpr h).le).second := P.twisted_adjoint _ _
  simp only [evolution,abs_of_pos (sub_pos.mpr h),ha]

end Flow

/-- The normalization of one complex oscillator in the physical longitude basis. -/
def normal (P : Rings E) (k : ℤ) (i : Index E) :=
  ((Real.sqrt ((2*π) * (2*P.omega k i)))⁻¹ : ℝ)

theorem normal_sq (P : Rings E) (k : ℤ) (i : Index E) :
    (normal P k i : ℂ)^2 = (↑((2*π)⁻¹ : ℝ) : ℂ) * (↑(2 * P.omega k i : ℝ) : ℂ)⁻¹ := by
  have h := zero_lt_one.trans_le (P.one_le k i)
  rw [normal,← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity),mul_inv]
  push_cast
  ring

/-- Coordinate data for a single slice smear. No two-time covariance is assumed. -/
structure Packet (S : Slice P μ ι) (v : H μ) (x : E) (c : ℤ → ℂ) : Prop where
  degree : ∀ m, m ≠ 1 → S.J.symm v m = 0
  coord : ∀ w : Word (Index E) 1, (S.J.symm v 1).val w =
    c (w 0).1 * (P.basis (w 0).1).repr x (w 0).2 * normal P (w 0).1 (w 0).2

namespace Packet
variable {v u : H μ} {x y : E} {c d : ℤ → ℂ}

omit [IsProbabilityMeasure μ] in
theorem rotate (g : Packet S v x c) (r : ℝ) :
    Packet S (rotateOp S.J r v) x (fun k => wave k r * c k) := by
  constructor
  · intro m hm
    rw [rotateOp,transport_apply,S.J.symm_apply_apply]
    apply Subtype.ext
    apply lp.ext
    funext w
    rw [MeridianDensity.Symbol.second_apply,g.degree m hm]
    simp
  intro w
  rw [rotateOp,transport_apply,S.J.symm_apply_apply,MeridianDensity.Symbol.second_apply,g.coord]
  simp only [MeridianDensity.Symbol.multiplier,Fin.prod_univ_one,MeridianDensity.rotation]
  ring

def letters (I : Type) : (ℤ × I) ≃ Word I 1 where
  toFun p _ := p
  invFun w := w 0
  left_inv _ := rfl
  right_inv w := by funext i; rw [Fin.eq_zero i]

omit [IsProbabilityMeasure μ] in
theorem spectral (gu : Packet S u x c) (gv : Packet S v y d) (t : ℝ) :
    ⟪S.J.symm u,(evolution P t).second (S.J.symm v)⟫_ℂ =
      ∑' k, conj (c k) * d k * P.coeff x y t k := by
  rw [lp.inner_eq_tsum,tsum_eq_single 1 (fun m hm => by rw [gu.degree m hm,inner_zero_left])]
  let U := (S.J.symm u 1).val
  let B := ((evolution P t).second (S.J.symm v) 1).val
  change ⟪U,B⟫_ℂ = _
  let f := fun w => ⟪U w,B w⟫_ℂ
  have hs : Summable (f ∘ letters (Index E)) :=
    (lp.hasSum_inner U B (𝕜 := ℂ)).summable.comp_injective (letters (Index E)).injective
  rw [lp.inner_eq_tsum,← (letters (Index E)).tsum_eq f]
  refine hs.tsum_prod.trans ?_
  apply tsum_congr
  intro k
  rw [tsum_fintype,coeff,Complex.real_smul,covariance,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hm := normal_sq P k i
  simp only [Function.comp_apply,f,U,B,RCLike.inner_apply',gu.coord,
    MeridianDensity.Symbol.second_apply,gv.coord,MeridianDensity.Symbol.multiplier,
    Fin.prod_univ_one,evolution,free_value,letters,Equiv.coe_fn_mk,MeridianDensity.entry,line,
    map_mul,Complex.conj_ofReal]
  rw [show -|t| * P.omega k i = -P.omega k i * |t| by ring]
  calc
    _ = conj (c k) * d k * (conj ((P.basis k).repr x i) * (P.basis k).repr y i) *
        (Real.exp (-P.omega k i * |t|) : ℂ) * (normal P k i : ℂ)^2 := by ring
    _ = _ := by rw [hm]; ring

theorem rotated_inner (gu : Packet S u x c) (gv : Packet S v y d)
    (F : Flow S ν) (a b r s : ℝ) :
    ⟪F.pull a (rotateOp S.J r u),F.pull b (rotateOp S.J s v)⟫_ℂ =
      series (fun k => conj (c k) * d k * P.coeff x y (a-b) k) (s-r : ℝ) := by
  rw [F.inner_time,(gu.rotate r).spectral (gv.rotate s),series]
  apply tsum_congr
  intro k
  have he : conj (wave k r) * wave k s = wave k (s-r : ℝ) := by
    simp only [wave,← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,
      map_intCast,Complex.conj_I,Complex.ofReal_sub]
    congr 1
    ring
  rw [map_mul,← he]
  ring

end Packet

end Ordered.MeridianApprox.FreeIntervals
end
