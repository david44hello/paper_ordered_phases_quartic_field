-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxSmears
public import Ordered.Proofs.MeridianApproxStep

/-! Section 22. Local holomorphic factorization around unbounded insertions. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings
variable {Ω E ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {P : Rings E} {S : Slice P μ ι} {κ d : ℝ}

/-- A real parameter strictly inside the strip leaves positive smoothing
time available uniformly along the imaginary axis. -/
structure Window where
  r : ℝ
  pos : 0 < r
  lt : r < 1

namespace Window

variable (W : Window)

def around (hk : |κ| < 1) : Window :=
  ⟨(1+|κ|)/2,by positivity,by linarith⟩

theorem covers (hk : |κ| < 1) : |κ| < (around hk).r := by
  change |κ| < (1+|κ|)/2
  linarith

theorem unit (hk : |κ| < W.r) : |κ / W.r| < 1 := by
  rw [abs_div,abs_of_pos W.pos,div_lt_iff₀ W.pos,one_mul]
  exact hk

theorem base_pos (hd : 0 < d) : 0 < d * (1-W.r) := mul_pos hd (sub_pos.mpr W.lt)
theorem inner_pos (hd : 0 < d) : 0 < d * W.r := mul_pos hd W.pos

variable (P : Rings E) (J : Space E ≃ₗᵢ[ℂ] H μ)

/-- Ordinary gap, followed in operator order by a rescaled complex gap. -/
def residualGap (hd : 0 < d) (z : ℂ) : Op μ :=
  transport J (P.holomorphicGap (W.inner_pos hd).le z)

def family (hd : 0 < d) (z : ℂ) : Op μ :=
  (untwisted P J (W.base_pos hd)).comp (W.residualGap P J hd z)

omit [IsProbabilityMeasure μ] in
theorem residual_diff (hd : 0 < d) :
    DifferentiableOn ℂ (W.residualGap P J hd) (band 1) := by
  have h := (P.gap_analytic (W.inner_pos hd)).differentiableOn
  exact (differentiableOn_const J.toLinearIsometry.toContinuousLinearMap).clm_comp
    (h.clm_comp (differentiableOn_const J.symm.toLinearIsometry.toContinuousLinearMap))

omit [IsProbabilityMeasure μ] in
theorem family_diff (hd : 0 < d) :
    DifferentiableOn ℂ (W.family P J hd) (band 1) :=
  (differentiableOn_const _).clm_comp (W.residual_diff P J hd)

omit [IsProbabilityMeasure μ] in
theorem family_real (hd : 0 < d) (hk : |κ| < W.r) :
    W.family P J hd (κ / W.r : ℝ) = gap P J hd (hk.trans W.lt) := by
  have he : (P.twisted hd.le (hk.trans W.lt).le).second =
      (P.free (W.base_pos hd).le).second *
        (P.twisted (W.inner_pos hd).le (W.unit hk).le).second := by
    apply MeridianDensity.Symbol.mul
    intro u
    rw [P.free_value]
    simp only [Rings.twisted, ← Complex.ofReal_mul, ← Real.exp_add, Rings.energy]
    congr 2
    have h₁ := W.pos.ne'
    have h₂ := P.positive.ne'
    field_simp
    ring
  rw [family,untwisted,residualGap,P.gap_real (W.inner_pos hd) (W.unit hk),gap,he]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,transport_apply,transport_apply,transport_apply,
    J.symm_apply_apply]
  rfl

omit [IsProbabilityMeasure μ] in
theorem family_imag (hd : 0 < d) (s : ℝ) :
    W.family P J hd (s * Complex.I) =
      (untwisted P J hd).comp (rotateOp J (s*(d*W.r)/P.radius)) := by
  have he : (P.free hd.le).second = (P.free (W.base_pos hd).le).second *
      (P.free (W.inner_pos hd).le).second := by
    apply MeridianDensity.Symbol.mul
    intro u
    simp only [P.free_value,← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  rw [family,residualGap,P.gap_imaginary (W.inner_pos hd),untwisted,untwisted,he,rotateOp]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,transport_apply,J.symm_apply_apply]
  rfl

end Window

namespace Slice

variable (S : Slice P μ ι) (W : Window)

/-- Reuse a fixed real smoothing portion throughout the open strip. -/
def insAt (hd : 0 < d) (hk : |κ| < 1) (Y : S.Half) : Op μ :=
  (S.gain hd hk).insert S.reflect (S.polyWeight hd hk Y)

theorem insAt_acts (hd : 0 < d) (hk : |κ| < 1) (Y : S.Half) :
    Acts (S.insAt hd hk Y) (doubled S.θ Y.val) (gap P S.J hd hk) :=
  (S.gain hd hk).acts S.reflect (S.polyWeight_ae hd hk Y)

def holIns (W : Window) (hd : 0 < d) (Y : S.Half) (z : ℂ) : Op μ :=
  (S.insAt (W.base_pos hd) zero_shift Y).comp (W.residualGap P S.J hd z)

theorem holIns_acts (hd : 0 < d) (Y : S.Half) (z : ℂ) :
    Acts (S.holIns W hd Y z) (doubled S.θ Y.val) (W.family P S.J hd z) :=
  fun v => S.insAt_acts (W.base_pos hd) zero_shift Y (W.residualGap P S.J hd z v)

theorem holIns_diff (hd : 0 < d) (Y : S.Half) :
    DifferentiableOn ℂ (S.holIns W hd Y) (band 1) :=
  (differentiableOn_const _).clm_comp (W.residual_diff _ _ hd)

theorem holIns_real (hd : 0 < d) (Y : S.Half) (hk : |κ| < W.r) :
    S.holIns W hd Y (κ / W.r : ℝ) = S.insAt hd (hk.trans W.lt) Y := by
  have he := S.holIns_acts W hd Y (κ / W.r : ℝ)
  rw [W.family_real _ _ hd hk] at he
  exact he.unique (S.insAt_acts hd _ _)

theorem holIns_imag (hd : 0 < d) (Y : S.Half) (s : ℝ) :
    S.holIns W hd Y (s * Complex.I) =
      (S.insAt hd zero_shift Y).comp (rotateOp S.J (s*(d*W.r)/P.radius)) := by
  have he := S.holIns_acts W hd Y (s * Complex.I)
  rw [W.family_imag] at he
  exact he.unique fun v => S.insAt_acts hd zero_shift Y
    (rotateOp S.J (s*(d*W.r)/P.radius) v)

namespace Step
variable {S} (a : Step S)

def flip : Step S where
  left := a.right
  right := a.left
  lpos := a.rpos
  rpos := a.lpos
  half := a.half
  measurable := a.measurable
  moments := a.moments
  invariant := a.invariant

theorem flip_eq (hk : |κ| < 1) (Y : S.Half) :
    a.flip.onPoly hk Y = (a.onPoly hk Y).adjoint := (a.poly_adj hk Y).symm

def hol (W : Window) (Y : S.Half) (z : ℂ) : Op μ :=
  (W.family P S.J a.lpos z).comp (S.holIns W a.rpos Y z)

theorem hol_diff (Y : S.Half) : DifferentiableOn ℂ (a.hol W Y) (band 1) :=
  (W.family_diff P S.J a.lpos).clm_comp (S.holIns_diff W a.rpos Y)

theorem hol_real (Y : S.Half) (hk : |κ| < W.r) :
    a.hol W Y (κ / W.r : ℝ) = a.onPoly (hk.trans W.lt) Y := by
  rw [hol, W.family_real _ _ _ hk, S.holIns_real _ _ _ hk]
  rfl

/-- Actual composition on purely imaginary tilt parameters. The two
free gaps have ordinary longitude rotations, with their respective lengths. -/
def rotated (W : Window) (Y : S.Half) (s : ℝ) : Op μ :=
  ((untwisted P S.J a.lpos).comp (rotateOp S.J (s*(a.left*W.r)/P.radius))).comp
    ((S.insAt a.rpos zero_shift Y).comp (rotateOp S.J (s*(a.right*W.r)/P.radius)))

theorem hol_imag (Y : S.Half) (s : ℝ) : a.hol W Y (s * Complex.I) = a.rotated W Y s := by
  rw [hol,W.family_imag,S.holIns_imag]
  rfl

end Step
end Slice

end Ordered.MeridianApprox
end
