-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxMultiplier
public import Ordered.Proofs.MeridianDensity

/-! Section 22. Factoring twisted propagation through the shorter positive free gap. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer MeridianDensity.Rings

variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Rings E) {d κ : ℝ}

/-- The real twisted gap retains at least this fraction of the *entire*
untwisted energy in each first-chaos mode. -/
theorem residual_nonneg (u : Modes (Index E)) :
    0 ≤ P.energy κ u - (1-|κ|) * P.omega u.1 u.2 := by
  have h : κ * (u.1 : ℝ) / P.radius ≤ |κ| * P.omega u.1 u.2 := by
    refine (div_le_div_of_nonneg_right (le_abs_self _) P.positive.le).trans ?_
    rw [abs_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (P.frequency _ _) (abs_nonneg _)
  unfold Rings.energy
  linarith

def residual (hd : 0 ≤ d) (κ : ℝ) : MeridianDensity.Symbol (Index E) where
  value u := Real.exp (-d * (P.energy κ u - (1-|κ|) * P.omega u.1 u.2))
  bound u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hd) (residual_nonneg P u))

theorem shorter (hd : 0 < d) (hκ : |κ| < 1) : 0 < d * (1 - |κ|) :=
  mul_pos hd (sub_pos.mpr hκ)

theorem factor (hd : 0 < d) (hκ : |κ| < 1) :
    (P.twisted hd.le hκ.le).second =
      (P.free (shorter hd hκ).le).second * (residual P hd.le κ).second := by
  apply MeridianDensity.Symbol.mul
  intro u
  rw [P.free_value]
  simp only [Rings.twisted,residual,← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  ring

variable (J : Space E ≃ₗᵢ[ℂ] H μ)

def transport (A : Space E →L[ℂ] Space E) : Op μ :=
  J.toLinearIsometry.toContinuousLinearMap.comp (A.comp J.symm.toLinearIsometry.toContinuousLinearMap)

omit [FiniteDimensional ℂ E] in
theorem transport_apply (A : Space E →L[ℂ] Space E) (v : H μ) :
    transport J A v = J (A (J.symm v)) := rfl

omit [FiniteDimensional ℂ E] in
theorem transport_adj (A : Space E →L[ℂ] Space E) :
    (transport J A).adjoint = transport J A.adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  obtain ⟨u,rfl⟩ := J.surjective u
  obtain ⟨v,rfl⟩ := J.surjective v
  rw [ContinuousLinearMap.adjoint_inner_left,transport_apply,transport_apply,
    J.symm_apply_apply,J.symm_apply_apply,J.inner_map_map,J.inner_map_map,
    ContinuousLinearMap.adjoint_inner_left]

def gap (hd : 0 < d) (hκ : |κ| < 1) : Op μ :=
  transport J (P.twisted hd.le hκ.le).second

def untwisted (hd : 0 < d) : Op μ := transport J (P.free hd.le).second

theorem gap_zero (hd : 0 < d) :
    gap P J hd (by simp : |(0:ℝ)| < 1) = untwisted P J hd := rfl

theorem gap_adj (hd : 0 < d) (hκ : |κ| < 1) :
    (gap P J hd hκ).adjoint = gap P J hd hκ := by
  rw [gap,transport_adj,P.twisted_adjoint]

theorem gap_factor (hd : 0 < d) (hκ : |κ| < 1) :
    gap P J hd hκ = (untwisted P J (shorter hd hκ)).comp
      (transport J (residual P hd.le κ).second) := by
  rw [gap,factor P hd hκ,untwisted]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,transport_apply,transport_apply,transport_apply,
    J.symm_apply_apply]
  rfl

def rotateOp (a : ℝ) := transport J (MeridianDensity.rotation (Index E) a).second

def subspace (n : ℤ) := Pressure.sector (rotateOp J) n

omit [FiniteDimensional ℂ E] in
theorem in_mode (v : H μ) (n : ℤ) :
    v ∈ subspace J n ↔ J.symm v ∈ MeridianDensity.sector (Index E) n := by
  rw [MeridianDensity.sector_eq]
  constructor
  · intro h θ
    apply J.injective
    rw [map_smul,J.apply_symm_apply]
    exact h θ
  · intro h θ
    change transport J _ v = _
    rw [transport_apply,h θ,map_smul,J.apply_symm_apply]

theorem gap_mode (hd : 0 < d) (hκ : |κ| < 1) (n : ℤ) :
    ActsByShift (subspace J n) (κ * n * d / P.radius)
      (untwisted P J hd) (gap P J hd hκ) := by
  have h := P.acts hd.le hκ.le n
  constructor
  · intro v hv
    rw [in_mode,untwisted,transport_apply,J.symm_apply_apply]
    exact h.1 _ ((in_mode J v n).mp hv)
  · intro v hv
    rw [gap,transport_apply,untwisted,transport_apply,h.2 _ ((in_mode J v n).mp hv),map_smul]

omit [FiniteDimensional ℂ E] in
theorem vacuum_mode :
    J (vacuum (Index E)) ∈ subspace J 0 := by
  rw [in_mode,J.symm_apply_apply]
  exact vacuum_zero _

variable [IsProbabilityMeasure μ]

/-- Density input on untwisted gaps only. -/
structure FreeKernel (A : Op μ) where
  K : Ω × Ω → ℝ
  rows : Rows K A
  p : ℝ≥0∞
  gt : 2 < p
  finite : p ≠ ∞
  moment : MemLp K p (μ.prod μ)

def FreeKernel.gain {A : Op μ} (F : FreeKernel A) : Gain A where
  p := F.p
  gt := F.gt
  finite := F.finite
  smoothing := by
    let : Fact (1 ≤ F.p) := ⟨one_le_two.trans F.gt.le⟩
    exact Smoothing.of_rows F.rows F.gt.le F.finite F.moment

/-- No assertion of positivity on the twisted kernel is used. -/
def twistedGain (hd : 0 < d) (hκ : |κ| < 1)
    (F : FreeKernel (untwisted P J (shorter hd hκ))) : Gain (gap P J hd hκ) := by
  rw [gap_factor]
  refine ⟨F.p,F.gt,F.finite,?_⟩
  exact F.gain.smoothing.comp _

end Ordered.MeridianApprox
end
