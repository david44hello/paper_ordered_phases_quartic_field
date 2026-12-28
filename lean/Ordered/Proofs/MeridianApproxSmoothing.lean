-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianApproxGaussian
public import Ordered.Proofs.SlabTransferBlocks

/-! Section 22. Smoothing from the untwisted free endpoint kernel. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianApprox
open Pressure MeridianDensity

open SlabTransfer
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p : ℝ≥0∞} {A : H μ →L[ℂ] H μ} {K : Ω × Ω → ℝ}

/-- Identify a smoothed Lp representative of the original L² action. -/
structure Smoothing (A : H μ →L[ℂ] H μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  lift : H μ →L[ℂ] Lp ℂ p μ
  ae : ∀ v : H μ, ⇑(lift v) =ᵐ[μ] A v

def rowSize (μ : Measure Ω) (K : Ω × Ω → ℝ) (p : ℝ≥0∞) (x : Ω) :=
  (∫ y, ‖K (x,y)‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹

theorem rowSize_mem (hK : Measurable K) (hp : p ≠ 0) (ht : p ≠ ∞)
    (h : MemLp K p (μ.prod μ)) : MemLp (rowSize μ K p) p μ := by
  have hr := ENNReal.toReal_pos hp ht
  have hi := (integrable_norm_rpow_iff hK.aestronglyMeasurable hp ht).mpr h
  have hm : Measurable (rowSize μ K p) := by
    have e : StronglyMeasurable (fun x => ∫ y, ‖K (x,y)‖ ^ p.toReal ∂μ) :=
      (hK.norm.pow_const p.toReal).stronglyMeasurable.integral_prod_right'
    exact e.measurable.pow_const _
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable hp ht]
  refine hi.integral_prod_left.congr (ae_of_all _ fun x => ?_)
  have hn : 0 ≤ ∫ y, ‖K (x,y)‖ ^ p.toReal ∂μ := integral_nonneg fun y => by positivity
  change _ = ‖rowSize μ K p x‖ ^ p.toReal
  rw [Real.norm_eq_abs, rowSize,abs_of_nonneg (Real.rpow_nonneg hn _),
    ← Real.rpow_mul hn,inv_mul_cancel₀ hr.ne', Real.rpow_one]

/-- Pointwise Cauchy--Schwarz followed by monotonicity of the row norm
on a probability space. No bound on individual exceptional rows is used. -/
theorem rows_bound (r : Rows K A) (hp : 2 ≤ p) (ht : p ≠ ∞)
    (h : MemLp K p (μ.prod μ)) (v : H μ) :
    ∀ᵐ x ∂μ, ‖A v x‖ ≤ ‖v‖ * ‖rowSize μ K p x‖ := by
  have hn : p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 2) hp).ne'
  have hi := (integrable_norm_rpow_iff r.meas.aestronglyMeasurable hn ht).mpr h
  filter_upwards [hi.prod_right_ae,r.formula v] with x hx hv
  let f := fun y => K (x,y)
  have hm : Measurable f := r.meas.comp (measurable_const.prodMk measurable_id)
  have hf : MemLp f p μ := (integrable_norm_rpow_iff hm.aestronglyMeasurable hn ht).mp hx
  have hf₂ := hf.mono_exponent hp
  let u : H μ := SlabTransfer.includeReal μ (hf₂.toLp _)
  have he : A v x = ⟪u,v⟫_ℂ := by
    rw [hv.2, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [includeReal_ae (hf₂.toLp _), hf₂.coeFn_toLp] with y hy hfy
    dsimp only [u]
    rw [RCLike.inner_apply',hy,hfy,Complex.conj_ofReal]
    rfl
  have hu : ‖u‖ ≤ ‖rowSize μ K p x‖ := by
    have heq : ‖u‖ ≤ ‖hf₂.toLp _‖ := by
      have h₁ := Complex.ofRealCLM.norm_compLp_le (hf₂.toLp _)
      rw [Complex.ofRealCLM_norm,one_mul] at h₁
      exact h₁
    refine heq.trans ?_
    rw [Lp.norm_toLp]
    refine (ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
      (eLpNorm_le_eLpNorm_of_exponent_le hp)).trans ?_
    rw [hf.eLpNorm_eq_integral_rpow_norm hn ht, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _)]
    exact Real.le_norm_self _
  rw [he,mul_comm ‖v‖]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))

namespace Smoothing
variable [Fact (1 ≤ p)]

omit [IsProbabilityMeasure μ] in
def of_dom (a : Ω → ℝ) (ha : MemLp a p μ)
    (h : ∀ v : H μ, ∀ᵐ x ∂μ, ‖A v x‖ ≤ ‖v‖ * ‖a x‖) : Smoothing A p := by
  have hm (v : H μ) : MemLp (A v) p μ :=
    ha.of_le_mul (Lp.aestronglyMeasurable (A v)) (h v)
  let l : H μ →ₗ[ℂ] Lp ℂ p μ :=
    { toFun := fun v => (hm v).toLp _
      map_add' := by
        intro x y
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by rw [map_add]; exact Lp.coeFn_add _ _)
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [(hm (c • x)).coeFn_toLp, Lp.coeFn_smul c ((hm x).toLp _),
          (hm x).coeFn_toLp, Lp.coeFn_smul c (A x)] with s hs ht hx he
        change _ = (c • (hm x).toLp _) s
        rw [hs,ht,map_smul,he,Pi.smul_apply,Pi.smul_apply,hx] }
  refine ⟨l.mkContinuous ‖ha.toLp _‖ ?_,fun v => (hm v).coeFn_toLp⟩
  intro v
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h v,(hm v).coeFn_toLp,ha.coeFn_toLp] with x hx he ha'
  change ‖(hm v).toLp _ x‖ ≤ _
  rw [he,ha']
  exact hx

def of_rows (r : Rows K A) (hp : 2 ≤ p) (ht : p ≠ ∞)
    (h : MemLp K p (μ.prod μ)) : Smoothing A p :=
  of_dom _ (rowSize_mem r.meas (by exact (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 2) hp).ne')
    ht h) (rows_bound r hp ht h)

def comp (s : Smoothing A p) (T : H μ →L[ℂ] H μ) : Smoothing (A.comp T) p :=
  ⟨s.lift.comp T,fun v => s.ae (T v)⟩

end Smoothing

end Ordered.MeridianApprox
end
