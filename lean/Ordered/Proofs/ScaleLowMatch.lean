-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionRegression

/-! Project the common Gaussian sample to the normalized low graph law. Centering the potential cancels from the probability. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block ScaleMatching

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {S : Sample Ω X} {a : ℝ} {f : Ω → Y} {w : Y → ℝ} {ρ : Measure Y} {u : Y → X}

theorem normalized (hs : 0 < S.Z γ q) (hf : Measurable f) (hu : Measurable u)
    (hw : Measurable w) (hm : γ.map f = ρ)
    (hD : ∀ t, S.D q t = Real.exp a * w (f t)) (hY : S.Y = u ∘ f) :
    (ScaleEvolution.tilt ρ (fun y => (∫ z, w z ∂ρ)⁻¹ * w y)).map u =
      (S.tilt hs).toMeasure.map S.Y := by
  have he : S.Z γ q = Real.exp a * ∫ y, w y ∂ρ := by
    change (∫ t, S.D q t ∂γ) = _
    simp_rw [hD]
    rw [integral_const_mul,← hm,integral_map hf.aemeasurable hw.aestronglyMeasurable]
  let W := fun y => (∫ z, w z ∂ρ)⁻¹ * w y
  have ht : (S.tilt hs).toMeasure = ScaleEvolution.tilt γ (W ∘ f) := by
    change γ.withDensity _ = _
    unfold ScaleEvolution.tilt
    refine withDensity_congr_ae (ae_of_all _ fun t => ?_)
    change ENNReal.ofReal (S.D q t / S.Z γ q) = ENNReal.ofReal (W (f t))
    rw [hD,he,mul_div_mul_left _ _ (Real.exp_pos a).ne']
    simp [W,div_eq_inv_mul]
  rw [ht,hY,← Measure.map_map hu hf,map_tilt hf (show Measurable W from measurable_const.mul hw),hm]

namespace Concrete
variable (D : Concrete I d q) (test : V →ₗ[ℝ] (I → ℝ))
    (v : Fin l → HeatTest V) (j : ℕ)

structure Match (γ : Measure Ω) (S : Sample Ω (Fin l → ℝ)) where
  f : Ω → I → ℝ
  meas : Measurable f
  law : γ.map f = D.M.low q
  norm : ∀ t, S.M t = D.heat.size q (f t)
  centered : ∀ t, S.V t = D.potential (f t) - D.potential 0
  smear : S.Y = D.readings test v j ∘ f

variable {P : Measure Wiener.Sample} [IsProbabilityMeasure P]
  (hP : IsBrownianReal Wiener.eval P)
  (rules : StochasticRules (I → ℝ) I (I → Wiener.Sample))

include hP rules in
theorem projected {S : Sample Ω (Fin l → ℝ)} (z : D.Match test v j γ S)
    (hs : 0 < S.Z γ q) :
    D.lowLaw.map (D.readings test v j) = (S.law hs).toMeasure := by
  let w := fun y => density q (D.heat.size q y) (D.potential y)
  have hw : Measurable w := by
    let B := Wiener.input hP D.M
    let G := D.setup B rules
    have he : w = G.raw := by
      ext y
      change _ = density q ‖D.heat.J q y‖ (D.potential y)
      rw [D.heat.norm_J (zero_lt_one.trans_le D.hq)]
    exact he.symm ▸ G.raw_cont.measurable
  have he (t) : S.D q t = Real.exp (D.potential 0) * w (z.f t) := by
    rw [Sample.D,z.norm,z.centered]
    unfold w density
    rw [neg_sub,sub_eq_add_neg,Real.exp_add]
    ring
  rw [Sample.law,ProbabilityMeasure.toMeasure_map]
  exact normalized hs z.meas (D.readings_meas test v j) hw z.law he z.smear

end Concrete

end Ordered.ScaleEvolution
end
