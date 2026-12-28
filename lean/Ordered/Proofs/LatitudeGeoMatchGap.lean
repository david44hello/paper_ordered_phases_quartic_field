-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoMatchCube
public import Ordered.Proofs.LatitudeGeoMatchPoint
public import Ordered.Proofs.LatitudeHeat

/-! The Euclidean kernel minus the transformed line kernel has a limit at every point of the zone. Rows of the ring limit and of the line kernel are integrable. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical
open FiniteParts (Sphere3 cylMeasure pFactor cylDist EKernel cylDiagFinitePart)
open FiniteParts.Flux (Cyl Resolution recenter)
open Curvature (yukawaG)

variable (P : Physical) {v : E} (a : Motion.Axes v) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)

include hT in
/-- The zone lies in the part of the first arc where the factor is exact. -/
theorem zone_arc {x : Coordinates} (hx : x ∈ P.zoneSet) :
    P.clock x ∈ Ioo ℓ (P.period/2-ℓ) ∧ P.profile (P.clock x) = exp (P.clock x/P.R) := by
  have hr := P.radius_pos
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hx
  have he : P.profile (P.clock x) = exp (P.clock x/P.R) := by
    rw [profile,min_eq_left (by linarith)]
  rw [he] at h₁ h₂
  have e₁ := (lt_log_iff_exp_lt (by norm_num)).mpr h₂
  have e₂ := (log_lt_iff_lt_exp (by norm_num)).mpr h₁
  have n₁ : log 5 < 10 * log (8/5) := by
    have h := log_lt_log (by norm_num) (show (5:ℝ) < (8/5)^10 by norm_num)
    rwa [log_pow] at h
  have n₂ : 10 * log 4 < 9 * log 5 := by
    have h := log_lt_log (by norm_num) (show (4:ℝ)^10 < 5^9 by norm_num)
    rwa [log_pow,log_pow] at h
  have e₃ : P.clock x < P.R * log 4 := by
    rw [div_lt_iff₀ hr] at e₁
    linarith
  have e₄ : P.R * log (8/5) < P.clock x := by
    rw [lt_div_iff₀ hr] at e₂
    linarith
  have e₅ := mul_lt_mul_of_pos_left n₁ hr
  have e₆ := mul_lt_mul_of_pos_left n₂ hr
  unfold period at hT ⊢
  exact ⟨⟨by linarith,by linarith⟩,he⟩

theorem factor_exact {t : ℝ} (ht : t ∈ Ioo ℓ (P.period/2-ℓ)) :
    (P.smoothFactor ℓ hℓ hT).f t = exp (t/P.R) := by
  rw [P.smooth_exact hℓ hT (Or.inl ht),profile,min_eq_left (by linarith [ht.2])]

theorem ring_pair (F : Factor P) (K : Resolution P.R) (x y : Coordinates) : P.ringPair a F K x y =
    K.C (P.lift a x) (P.lift a y) / √(F.f (P.clock x) * F.f (P.clock y)) := by
  rw [ringPair,image_eq,Int.cast_zero,zero_mul,add_zero]

/-- The quotient of the finite part of the cylinder and the dilation. -/
theorem gap_limit (K : Resolution P.R) (hB : P.B₁ = K.B) {x : Coordinates} (hx : x ∈ P.core)
    (hz : x ∈ P.zoneSet) :
    Tendsto (fun y => P.flatPair a x y - P.ringPair a (P.smoothFactor ℓ hℓ hT) K x y) (𝓝[≠] x)
      (𝓝 (P.B (P.profile (P.clock x)) / P.profile (P.clock x))) := by
  obtain ⟨hc,hpr⟩ := P.zone_arc hT hz
  rw [hpr]
  let c := P.lift a x
  let p := exp (P.clock x/P.R)
  have hp : 0 < p := exp_pos _
  have hd := FiniteParts.fp_main_diag_tendsto K.radius K.physical.green c.2 hp
  have hb : cylDiagFinitePart P.R K.physical.green c.2 p = P.B p := by
    have h₁ : cylDiagFinitePart P.R K.physical.green c.2 p =
        cylDiagFinitePart P.R K.physical.green c.2 1 + (1-p)/(4*π) := by
      simp only [cylDiagFinitePart,sub_self,zero_div,add_zero]
    rw [h₁,(FiniteParts.fp_main_basepoint_indep K.radius K.physical.green c.2 K.north 1).1,B,hB]
    rfl
  rw [hb] at hd
  have hrc : Tendsto (recenter c) (𝓝[≠] c) (𝓝[≠] ((0:ℝ),c.2)) := by
    have h₀ : recenter c c = (0,c.2) := Prod.ext (add_neg_cancel c.1) rfl
    refine tendsto_nhdsWithin_iff.mpr ⟨Tendsto.mono_left ?_ nhdsWithin_le_nhds,?_⟩
    · rw [← h₀]
      exact (show Continuous (fun q : Cyl P.R => (q.1 + -c.1,q.2)) by fun_prop).tendsto c
    · filter_upwards [self_mem_nhdsWithin] with q hq h
      exact hq ((recenter c).injective (h.trans h₀.symm))
  have hn := hd.comp (hrc.comp (P.lift_punctured a hx))
  have hg : Tendsto (fun y => p * √(pFactor P.R ((P.lift a y).1-c.1))) (𝓝[≠] x) (𝓝 p) := by
    have h₁ : Continuous (fun q : Cyl P.R => p * √(pFactor P.R (q.1-c.1))) := by
      unfold pFactor; fun_prop
    have h₂ := (h₁.tendsto c).comp ((P.lift_punctured a hx).mono_right nhdsWithin_le_nhds)
    simpa [pFactor,Function.comp_def] using h₂
  refine (hn.div hg hp.ne').congr' ?_
  have ho : {y : Coordinates | y ∈ P.core ∧ y.1 ∈ Ioo ℓ (P.period/2-ℓ)} ∈ 𝓝 x :=
    (P.core_open.inter (isOpen_Ioo.preimage continuous_fst)).mem_nhds
      ⟨hx,by rwa [mem_preimage,← P.core_clock hx]⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ho] with y hy
  have hy' : P.clock y ∈ Ioo ℓ (P.period/2-ℓ) := by rw [P.core_clock hy.1]; exact hy.2
  have hf : √((P.smoothFactor ℓ hℓ hT).f (P.clock x) * (P.smoothFactor ℓ hℓ hT).f (P.clock y)) =
      p * √(pFactor P.R ((P.lift a y).1-c.1)) := by
    rw [P.factor_exact hℓ hT hc,P.factor_exact hℓ hT hy']
    have he : exp (P.clock y/P.R) = p * pFactor P.R ((P.lift a y).1-c.1) := by
      rw [pFactor,← exp_add,← add_div]
      congr 2
      change P.clock y = P.clock x + (P.clock y - P.clock x)
      ring
    rw [he,← mul_assoc,sqrt_mul (by positivity),sqrt_mul_self hp.le]
  have he : P.flatPair a x y = EKernel P.R p ((P.lift a y).1-c.1) (c.2:E) ((P.lift a y).2:E) /
      (p * √(pFactor P.R ((P.lift a y).1-c.1))) := by
    rw [flatPair,P.place_ray a (by linarith [hc.2]),P.place_ray a (by linarith [hy'.2]),P.ray_dist,
      P.kernel_dilated]
    exact green_rescale _ _ _
  rw [he,P.ring_pair,hf,← sub_div]
  have hk : K.physical.green.kernel (0,c.2) (recenter c (P.lift a y)) = K.C c (P.lift a y) :=
    (K.stationary c _).symm
  have ht : (recenter c (P.lift a y)).1 = (P.lift a y).1 - c.1 := (sub_eq_add_neg _ _).symm
  change (EKernel P.R p (recenter c (P.lift a y)).1 (c.2:E) ((P.lift a y).2:E) -
    K.physical.green.kernel (0,c.2) (recenter c (P.lift a y))) / _ = _
  rw [hk,ht]

theorem lift_meas : Measurable (P.lift a) :=
  ((AxisCells.rep_measurable _).comp measurable_fst).prodMk ((P.compass_meas a).comp measurable_snd)

theorem flat_meas (x : Coordinates) : Measurable (P.flatPair a x) :=
  yukawa_meas.comp (measurable_const.sub (P.place_measurable a)).norm

theorem ring_meas (F : Factor P) (K : Resolution P.R) (x : Coordinates) :
    Measurable (P.ringPair a F K x) := by
  have h : P.ringPair a F K x = fun y => K.C (P.lift a x) (P.lift a y) /
      √(F.f (P.clock x) * F.f (P.clock y)) := funext (P.ring_pair a F K x)
  rw [h]
  have hf : Measurable F.f := (F.continuous.pow 2).measurable
  have hc : Measurable P.clock := (AxisCells.rep_measurable _).comp measurable_fst
  exact ((K.meas _).comp (P.lift_meas a)).div ((hf.comp hc).const_mul _).sqrt

theorem ring_integrable (K : Resolution P.R) (x : Coordinates) :
    Integrable (P.ringPair a (P.smoothFactor ℓ hℓ hT) K x)
      (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) := by
  let F := P.smoothFactor ℓ hℓ hT
  have hf : Measurable (fun q : Cyl P.R => F.f q.1 ^ 3) :=
    F.volume_continuous.measurable.comp measurable_fst
  have h := P.lift_preserving a F
  have hk : Integrable (K.C (P.lift a x))
      (((cylMeasure P.R).restrict P.box).withDensity (fun q => ENNReal.ofReal (F.f q.1 ^ 3))) := by
    rw [integrable_withDensity_iff hf.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine ((K.integrable (P.lift a x)).integrableOn.norm.mul_const ((25:ℝ)^3)).mono'
      ((K.meas _).mul hf.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    have hb := P.volume_bounds hℓ hT q.1
    have hp := pow_pos (F.positive q.1) 3
    rw [norm_mul,ENNReal.toReal_ofReal hp.le,Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left hb.2 (norm_nonneg _)
  refine (h.integrable_comp_of_integrable hk).norm.mono'
    (P.ring_meas a F K x).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [P.ring_pair,norm_div]
  refine div_le_self (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (sqrt_nonneg _),one_le_sqrt]
  exact one_le_mul_of_one_le_of_one_le (P.smooth_bounds hℓ hT _).1 (P.smooth_bounds hℓ hT _).1

/-- The limit of the ring resolvents is square integrable, so almost all its rows are integrable. -/
theorem resolvent_rows (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S) :
    ∀ᵐ x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT),
      Integrable (fun y => P.resolvent S (x,y)) (P.coordMeasure (P.smoothFactor ℓ hℓ hT)) := by
  have h₁ : Tendsto (fun r : ℕ => r+1) atTop atTop := tendsto_add_atTop_nat 1
  have h₂ : Tendsto (fun r : ℕ => r+2) atTop atTop := tendsto_add_atTop_nat 2
  have h := (P.physical_rows hℓ hT (n := fun r => r+2) (m := fun r => r+1) (N := fun r => r+1)
    (fun r => by omega) h₁ S.kernel S.half
    (hS _ _ _ (fun r => by omega) h₂ h₁ h₁) S.measurable).1.limit
  exact (h.integrable (by norm_num)).prod_right_ae

end Ordered.Charts.Physical
end
