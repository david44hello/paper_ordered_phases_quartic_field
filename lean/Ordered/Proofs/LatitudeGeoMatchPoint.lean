-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoMatchChart

/-! The coordinates are one to one and continuous off the poles and the cuts. Lebesgue averages use the same null sets there. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal RealInnerProductSpace
namespace Ordered.Charts.Physical
open Profile.Annular.Data (polarArc polar_unit pole_exists)
open FiniteParts (Sphere3)

variable (P : Physical) {v : E} (a : Motion.Axes v)

/-- The open coordinate box. -/
def core : Set Coordinates := Ioo 0 P.period ×ˢ (Ioo 0 P.latLength ×ˢ Ioo 0 (2*π))

theorem core_open : IsOpen P.core := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

theorem core_clock {x : Coordinates} (hx : x ∈ P.core) : P.clock x = x.1 :=
  AxisCells.rep_eq ⟨hx.1.1.le,hx.1.2⟩

theorem core_direction {x : Coordinates} (hx : x ∈ P.core) : P.direction a x = P.bearing a x.2 := by
  rw [direction_eq,AxisCells.rep_eq ⟨hx.2.1.1.le,hx.2.1.2⟩,AxisCells.rep_eq ⟨hx.2.2.1.le,hx.2.2.2⟩]

lemma weighted_open (T : ℝ) (f : ℝ → ℝ) : ∀ᵐ t ∂AxisCells.weighted T f, t ∈ Ioo 0 T := by
  have hc : AxisCells.weighted T f ≪ volume :=
    Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hz : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem (μ := volume.withDensity _) measurableSet_Ico,hc.ae_le hz]
    with t ht hn
  exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hn),ht.2⟩

theorem core_ae (F : Factor P) : ∀ᵐ x ∂P.coordMeasure F, x ∈ P.core := by
  have h₁ := Measure.quasiMeasurePreserving_fst (μ := P.clockMeasure F)
    (ν := P.latMeasure.prod lonMeasure) |>.ae (weighted_open P.period F.volumeFactor)
  have h₂ := Measure.quasiMeasurePreserving_fst (μ := P.latMeasure) (ν := lonMeasure)
    |>.ae (weighted_open P.latLength P.meridianDensity)
  have h₃ := Measure.quasiMeasurePreserving_snd (μ := P.latMeasure) (ν := lonMeasure)
    |>.ae (weighted_open (2*π) fun _ => 1)
  have h₄ := Measure.quasiMeasurePreserving_snd (μ := P.clockMeasure F)
    (ν := P.latMeasure.prod lonMeasure) |>.ae (h₂.and h₃)
  filter_upwards [h₁,h₄] with x hx hy
  exact ⟨hx,hy⟩

theorem coord_density (F : Factor P) : P.coordMeasure F =
    (volume.restrict (Ico 0 P.period ×ˢ (Ico 0 P.latLength ×ˢ Ico 0 (2*π)))).withDensity
      (fun x => ENNReal.ofReal (F.volumeFactor x.1) *
        (ENNReal.ofReal (P.meridianDensity x.2.1) * ENNReal.ofReal 1)) := by
  have h₁ : Measurable (fun t => ENNReal.ofReal (F.volumeFactor t)) :=
    F.volume_continuous.measurable.ennreal_ofReal
  have h₂ : Measurable (fun t => ENNReal.ofReal (P.meridianDensity t)) :=
    P.meridian_cont.measurable.ennreal_ofReal
  have h₃ : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (P.meridianDensity q.1) *
      ENNReal.ofReal 1) := (h₂.comp measurable_fst).mul_const _
  unfold coordMeasure clockMeasure latMeasure lonMeasure AxisCells.weighted
  simp only [restrict_withDensity measurableSet_Ico]
  rw [prod_withDensity h₂ measurable_const,prod_withDensity h₁ h₃,Measure.prod_restrict,
    Measure.prod_restrict]
  rfl

/-- Integrability for the metric volume gives Lebesgue integrability on compact sets off the poles. -/
theorem local_integrable (F : Factor P) {g : Coordinates → ℝ} (hg : Integrable g (P.coordMeasure F))
    {U : Set Coordinates} (hU : IsCompact U) (hs : U ⊆ P.core) : IntegrableOn g U volume := by
  have hr := P.radius_pos
  have h₂ : Measurable (fun x : Coordinates => ENNReal.ofReal (F.volumeFactor x.1) *
      (ENNReal.ofReal (P.meridianDensity x.2.1) * ENNReal.ofReal 1)) := by
    have h := F.volume_continuous
    have h' := P.meridian_cont
    fun_prop
  rw [P.coord_density,integrable_withDensity_iff h₂ (ae_of_all _ fun x =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))] at hg
  let w := fun x : Coordinates => F.volumeFactor x.1 * P.meridianDensity x.2.1
  have hw : Continuous w :=
    (F.volume_continuous.comp continuous_fst).mul (P.meridian_cont.comp continuous_snd.fst)
  have hp (x) (hx : x ∈ U) : 0 < w x := by
    have hx := (hs hx).2.1
    refine mul_pos (pow_pos (F.positive _) 3) (mul_pos hr (sin_pos_of_pos_of_lt_pi
      (div_pos hx.1 hr) ((div_lt_iff₀ hr).mpr hx.2)))
  have hb : U ⊆ Ico 0 P.period ×ˢ (Ico 0 P.latLength ×ˢ Ico 0 (2*π)) :=
    hs.trans (prod_mono Ioo_subset_Ico_self (prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self))
  have hi := IntegrableOn.mono_set hg hb
  refine (hi.continuousOn_mul (hw.continuousOn.inv₀ fun x hx => (hp x hx).ne') hU).congr_fun
    (fun x hx => ?_) hU.measurableSet
  have hx' := hp x hx
  have hf : 0 < F.volumeFactor x.1 := pow_pos (F.positive _) 3
  dsimp only
  rw [ENNReal.ofReal_one,mul_one,← ENNReal.ofReal_mul hf.le,ENNReal.toReal_ofReal hx'.le,
    mul_comm (g x)]
  exact inv_mul_cancel_left₀ hx'.ne' _

theorem bearing_apply (q : ℝ × ℝ) : P.bearing a q =
    cos (q.1/P.R) • (pole_exists a).choose +
      sin (q.1/P.R) • (cos q.2 • a.w + sin q.2 • v) := by
  have h := (pole_exists a).choose_spec
  change a.rotation q.2 (cos (q.1/P.R) • (pole_exists a).choose + sin (q.1/P.R) • a.w) = _
  rw [map_add,map_smul,map_smul,a.rotation_fixed _ _ h.2.2 h.2.1,a.rotation_w]

theorem bearing_inj {q q' : ℝ × ℝ} (hq : q ∈ Ioo 0 P.latLength ×ˢ Ioo 0 (2*π))
    (hq' : q' ∈ Ioo 0 P.latLength ×ˢ Ioo 0 (2*π)) (h : P.bearing a q = P.bearing a q') :
    q = q' := by
  have hr := P.radius_pos
  obtain ⟨hz,hv,hw⟩ := (pole_exists a).choose_spec
  rw [P.bearing_apply a,P.bearing_apply a] at h
  have hpole : ⟪(pole_exists a).choose,(pole_exists a).choose⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,hz,one_pow]
  have hww : ⟪a.w,a.w⟫ = 1 := by rw [real_inner_self_eq_norm_sq,a.norm_w,one_pow]
  have hvv : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,a.norm_v,one_pow]
  have hwv : ⟪a.w,v⟫ = 0 := by rw [real_inner_comm]; exact a.orth
  have e₁ := congrArg (fun z => ⟪z,(pole_exists a).choose⟫) h
  have e₂ := congrArg (fun z => ⟪a.w,z⟫) h
  have e₃ := congrArg (fun z => ⟪v,z⟫) h
  simp only [inner_add_left,real_inner_smul_left,hpole,hw,hv,mul_zero,add_zero,mul_one] at e₁
  simp only [inner_add_right,real_inner_smul_right,hw,hww,hwv,mul_zero,add_zero,mul_one,
    zero_add] at e₂
  simp only [inner_add_right,real_inner_smul_right,hv,hvv,a.orth,mul_zero,mul_one,zero_add] at e₃
  have hs (s : ℝ) (h : s ∈ Ioo 0 P.latLength) : 0 < s/P.R ∧ s/P.R < π :=
    ⟨div_pos h.1 hr,(div_lt_iff₀ hr).mpr h.2⟩
  have hs₁ := hs _ hq.1
  have hs₂ := hs _ hq'.1
  have h₁ : q.1/P.R = q'.1/P.R :=
    injOn_cos ⟨hs₁.1.le,hs₁.2.le⟩ ⟨hs₂.1.le,hs₂.2.le⟩ e₁
  have hp := sin_pos_of_pos_of_lt_pi hs₂.1 hs₂.2
  rw [h₁] at e₂ e₃
  have h₂ := Real.Angle.cos_sin_inj (mul_left_cancel₀ hp.ne' e₂) (mul_left_cancel₀ hp.ne' e₃)
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h₂
  have hπ := pi_pos
  have hk₁ : (k:ℝ) < 1 := by nlinarith [hq.2.2,hq'.2.1]
  have hk₂ : (-1:ℝ) < k := by nlinarith [hq.2.1,hq'.2.2]
  have hk₃ : k = 0 := by
    have : k < 1 := by exact_mod_cast hk₁
    have : -1 < k := by exact_mod_cast hk₂
    omega
  rw [hk₃,Int.cast_zero,mul_zero] at hk
  exact Prod.ext ((div_left_inj₀ hr.ne').mp h₁) (sub_eq_zero.mp hk)

/-- Near an interior point the chart is continuous, and it leaves the pole of the kernel. -/
theorem lift_punctured {x : Coordinates} (hx : x ∈ P.core) :
    Tendsto (P.lift a) (𝓝[≠] x) (𝓝[≠] (P.lift a x)) := by
  have hn := P.core_open.mem_nhds hx
  refine tendsto_nhdsWithin_iff.mpr ⟨Tendsto.mono_left ?_ nhdsWithin_le_nhds,?_⟩
  · refine Tendsto.prodMk_nhds ?_ (tendsto_subtype_rng.mpr ?_)
    · refine Tendsto.congr' (f₁ := fun y : Coordinates => y.1) ?_ ?_
      · filter_upwards [hn] with y hy
        exact (P.core_clock hy).symm
      · rw [P.core_clock hx]
        exact continuous_fst.tendsto x
    · refine Tendsto.congr' (f₁ := fun y : Coordinates => P.R • P.bearing a y.2) ?_ ?_
      · filter_upwards [hn] with y hy
        rw [← P.core_direction a hy]
        rfl
      · change Tendsto _ _ (𝓝 (P.R • P.direction a x))
        rw [P.core_direction a hx]
        exact ((P.bearing_continuous a).comp continuous_snd).const_smul P.R |>.tendsto x
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with y hy hxy
    intro h
    have h₁ : P.clock y = P.clock x := congrArg Prod.fst h
    have h₂ : P.R • P.direction a y = P.R • P.direction a x :=
      congrArg (fun q => (q.2 : E)) h
    rw [P.core_clock hy,P.core_clock hx] at h₁
    have h₃ := smul_right_injective E P.radius_pos.ne' h₂
    rw [P.core_direction a hy,P.core_direction a hx] at h₃
    exact hxy (Prod.ext h₁ (P.bearing_inj a hy.2 hx.2 h₃))

/-- A limit at a point excluding the point itself determines the averages over balls. -/
theorem punctured_average {h : Coordinates → ℝ} (hm : Measurable h) {x : Coordinates} {L : ℝ}
    (hl : Tendsto h (𝓝[≠] x) (𝓝 L)) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), IntegrableOn h (Metric.ball x r)) ∧
    Tendsto (fun r => ⨍ y in Metric.ball x r, h y) (𝓝[>] 0) (𝓝 L) := by
  have hs : volume ({x} : Set Coordinates) = 0 := by
    rw [← Prod.mk.eta (p := x),← singleton_prod_singleton,Measure.volume_eq_prod,
      Measure.prod_prod,Real.volume_singleton,zero_mul]
  have key (ε : ℝ) (hε : 0 < ε) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      IntegrableOn h (Metric.ball x r) ∧
        (⨍ y in Metric.ball x r, h y) ∈ Metric.closedBall L ε := by
    have he := hl.eventually (Metric.closedBall_mem_nhds L hε)
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp he
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hx : ∀ᵐ y : Coordinates, y ≠ x := by simpa [ae_iff] using hs
    have ha : ∀ᵐ y ∂volume.restrict (Metric.ball x r), h y ∈ Metric.closedBall L ε := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,ae_restrict_of_ae hx]
        with y hy hn
      exact hb ⟨Metric.ball_subset_ball hr.2.le hy,hn⟩
    have hi : IntegrableOn h (Metric.ball x r) := by
      refine Measure.integrableOn_of_bounded (M := ‖L‖ + ε) measure_ball_lt_top.ne
        hm.aestronglyMeasurable (ha.mono fun y hy => ?_)
      have h₁ := norm_le_norm_add_norm_sub' (h y) L
      have h₂ : ‖h y - L‖ ≤ ε := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
      linarith
    exact ⟨hi,(convex_closedBall L ε).set_average_mem Metric.isClosed_closedBall
      (Metric.measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne ha hi⟩
  refine ⟨(key 1 one_pos).mono fun r hr => hr.1,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [key (ε/2) (by positivity)] with r hr
  exact (Metric.mem_closedBall.mp hr.2).trans_lt (by linarith)

end Ordered.Charts.Physical
end
