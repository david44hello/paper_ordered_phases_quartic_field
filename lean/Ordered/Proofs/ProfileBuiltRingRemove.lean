-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltRingEven

/-! The rows of the line kernel outside the exclusion as integrals over one period. The base point is moved by an exchange, and the reflection of the time at the base point removes the odd part. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open FiniteParts FiniteParts.Flux Charts

section Line
variable {R : ℝ} (K : Resolution R)

/-- The kernel outside the exclusion around p. -/
def srCut (p : Cyl R) (η : ℝ) (j : ℕ) (b : Cyl R) : ℝ :=
  if η < chord p b then K.C p b^(j+2) else 0

theorem sr_cut_meas (p : Cyl R) (η : ℝ) (j : ℕ) : Measurable (srCut K p η j) :=
  Measurable.ite (measurableSet_lt measurable_const (chord_at p)) ((K.meas p).pow_const _) measurable_const

theorem sr_cut_nonneg (p : Cyl R) (η : ℝ) (j : ℕ) (b : Cyl R) : 0 ≤ srCut K p η j b := by
  unfold srCut
  split_ifs
  · exact pow_nonneg (K.positive _ _) _
  · exact le_rfl

theorem sr_cut_exchange (p q b : Cyl R) (η : ℝ) (j : ℕ) :
    srCut K q η j (exchange p q b) = srCut K p η j b := by
  have h1 : chord q (exchange p q b) = chord p b := by
    have h := exchange_distance p q p b
    rwa [exchange_p] at h
  have h2 : K.C q (exchange p q b) = K.C p b := by
    have h := K.physical.exchange_green p q p b
    rwa [exchange_p] at h
  unfold srCut
  rw [h1,h2]

theorem sr_cut_int (p : Cyl R) {η : ℝ} (hη : 0 < η) (j : ℕ) : Integrable (srCut K p η j) (cylMeasure R) := by
  have hm : MeasurableSet {b | η < chord K.base b} := measurableSet_lt measurable_const (chord_at K.base)
  have h : Integrable (srCut K K.base η j) (cylMeasure R) := by
    refine ((integrable_indicator_iff hm).mpr (scalar_powers K hη j)).congr (ae_of_all _ fun b => ?_)
    by_cases hb : η < chord K.base b <;> simp [srCut,indicator,hb]
  have he := (exchange_preserves K.physical.pos p K.base).integrable_comp_of_integrable h
  exact he.congr (ae_of_all _ fun b => sr_cut_exchange K p K.base b η j)

/-- The rows do not depend on the base point. -/
theorem sr_cut_base (p : Cyl R) (η : ℝ) (j : ℕ) :
    (∫ b, srCut K p η j b ∂cylMeasure R) = ∫ b in {b | η < chord K.base b}, K.C K.base b^(j+2) ∂cylMeasure R := by
  have hm : MeasurableSet {b | η < chord K.base b} := measurableSet_lt measurable_const (chord_at K.base)
  rw [← integral_indicator hm,
    ← (exchange_preserves K.physical.pos p K.base).integral_comp' (g := {b | η < chord K.base b}.indicator _)]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  dsimp only
  rw [← sr_cut_exchange K p K.base b η j]
  by_cases hb : η < chord K.base (exchange p K.base b) <;> simp [srCut,indicator,hb]

/-- An odd function of the time difference has no row. -/
theorem sr_cut_odd (p : Cyl R) (η : ℝ) (j : ℕ) (φ : ℝ → ℝ) :
    (∫ b, srCut K p η j b * (φ b.1 - φ (2*p.1-b.1)) ∂cylMeasure R) = 0 := by
  have h := (exchange_preserves K.physical.pos p p).integral_comp'
    (g := fun b => srCut K p η j b * (φ b.1 - φ (2*p.1-b.1)))
  have he : (∫ b, srCut K p η j (exchange p p b) *
      (φ (exchange p p b).1 - φ (2*p.1-(exchange p p b).1)) ∂cylMeasure R) =
      -∫ b, srCut K p η j b * (φ b.1 - φ (2*p.1-b.1)) ∂cylMeasure R := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    dsimp only
    rw [sr_cut_exchange]
    change _ * (φ (p.1+p.1-b.1) - φ (2*p.1-(p.1+p.1-b.1))) = _
    rw [show p.1+p.1-b.1 = 2*p.1-b.1 by ring,show 2*p.1-(2*p.1-b.1) = b.1 by ring]
    ring
  rw [he] at h
  linarith

omit K in
theorem sr_chord_time (hR : 0 < R) (p b : Cyl R) : |b.1-p.1| ≤ chord p b := by
  unfold chord cylDist cylDistSq
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have h : |(b.1-p.1)/(2*R)| ≤ |sinh ((b.1-p.1)/(2*R))| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have h2 := sq_le_sq.mpr h
  have h3 : (b.1-p.1)^2 = 4*R^2*((b.1-p.1)/(2*R))^2 := by
    field_simp
    ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4*R^2)
  nlinarith [sq_nonneg ‖(p.2:E3) - (b.2:E3)‖,sq_nonneg ‖(b.2:E3) - (p.2:E3)‖]

end Line

section Period
variable (P : Charts.Physical) {v : E} (e : Motion.Axes v) (K : Resolution P.R) (x : Coordinates)

/-- The distance of the time of x to the ends of the period. -/
def srRoom : ℝ := min (P.clock x) (P.period-P.clock x)
/-- A bound of all images except the one in the same period. -/
def srBound : ℝ := max (48/srRoom P x^3 * Resolution.total P.R) P.farBound

variable {x} (hx : P.clock x ∈ Ioo 0 P.period)
include hx

theorem sr_room_pos : 0 < srRoom P x := lt_min hx.1 (sub_pos.mpr hx.2)

theorem sr_time_far {t : ℝ} (ht : t ∈ Ico 0 P.period) {m : ℤ} (hm : m ≠ 0) :
    srRoom P x ≤ |t + m*P.period - P.clock x| := by
  have hT := P.period_pos
  rcases lt_or_gt_of_ne hm with h | h
  · have h1 : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have h2 := mul_le_mul_of_nonneg_right h1 hT.le
    have h3 := min_le_left (P.clock x) (P.period-P.clock x)
    unfold srRoom
    linarith [ht.2]
  · have h1 : (1:ℝ) ≤ m := by exact_mod_cast h
    refine le_trans ?_ (le_abs_self _)
    have h2 := mul_le_mul_of_nonneg_right h1 hT.le
    have h3 := min_le_right (P.clock x) (P.period-P.clock x)
    unfold srRoom
    linarith [ht.1]

theorem sr_bound_nonneg : 0 ≤ srBound P x := P.farBound_nonneg.trans (le_max_right _ _)

theorem sr_image_far {t : ℝ} (ht : t ∈ Ico 0 P.period) (ω : Sphere3 P.R) {m : ℤ} (hm : m ≠ 0) :
    K.C (P.lift e x) (t+m*P.period,ω) ≤ srBound P x * (1/(m:ℝ)^2) := by
  have h0 := sr_room_pos P hx
  have ht' := P.total_nonneg
  by_cases h1 : 2 ≤ |m|
  · have hd : |(m:ℝ)| * P.period/2 ≤ |t + m*P.period - P.clock x| := by
      have hT := P.period_pos
      have hm' : (2:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast h1
      have h2 : |(m:ℝ)*P.period| = |(m:ℝ)| * P.period := by rw [abs_mul,abs_of_pos hT]
      have h3 : |(m:ℝ)*P.period| ≤ |t + m*P.period - P.clock x| + |P.clock x - t| := by
        have h := abs_add_le (t + m*P.period - P.clock x) (P.clock x - t)
        rwa [show t + m*P.period - P.clock x + (P.clock x - t) = m*P.period by ring] at h
      have h4 : |P.clock x - t| ≤ P.period := abs_le.mpr ⟨by linarith [hx.1,ht.2],by linarith [hx.2,ht.1]⟩
      nlinarith
    have hm' : (2:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast h1
    have hT := P.period_pos
    have hpos : 0 < |(m:ℝ)| * P.period/2 := by positivity
    have hne : t+m*P.period ≠ (P.lift e x).1 := by
      intro h
      have h4 : t+m*P.period = P.clock x := h
      rw [h4,sub_self,abs_zero] at hd
      linarith
    refine (K.resolvent_far (P.lift e x) hne ω).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    change 48/|t + m*P.period - P.clock x|^3 * _ ≤ _
    have h4 : 48/|t + m*P.period - P.clock x|^3 ≤ 48*8/P.period^3*(1/(m:ℝ)^2) := by
      have h5 := pow_le_pow_left₀ hpos.le hd 3
      have h6 : (m:ℝ)^2 ≤ |(m:ℝ)|^3 := by
        rw [← sq_abs]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      have h7 : 0 < (m:ℝ)^2 := by rw [← sq_abs]; positivity
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) h5).trans ?_
      rw [div_mul_div_comm,mul_one]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 48*P.period^3 by positivity)
      nlinarith
    unfold Charts.Physical.farBound
    calc
      _ ≤ (48*8/P.period^3*(1/(m:ℝ)^2)) * Resolution.total P.R := mul_le_mul_of_nonneg_right h4 ht'
      _ = _ := by ring
  · have h2 : |m| = 1 := by have := Int.one_le_abs hm; omega
    have h3 : (m:ℝ)^2 = 1 := by
      have : (|m|:ℝ) = 1 := by exact_mod_cast h2
      rw [← sq_abs,this,one_pow]
    rw [h3,div_one,mul_one]
    have hr := sr_time_far P hx ht hm
    have hne : t+m*P.period ≠ (P.lift e x).1 := by
      intro h
      have h4 : t+m*P.period = P.clock x := h
      rw [h4,sub_self,abs_zero] at hr
      linarith
    refine (K.resolvent_far (P.lift e x) hne ω).trans (le_trans ?_ (le_max_left _ _))
    refine mul_le_mul_of_nonneg_right ?_ ht'
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos h0 3) (pow_le_pow_left₀ h0.le hr 3)

/-- The images outside the exclusion at the point y. -/
def srOut (x : Coordinates) (η : ℝ) (j : ℕ) (y : Coordinates) : ℝ :=
  (∑' m : ℤ, P.image e K m x y^(j+2)) -
    if η < chord (P.lift e x) (P.lift e y) then 0 else P.image e K 0 x y^(j+2)

/-- A row outside the exclusion as an integral over one period. -/
theorem sr_rows {η : ℝ} (h0 : 0 < η) (h1 : η < srRoom P x) (j : ℕ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {M : ℝ} (hM : ∀ s, |ψ s| ≤ M) (hp : Function.Periodic ψ P.period) :
    let F := factor P
    Integrable (fun y => srOut P e K x η j y * ψ (P.clock y)/F.f (P.clock y)^3) (P.coordMeasure F) ∧
    (∫ y, srOut P e K x η j y * ψ (P.clock y)/F.f (P.clock y)^3 ∂P.coordMeasure F) =
      ∫ b, srCut K (P.lift e x) η j b * ψ b.1 ∂cylMeasure P.R := by
  intro F
  let p := P.lift e x
  have hT := P.period_pos
  have hR := P.radius_pos
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let g := fun b : Cyl P.R => srCut K p η j b * ψ b.1
  have hgm : Measurable g := (sr_cut_meas K p η j).mul (hψ.comp measurable_fst)
  have hgb (b) : ‖g b‖ ≤ M * srCut K p η j b := by
    rw [norm_mul,Real.norm_of_nonneg (sr_cut_nonneg K p η j b),Real.norm_eq_abs,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (sr_cut_nonneg K p η j b)
  have hg : Integrable g (cylMeasure P.R) :=
    ((sr_cut_int K p h0 j).const_mul M).mono' hgm.aestronglyMeasurable (ae_of_all _ hgb)
  let q' := fun (m : ℤ) (q : Cyl P.R) => ((q.1+m*P.period,q.2) : Cyl P.R)
  let β := fun m : ℤ => (srBound P x * (1/(m:ℝ)^2))^(j+2)
  have hB := sr_bound_nonneg P hx
  have hβ : Summable β := RingModes.Model.sr_power (fun m => by positivity)
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left _) (j+1)
  have hβ0 (m) : 0 ≤ β m := by positivity
  have hfar (q : Cyl P.R) (hq : q.1 ∈ Ico 0 P.period) {m : ℤ} (hm : m ≠ 0) :
      srCut K p η j (q' m q) = K.C p (q' m q)^(j+2) ∧ srCut K p η j (q' m q) ≤ β m := by
    have hc : η < chord p (q' m q) :=
      (h1.trans_le (sr_time_far P hx hq hm)).trans_le (sr_chord_time hR p (q' m q))
    have he : srCut K p η j (q' m q) = K.C p (q' m q)^(j+2) := ite_eq_left hc
    exact ⟨he,he.trans_le (pow_le_pow_left₀ (K.positive _ _) (sr_image_far P e K hx hq q.2 hm) _)⟩
  have hz (q : Cyl P.R) : q' 0 q = q := by simp [q']
  let γ := fun (q : Cyl P.R) (m : ℤ) => M*((if m = 0 then srCut K p η j q else 0) + β m)
  have hγ (q) : HasSum (γ q) (M*(srCut K p η j q + ∑' m, β m)) :=
    ((hasSum_ite_eq 0 _).add hβ.hasSum).mul_left M
  have hb (q : Cyl P.R) (hq : q.1 ∈ Ico 0 P.period) (m : ℤ) : ‖g (q' m q)‖ ≤ γ q m := by
    refine (hgb _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    by_cases hm : m = 0
    · subst hm
      rw [hz,ite_eq_left rfl]
      exact le_add_of_nonneg_right (hβ0 0)
    · rw [ite_eq_right hm,zero_add]
      exact (hfar q hq hm).2
  let H := fun q => ∑' m : ℤ, g (q' m q)
  have hs (q : Cyl P.R) (hq : q.1 ∈ Ico 0 P.period) : Summable (fun m => g (q' m q)) :=
    Summable.of_norm_bounded (hγ q).summable (hb q hq)
  have hmem : ∀ᵐ q ∂(cylMeasure P.R).restrict P.box, q.1 ∈ Ico 0 P.period := by
    filter_upwards [ae_restrict_mem P.box_meas] with q hq
    exact hq.1
  have hbox : (cylMeasure P.R).restrict P.box = (volume.restrict (Ico 0 P.period)).prod (sphereMeasure P.R) := by
    unfold cylMeasure Charts.Physical.box
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hfin : IsFiniteMeasure ((cylMeasure P.R).restrict P.box) := by
    rw [hbox]
    infer_instance
  have hH : IntegrableOn H P.box (cylMeasure P.R) := by
    refine Integrable.mono' (g := fun q => M*(srCut K p η j q + ∑' m, β m)) ?_ ?_ ?_
    · exact (((sr_cut_int K p h0 j).restrict).add (integrable_const _)).const_mul M
    · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℤ))
        (f := fun s q => ∑ m ∈ s, g (q' m q)) (fun s => ?_) ?_
      · refine (Finset.measurable_fun_sum s fun m _ => hgm.comp ?_).aestronglyMeasurable
        exact (measurable_fst.add_const _).prodMk measurable_snd
      · filter_upwards [hmem] with q hq
        exact (hs q hq).hasSum
    · filter_upwards [hmem] with q hq
      exact tsum_of_norm_bounded (hγ q) (hb q hq)
  have hpt (y : Coordinates) : H (P.lift e y) = srOut P e K x η j y * ψ (P.clock y) := by
    have hy : (P.lift e y).1 ∈ Ico 0 P.period := P.clock_mem y
    have hsi : Summable (fun m : ℤ => P.image e K m x y^(j+2)) :=
      RingModes.Model.sr_power (fun m => K.positive _ _) (P.image_summable e K x y) (j+1)
    let c := if η < chord (P.lift e x) (P.lift e y) then 0 else P.image e K 0 x y^(j+2)
    have hterm (m : ℤ) : g (q' m (P.lift e y)) =
        (P.image e K m x y^(j+2) - if m = 0 then c else 0) * ψ (P.clock y) := by
      have hψ' : ψ (q' m (P.lift e y)).1 = ψ (P.clock y) := hp.int_mul m _
      change srCut K p η j (q' m (P.lift e y)) * _ = _
      rw [hψ']
      refine congrArg (· * ψ (P.clock y)) ?_
      by_cases hm : m = 0
      · subst hm
        have h3 : P.image e K 0 x y = K.C p (P.lift e y) := by
          change K.C p (q' 0 (P.lift e y)) = _
          rw [hz]
        rw [hz,ite_eq_left rfl]
        unfold c srCut
        rw [h3]
        by_cases hc : η < chord p (P.lift e y)
        · rw [ite_eq_left hc,ite_eq_left hc,sub_zero]
        · rw [ite_eq_right hc,ite_eq_right hc,sub_self]
      · rw [ite_eq_right hm,sub_zero]
        exact (hfar _ hy hm).1
    change ∑' m : ℤ, g (q' m (P.lift e y)) = _
    simp only [hterm]
    rw [tsum_mul_right,hsi.tsum_sub (hasSum_ite_eq 0 c).summable,tsum_ite_eq]
    rfl
  have hi := P.lift_integral e F hH
  simp only [hpt] at hi
  have hu := Charts.Physical.unfold_tsum hT hg
  have hfm : Measurable (fun q : Cyl P.R => ENNReal.ofReal (F.f q.1^3)) :=
    (((F.continuous.pow 2).measurable.comp measurable_fst).pow_const 3).ennreal_ofReal
  refine ⟨?_,hi.trans ?_⟩
  · have h2 : Integrable (fun q : Cyl P.R => H q/F.f q.1^3)
        (((cylMeasure P.R).restrict P.box).withDensity (fun q => ENNReal.ofReal (F.f q.1^3))) := by
      rw [integrable_withDensity_iff_integrable_smul' hfm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine hH.congr (ae_of_all _ fun q => ?_)
      have h3 := pow_pos (F.positive q.1) 3
      dsimp only
      rw [ENNReal.toReal_ofReal h3.le,smul_eq_mul,mul_div_cancel₀ _ h3.ne']
    have h4 := (P.lift_preserving e F).integrable_comp_of_integrable h2
    refine h4.congr (ae_of_all _ fun y => ?_)
    change H (P.lift e y)/_ = _
    rw [hpt]
    rfl
  · rw [hbox]
    exact hu

/-- Inside the exclusion only the images of other periods are left. -/
theorem sr_out_bound (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ η y, ¬ η < chord (P.lift e x) (P.lift e y) →
    |srOut P e K x η j y| ≤ B := by
  let β := fun m : ℤ => (srBound P x * (1/(m:ℝ)^2))^(j+2)
  have hB := sr_bound_nonneg P hx
  have hβ : Summable β := RingModes.Model.sr_power (fun m => by positivity)
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left _) (j+1)
  have hβ0 (m) : 0 ≤ β m := by positivity
  refine ⟨∑' m, β m,tsum_nonneg hβ0,fun η y hy => ?_⟩
  have hsi : Summable (fun m : ℤ => P.image e K m x y^(j+2)) :=
    RingModes.Model.sr_power (fun m => K.positive _ _) (P.image_summable e K x y) (j+1)
  unfold srOut
  rw [ite_eq_right hy,hsi.tsum_eq_add_tsum_ite 0,add_sub_cancel_left]
  have h0 (m : ℤ) : 0 ≤ if m = 0 then 0 else P.image e K m x y^(j+2) := by
    split_ifs
    · exact le_rfl
    · exact pow_nonneg (K.positive _ _) _
  have h1 (m : ℤ) : (if m = 0 then 0 else P.image e K m x y^(j+2)) ≤ β m := by
    split_ifs with hm
    · exact hβ0 m
    · exact pow_le_pow_left₀ (K.positive _ _) (sr_image_far P e K hx (P.clock_mem y) _ hm) _
  rw [abs_of_nonneg (tsum_nonneg h0)]
  exact (Summable.of_nonneg_of_le h0 h1 hβ).tsum_le_tsum h1 hβ

omit hx in
theorem sr_clock_ne (t : ℝ) : ∀ᵐ y ∂P.coordMeasure (factor P), P.clock y ≠ t := by
  refine (P.coord_absolute (factor P)).ae_le ?_
  have h : ∀ᵐ s ∂volume.restrict (Ico 0 P.period), s ≠ t :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))
  have h2 : ∀ᵐ y : Coordinates ∂P.boxMeasure, y.1 ≠ t := Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [h2,P.box_clock] with y hy hc
  rwa [hc]

variable (S : P.HeatFamily (factor P))

/-- The removal of the exclusion for the fourth row. -/
theorem sr_remove
    (hi : Integrable (fun y => P.srLimit width_pos (width_small P) e K S (x,y)) (P.coordMeasure (factor P))) :
    Tendsto (fun η => common4 P e S η x - line4 K η/(factor P).f (P.clock x) -
      4*P.ringValue e K width_pos (width_small P) S x*line3 K η) (𝓝[>] 0)
      (𝓝 (∫ y, P.srLimit width_pos (width_small P) e K S (x,y) ∂P.coordMeasure (factor P))) := by
  let F := factor P
  let ν := P.coordMeasure F
  let f := F.f (P.clock x)
  let d := P.ringValue e K width_pos (width_small P) S x
  let L := fun y => P.srLimit width_pos (width_small P) e K S (x,y)
  let ψ := fun s => F.f s - F.f (2*P.clock x - s)
  have hcF : Continuous F.f := F.continuous.pow 2
  have hf1 (s) : 1 ≤ F.f s ∧ F.f s ≤ 25 := P.smooth_bounds width_pos (width_small P) s
  have hfp (s) : 0 < F.f s := F.positive s
  have hψm : Measurable ψ := (hcF.sub (hcF.comp (continuous_const.sub continuous_id))).measurable
  have hψb (s) : |ψ s| ≤ 25 := by
    have h1 := hf1 s
    have h2 := hf1 (2*P.clock x - s)
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  have hper : Function.Periodic F.f P.period := fun t => by
    unfold Factor.f
    rw [F.periodic t]
  have hψp : Function.Periodic ψ P.period := fun s => by
    change F.f (s+P.period) - F.f (2*P.clock x - (s+P.period)) = _
    rw [hper,show 2*P.clock x - (s+P.period) = 2*P.clock x - s - P.period by ring,hper.sub_eq]
  let b := fun η y => srOut P e K x η 2 y * (1:ℝ)/F.f (P.clock y)^3
  let c := fun η y => srOut P e K x η 1 y * (1:ℝ)/F.f (P.clock y)^3
  let o := fun η y => srOut P e K x η 2 y * ψ (P.clock y)/F.f (P.clock y)^3
  let E := fun η y => b η y/f + 4*d*c η y + o η y/(2*f^2)
  let A := fun η => {y : Coordinates | η < chord (P.lift e x) (P.lift e y)}
  have hA (η) : MeasurableSet (A η) :=
    measurableSet_lt measurable_const ((chord_at _).comp (P.lift_meas e))
  have hroom := sr_room_pos P hx
  have rows {η : ℝ} (h0 : 0 < η) (h1 : η < srRoom P x) :
      Integrable (E η) ν ∧ (∫ y, E η y ∂ν) = line4 K η/f + 4*d*line3 K η := by
    have r4 := sr_rows P e K hx h0 h1 2 (ψ := fun _ => 1) measurable_const (M := 1) (fun _ => by simp) (fun _ => rfl)
    have r3 := sr_rows P e K hx h0 h1 1 (ψ := fun _ => 1) measurable_const (M := 1) (fun _ => by simp) (fun _ => rfl)
    have ro := sr_rows P e K hx h0 h1 2 hψm hψb hψp
    have e4 : (∫ y, b η y ∂ν) = line4 K η := by
      refine r4.2.trans ?_
      simp only [mul_one]
      exact sr_cut_base K _ η 2
    have e3 : (∫ y, c η y ∂ν) = line3 K η := by
      refine r3.2.trans ?_
      simp only [mul_one]
      exact sr_cut_base K _ η 1
    have eo : (∫ y, o η y ∂ν) = 0 := ro.2.trans (sr_cut_odd K (P.lift e x) η 2 F.f)
    have i4 : Integrable (b η) ν := r4.1
    have i3 : Integrable (c η) ν := r3.1
    have io : Integrable (o η) ν := ro.1
    have t1 : Integrable (fun y => b η y/f) ν := i4.div_const _
    have t2 : Integrable (fun y => 4*d*c η y) ν := i3.const_mul _
    have t3 : Integrable (fun y => b η y/f + 4*d*c η y) ν := t1.add t2
    have t4 : Integrable (fun y => o η y/(2*f^2)) ν := io.div_const _
    refine ⟨t3.add t4,?_⟩
    change (∫ y, (b η y/f + 4*d*c η y) + o η y/(2*f^2) ∂ν) = _
    rw [integral_add t3 t4,integral_add t1 t2,integral_div,integral_div,integral_const_mul,e4,e3,eo,
      zero_div,add_zero]
  obtain ⟨B₂,hB₂,hb₂⟩ := sr_out_bound P e K hx 2
  obtain ⟨B₁,hB₁,hb₁⟩ := sr_out_bound P e K hx 1
  let C := B₂ + 4*|d| * B₁ + B₂*25
  have hE {η : ℝ} {y : Coordinates} (hy : y ∉ A η) : |E η y| ≤ C := by
    have g1 (s) : 1 ≤ F.f s ^ 3 := one_le_pow₀ (hf1 s).1
    have hdiv {u v w : ℝ} (hu : |u| ≤ v) (hw : 1 ≤ w) : |u/w| ≤ v := by
      rw [abs_div,abs_of_pos (zero_lt_one.trans_le hw)]
      exact (div_le_self (abs_nonneg _) hw).trans hu
    have k2 := hb₂ η y hy
    have k1 := hb₁ η y hy
    have q1 : |b η y/f| ≤ B₂ := hdiv (hdiv (by rwa [mul_one]) (g1 _)) (hf1 _).1
    have q2 : |c η y| ≤ B₁ := hdiv (by rwa [mul_one]) (g1 _)
    have q3 : |o η y/(2*f^2)| ≤ B₂*25 := by
      refine hdiv (hdiv ?_ (g1 _)) ?_
      · rw [abs_mul]
        exact mul_le_mul k2 (hψb _) (abs_nonneg _) hB₂
      · have : 1 ≤ f^2 := one_le_pow₀ (hf1 _).1
        linarith
    have q4 : |4*d*c η y| ≤ 4*|d| * B₁ := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left q2 (by positivity)
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add q1 q4)) q3)
  let Λ := fun η => (A η).indicator L + (A η)ᶜ.indicator (fun y => -E η y)
  have hΛb (η) (y) : ‖Λ η y‖ ≤ |L y| + C := by
    have hC : 0 ≤ C := by positivity
    change |(A η).indicator L y + (A η)ᶜ.indicator (fun y => -E η y) y| ≤ _
    by_cases hy : y ∈ A η
    · rw [indicator_of_mem hy,indicator_of_notMem (by simpa using hy),add_zero]
      linarith
    · rw [indicator_of_notMem hy,indicator_of_mem (by simpa using hy),zero_add,abs_neg]
      linarith [hE hy,abs_nonneg (L y)]
  have hdom : Integrable (fun y => |L y| + C) ν := hi.abs.add (integrable_const _)
  have hΛm {η : ℝ} (h0 : 0 < η) (h1 : η < srRoom P x) : AEStronglyMeasurable (Λ η) ν :=
    (hi.aestronglyMeasurable.indicator (hA η)).add ((rows h0 h1).1.aestronglyMeasurable.neg.indicator (hA η).compl)
  have hval {η : ℝ} (h0 : 0 < η) (h1 : η < srRoom P x) : (∫ y, Λ η y ∂ν) =
      common4 P e S η x - line4 K η/f - 4*d*line3 K η := by
    have hΛi : Integrable (Λ η) ν := hdom.mono' (hΛm h0 h1) (ae_of_all _ (hΛb η))
    have hpt (y) : (A η).indicator (fun y => P.resolvent S (x,y)^4) y = Λ η y + E η y := by
      change _ = (A η).indicator L y + (A η)ᶜ.indicator (fun y => -E η y) y + _
      by_cases hy : y ∈ A η
      · have hy' : η < chord (P.lift e x) (P.lift e y) := hy
        have s4 : srOut P e K x η 2 y = ∑' m : ℤ, P.image e K m x y^4 := by
          unfold srOut; rw [ite_eq_left hy',sub_zero]
        have s3 : srOut P e K x η 1 y = ∑' m : ℤ, P.image e K m x y^3 := by
          unfold srOut; rw [ite_eq_left hy',sub_zero]
        rw [indicator_of_mem hy,indicator_of_mem hy,indicator_of_notMem (by simpa using hy),add_zero]
        have k1 := (hfp (P.clock x)).ne'
        have k2 := (hfp (P.clock y)).ne'
        change P.resolvent S (x,y)^4 = (P.resolvent S (x,y)^4 - (∑' m : ℤ, P.image e K m x y^4)/
            (F.f (P.clock x)^2*F.f (P.clock y)^2) - 4*d*((∑' m : ℤ, P.image e K m x y^3)/F.f (P.clock y)^3) +
            (∑' m : ℤ, P.image e K m x y^4)*(F.f (P.clock y) + F.f (2*P.clock x-P.clock y) - 2*F.f (P.clock x))/
            (2*F.f (P.clock x)^2*F.f (P.clock y)^3)) +
          (srOut P e K x η 2 y*1/F.f (P.clock y)^3/F.f (P.clock x) +
            4*d*(srOut P e K x η 1 y*1/F.f (P.clock y)^3) +
            srOut P e K x η 2 y*(F.f (P.clock y) - F.f (2*P.clock x-P.clock y))/F.f (P.clock y)^3/
              (2*F.f (P.clock x)^2))
        rw [s4,s3]
        generalize (∑' m : ℤ, P.image e K m x y^4) = u
        generalize (∑' m : ℤ, P.image e K m x y^3) = w
        generalize F.f (2*P.clock x-P.clock y) = z
        generalize F.f (P.clock x) = α at *
        generalize F.f (P.clock y) = β at *
        field_simp
        ring
      · rw [indicator_of_notMem hy,indicator_of_notMem hy,indicator_of_mem (by simpa using hy)]
        ring
    have h2 : common4 P e S η x = ∫ y, (Λ η y + E η y) ∂ν := by
      change (∫ y in A η, P.resolvent S (x,y)^4 ∂ν) = _
      rw [← integral_indicator (hA η)]
      exact integral_congr_ae (ae_of_all _ hpt)
    rw [h2,integral_add hΛi (rows h0 h1).1,(rows h0 h1).2]
    ring
  have hev : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η < srRoom P x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hroom)] with η h0 h1
    exact ⟨h0,h1⟩
  have hlim : Tendsto (fun η => ∫ y, Λ η y ∂ν) (𝓝[>] 0) (𝓝 (∫ y, L y ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => |L y| + C)
      (hev.mono fun η h => hΛm h.1 h.2) (Eventually.of_forall fun η => ae_of_all _ (hΛb η)) hdom ?_
    filter_upwards [sr_clock_ne P (P.clock x)] with y hy
    have hc : 0 < chord (P.lift e x) (P.lift e y) :=
      (abs_pos.mpr (sub_ne_zero.mpr hy)).trans_le (sr_chord_time P.radius_pos (P.lift e x) (P.lift e y))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)] with η h
    have hm : y ∈ A η := h
    change L y = (A η).indicator L y + (A η)ᶜ.indicator (fun y => -E η y) y
    rw [indicator_of_mem hm,indicator_of_notMem (by simpa using hm),add_zero]
  exact hlim.congr' (hev.mono fun η h => hval h.1 h.2)

end Period
end Ordered.Profile.Built
end
