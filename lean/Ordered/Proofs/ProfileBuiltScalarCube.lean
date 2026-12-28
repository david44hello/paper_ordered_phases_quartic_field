-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltScalarCut

/-! The cube rows outside a common exclusion. The flat row is a logarithm, and the difference with the cylinder row tends to the finite part J. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open FiniteParts FiniteParts.Flux Curvature Singular

theorem yuk3_radial {η : ℝ} (hη : 0 < η) :
    yuk3 η = 1/(16*π^2) * ∫ s in Ioi η, exp (-3*s)/s := by
  unfold yuk3
  rw [← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  have he : ({z : E3 | η < ‖z‖}.indicator fun z => yukawaG ‖z‖ ^ 3) =
      fun z : E3 => (Ioi η).indicator (fun r => yukawaG r ^ 3) ‖z‖ := by
    funext z
    by_cases hz : η < ‖z‖ <;> simp [indicator,hz]
  rw [he,integral_radial_E3 (fun r => (Ioi η).indicator (fun r => yukawaG r ^ 3) r)]
  have h₂ : (∫ r in Ioi (0:ℝ), r^2 * (Ioi η).indicator (fun r => yukawaG r ^ 3) r) =
      ∫ r in Ioi η, 1/(64*π^3) * (exp (-3*r)/r) := by
    have hs : (fun r => r^2 * (Ioi η).indicator (fun r => yukawaG r ^ 3) r) =
        (Ioi η).indicator (fun r => r^2 * yukawaG r ^ 3) := by
      funext r
      by_cases hr : η < r <;> simp [indicator,hr]
    rw [hs,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hη.le)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have h0 : 0 < r := hη.trans hr
    have hp := pi_ne_zero
    simp only [yukawaG]
    rw [div_pow,← exp_nat_mul,show ((3:ℕ):ℝ)*(-r) = -3*r by push_cast; ring]
    field_simp
    ring
  rw [h₂,integral_const_mul]
  have hp := pi_ne_zero
  field_simp
  ring

theorem scalar_log_int {η : ℝ} (hη : 0 < η) : IntegrableOn (fun s => exp (-3*s)/s) (Ioi η) := by
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-3:ℝ) < 0) η).const_mul (1/η)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h0 : 0 < s := hη.trans hs
  rw [Real.norm_of_nonneg (by positivity),div_eq_inv_mul,one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hη (le_of_lt hs)) (exp_pos _).le

theorem yuk3_diff {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) :
    0 ≤ yuk3 r - yuk3 s ∧ yuk3 r - yuk3 s ≤ 1/(16*π^2) * ((s-r)/r) := by
  have h0 := hr.trans_le hs
  have hi := scalar_log_int hr
  have hu : Ioi r = Ioc r s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs).symm
  have he : yuk3 r - yuk3 s = 1/(16*π^2) * ∫ u in Ioc r s, exp (-3*u)/u := by
    rw [yuk3_radial hr,yuk3_radial h0,hu,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hs))]
    ring
  rw [he]
  have hc : (0:ℝ) ≤ 1/(16*π^2) := by positivity
  refine ⟨mul_nonneg hc (setIntegral_nonneg measurableSet_Ioc fun u hu => ?_),
    mul_le_mul_of_nonneg_left ?_ hc⟩
  · have : 0 < u := hr.trans hu.1
    positivity
  · have hb := setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (μ := volume) (s := Ioc r s) (C := 1/r) (by simp) (by simp))
      measurableSet_Ioc (fun u hu => by
        have h1 : 0 < u := hr.trans hu.1
        exact div_le_div₀ zero_le_one (exp_le_one_iff.mpr (by linarith)) hr hu.1.le)
    refine hb.trans_eq ?_
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hs,smul_eq_mul]
    ring

/-- A dilation of the exclusion changes the cube row by the logarithm. -/
theorem yuk3_dilate {p : ℝ} (hp : 0 < p) :
    Tendsto (fun η => yuk3 (p*η) - yuk3 η) (𝓝[>] 0) (𝓝 (-log p/(16*π^2))) := by
  have hf := integrableOn_frullaniIntegrand hp
  have h := removal (μ := volume) (d := fun s : ℝ => s) measurable_id
    (show IntegrableOn (frullaniIntegrand p) {s : ℝ | 0 < s} volume from hf)
  have hv : (∫ s in {s : ℝ | 0 < s}, frullaniIntegrand p s) = -log p := integral_frullani_three hp
  rw [hv] at h
  have h' := h.const_mul (1/(16*π^2))
  rw [show 1/(16*π^2) * -log p = -log p/(16*π^2) by ring] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have h0 : 0 < η := hη
  have h1 := mul_pos hp h0
  have hs : IntegrableOn (fun s => exp (-3*p*s)/s) (Ioi η) :=
    ((hf.mono_set (Ioi_subset_Ioi h0.le)).add (scalar_log_int h0)).congr
      (ae_of_all _ fun s => by simp only [Pi.add_apply,frullaniIntegrand]; ring)
  have e1 : (∫ s in Ioi (p*η), exp (-3*s)/s) = ∫ s in Ioi η, exp (-3*p*s)/s := by
    have hc := integral_comp_mul_left_Ioi (fun s => exp (-3*s)/s) η hp
    rw [smul_eq_mul] at hc
    rw [show (∫ s in Ioi (p*η), exp (-3*s)/s) = p * (p⁻¹ * ∫ s in Ioi (p*η), exp (-3*s)/s) by
      field_simp,← hc,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have h2 : 0 < s := h0.trans hs
    rw [show -3*(p*s) = -3*p*s by ring]
    field_simp
  rw [yuk3_radial h1,yuk3_radial h0,e1,← mul_sub,← integral_sub hs (scalar_log_int h0)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [frullaniIntegrand]
  ring

section Line
variable {R : ℝ} (K : Resolution R)

/-- The Euclidean cube in the coordinates of the cylinder. -/
theorem scalar_ray (hR : 0 < R) (x : Sphere3 R) (b : Cyl R) :
    pFactor R b.1 ^ ((3:ℝ)/2) * EKernel R 1 b.1 (x:E3) (b.2:E3) ^ 3 =
      pFactor R b.1 ^ 3 * yukawaG ‖pFactor R b.1 • (b.2:E3) - (x:E3)‖ ^ 3 := by
  have hp : 0 < pFactor R b.1 := exp_pos _
  have hd : ‖pFactor R b.1 • (b.2:E3) - (x:E3)‖ =
      √(pFactor R b.1) * cylDist R b.1 (x:E3) (b.2:E3) := by
    simpa using euclidean_dist_scaled_eq hR zero_le_one b.1
      (mem_sphere_zero_iff_norm.mp x.2) (mem_sphere_zero_iff_norm.mp b.2.2)
  rw [hd,pFactor_three_halves_mul_cube]
  unfold EKernel yukawaG
  dsimp only
  set D := cylDist R b.1 (x:E3) (b.2:E3)
  have hs : 0 < √(pFactor R b.1) := sqrt_pos.mpr hp
  rw [show pFactor R b.1 ^ 3 = √(pFactor R b.1) ^ 6 by
    rw [show √(pFactor R b.1) ^ 6 = (√(pFactor R b.1) ^ 2) ^ 3 by ring,sq_sqrt hp.le],
    show -1 * √(pFactor R b.1) * D = -(√(pFactor R b.1) * D) by ring]
  by_cases h : D = 0
  · simp [h]
  · field_simp

/-- A chord shell lies between two Euclidean shells. -/
theorem scalar_shell (hR : 0 < R) (x : Sphere3 R) (b : Cyl R) {η : ℝ} (hη : 0 < η) (hη' : η ≤ R/2) :
    (η < cylDist R b.1 (x:E3) (b.2:E3) → η*(1-η/R) < ‖pFactor R b.1 • (b.2:E3) - (x:E3)‖) ∧
    (η*exp (η/(2*R)) < ‖pFactor R b.1 • (b.2:E3) - (x:E3)‖ → η < cylDist R b.1 (x:E3) (b.2:E3)) := by
  constructor
  · intro h
    refine lt_of_lt_of_le ?_ ((euclidean_sandwich_of_cylDist hR hη hη' x b.2).2 h.le)
    have h1 : η/R ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
    have h2 : 0 < η/R := div_pos hη hR
    refine mul_lt_mul_of_pos_left ((lt_sqrt (by linarith)).mpr ?_) hη
    nlinarith
  · intro h
    by_contra! hn
    have hd : ‖pFactor R b.1 • (b.2:E3) - (x:E3)‖ =
        √(pFactor R b.1) * cylDist R b.1 (x:E3) (b.2:E3) := by
      simpa using euclidean_dist_scaled_eq hR zero_le_one b.1
        (mem_sphere_zero_iff_norm.mp x.2) (mem_sphere_zero_iff_norm.mp b.2.2)
    have ht := (abs_time_le_cylDist hR b.1 (x:E3) (b.2:E3)).trans hn
    have hq : √(pFactor R b.1) ≤ exp (η/(2*R)) := by
      rw [pFactor,← exp_half]
      refine exp_le_exp.mpr ?_
      rw [div_div,mul_comm R 2]
      exact div_le_div_of_nonneg_right ((le_abs_self _).trans ht) (by positivity)
    rw [hd] at h
    have := mul_le_mul hq hn (cylDist_nonneg _ _ _ _) (exp_pos _).le
    linarith

/-- The flat cube row outside a chord ball. -/
theorem scalar_cube_shape (hR : 0 < R) (x : Sphere3 R) :
    (∀ η, 0 < η → η ≤ R/2 → IntegrableOn (fun b : Cyl R =>
      pFactor R b.1 ^ ((3:ℝ)/2) * EKernel R 1 b.1 (x:E3) (b.2:E3) ^ 3)
        {b | η < cylDist R b.1 (x:E3) (b.2:E3)} (cylMeasure R)) ∧
    Tendsto (fun η => (∫ b in {b : Cyl R | η < cylDist R b.1 (x:E3) (b.2:E3)},
      pFactor R b.1 ^ ((3:ℝ)/2) * EKernel R 1 b.1 (x:E3) (b.2:E3) ^ 3 ∂cylMeasure R) - yuk3 η)
      (𝓝[>] 0) (𝓝 0) := by
  have hy : Measurable yukawaG := by unfold yukawaG; fun_prop
  let g : ℝ → E3 → ℝ := fun r z => (Ioi r).indicator (fun u => yukawaG u ^ 3) ‖z - (x:E3)‖
  have gint {r : ℝ} (hr : 0 < r) : Integrable (g r) ∧ (∫ z, g r z) = yuk3 r := by
    let g₀ : E3 → ℝ := fun z => (Ioi r).indicator (fun u => yukawaG u ^ 3) ‖z‖
    have h0 : g₀ = {z : E3 | r < ‖z‖}.indicator fun z => yukawaG ‖z‖ ^ 3 := by
      funext z
      by_cases hz : r < ‖z‖ <;> simp [g₀,indicator,hz]
    have hi : Integrable g₀ := by
      refine (integrable_yukawaCubeCutoff_E3 hr).mono'
        (((hy.pow_const 3).indicator measurableSet_Ioi).comp measurable_norm).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      by_cases hz : r < ‖z‖
      · simp only [g₀,indicator,mem_Ioi,hz,ite_true,yukawaCubeCutoff,hz.le]
        rw [Real.norm_of_nonneg (by unfold yukawaG; positivity)]
        rfl
      · simp only [g₀,indicator,mem_Ioi,hz,ite_false,norm_zero]
        exact yukawaCubeCutoff_nonneg hr _
    refine ⟨hi.comp_sub_right (x:E3),?_⟩
    rw [show g r = fun z => g₀ (z - (x:E3)) from rfl,integral_sub_right_eq_self g₀ (x:E3),h0,
      integral_indicator (measurableSet_lt measurable_const measurable_norm)]
    rfl
  let G : ℝ → Cyl R → ℝ := fun r b => pFactor R b.1 ^ 3 * g r (pFactor R b.1 • (b.2:E3))
  have Gint {r : ℝ} (hr : 0 < r) : Integrable (G r) (cylMeasure R) ∧
      (∫ b, G r b ∂cylMeasure R) = yuk3 r :=
    ⟨(integrable_cylinder_to_euclidean_iff hR _).mpr (gint hr).1,
      (integral_cylinder_to_euclidean hR _).trans (gint hr).2⟩
  let A : ℝ → Set (Cyl R) := fun η => {b | η < cylDist R b.1 (x:E3) (b.2:E3)}
  let f : Cyl R → ℝ := fun b => pFactor R b.1 ^ ((3:ℝ)/2) * EKernel R 1 b.1 (x:E3) (b.2:E3) ^ 3
  have hd : Measurable (fun b : Cyl R => cylDist R b.1 (x:E3) (b.2:E3)) := by
    have h : Measurable (fun b : Cyl R => cylDist R (b.1-0) (x:E3) (b.2:E3)) := chord_at ((0:ℝ),x)
    simpa only [sub_zero] using h
  have hA (η) : MeasurableSet (A η) := measurableSet_lt measurable_const hd
  have hf (b) : f b = pFactor R b.1 ^ 3 * yukawaG ‖pFactor R b.1 • (b.2:E3) - (x:E3)‖ ^ 3 :=
    scalar_ray hR x b
  have hf0 (b : Cyl R) : 0 ≤ pFactor R b.1 ^ 3 * yukawaG ‖pFactor R b.1 • (b.2:E3) - (x:E3)‖ ^ 3 := by
    have : 0 < pFactor R b.1 := exp_pos _
    unfold yukawaG
    positivity
  have hfm : Measurable f := by
    have h : Measurable (fun b : Cyl R => pFactor R b.1 • (b.2:E3)) := by
      have h1 : Continuous (fun b : Cyl R => pFactor R b.1 • (b.2:E3)) := by
        unfold pFactor
        fun_prop
      exact h1.measurable
    have h2 : Measurable (fun b : Cyl R => pFactor R b.1) := by unfold pFactor; fun_prop
    rw [show f = fun b => pFactor R b.1 ^ 3 * yukawaG ‖pFactor R b.1 • (b.2:E3) - (x:E3)‖ ^ 3 from
      funext hf]
    exact (h2.pow_const 3).mul ((hy.comp (h.sub_const _).norm).pow_const 3)
  have upper {η : ℝ} (hη : 0 < η) (hη' : η ≤ R/2) (b) :
      (A η).indicator f b ≤ G (η*(1-η/R)) b := by
    by_cases hb : b ∈ A η
    · have h := (scalar_shell hR x b hη hη').1 hb
      rw [indicator_of_mem hb,hf]
      simp only [G,g]
      rw [indicator_of_mem (show _ ∈ Ioi _ from h)]
    · rw [indicator_of_notMem hb]
      refine mul_nonneg (pow_nonneg (exp_pos _).le _) (indicator_nonneg (fun u hu => ?_) _)
      have : 0 ≤ u := (mul_nonneg hη.le (by
        have : η/R ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
        linarith)).trans (le_of_lt hu)
      unfold yukawaG
      positivity
  have lower {η : ℝ} (hη : 0 < η) (hη' : η ≤ R/2) (b) :
      G (η*exp (η/(2*R))) b ≤ (A η).indicator f b := by
    by_cases hb : η*exp (η/(2*R)) < ‖pFactor R b.1 • (b.2:E3) - (x:E3)‖
    · have h := (scalar_shell hR x b hη hη').2 hb
      rw [indicator_of_mem (show b ∈ A η from h),hf]
      simp only [G,g]
      rw [indicator_of_mem (show _ ∈ Ioi _ from hb)]
    · simp only [G,g]
      rw [indicator_of_notMem (show _ ∉ Ioi _ from hb),mul_zero]
      exact indicator_nonneg (fun b _ => by rw [hf]; exact hf0 b) _
  have pos {η : ℝ} (hη : 0 < η) (hη' : η ≤ R/2) : 0 < η*(1-η/R) := mul_pos hη (by
    have : η/R ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
    linarith)
  have hint {η : ℝ} (hη : 0 < η) (hη' : η ≤ R/2) : Integrable ((A η).indicator f) (cylMeasure R) := by
    refine (Gint (pos hη hη')).1.mono' (hfm.indicator (hA η)).aestronglyMeasurable
      (ae_of_all _ fun b => ?_)
    rw [Real.norm_of_nonneg (indicator_nonneg (fun b _ => by rw [hf]; exact hf0 b) _)]
    exact upper hη hη' b
  refine ⟨fun η hη hη' => (integrable_indicator_iff (hA η)).mp (hint hη hη'),?_⟩
  have hb : ∀ᶠ η in 𝓝[>] (0:ℝ), |(∫ b in A η, f b ∂cylMeasure R) - yuk3 η| ≤
      1/(16*π^2) * (exp (η/(2*R))/(1-η/R) - 1) := by
    filter_upwards [Ioc_mem_nhdsGT (half_pos hR)] with η hη
    have h1 := pos hη.1 hη.2
    have hq : η*(1-η/R) ≤ η := by
      have := div_pos hη.1 hR
      nlinarith [hη.1]
    have hq' : η ≤ η*exp (η/(2*R)) :=
      le_mul_of_one_le_right hη.1.le (one_le_exp (div_nonneg hη.1.le (by positivity)))
    have h2 := integral_mono (hint hη.1 hη.2) (Gint h1).1 (upper hη.1 hη.2)
    have h3 := integral_mono (Gint (hη.1.trans_le hq')).1 (hint hη.1 hη.2) (lower hη.1 hη.2)
    rw [(Gint h1).2,integral_indicator (hA η)] at h2
    rw [(Gint (hη.1.trans_le hq')).2,integral_indicator (hA η)] at h3
    have d1 := yuk3_diff h1 hq
    have d2 := yuk3_diff hη.1 hq'
    have d3 := yuk3_diff h1 (hq.trans hq')
    have hr : (η*exp (η/(2*R)) - η*(1-η/R))/(η*(1-η/R)) = exp (η/(2*R))/(1-η/R) - 1 := by
      rw [sub_div,div_self h1.ne',mul_div_mul_left _ _ hη.1.ne']
    rw [hr] at d3
    rw [abs_le]
    constructor <;> linarith [d1.1,d2.1,d3.2]
  have hz : Tendsto (fun η : ℝ => 1/(16*π^2) * (exp (η/(2*R))/(1-η/R) - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun η : ℝ => 1/(16*π^2) * (exp (η/(2*R))/(1-η/R) - 1)) 0 := by
      fun_prop (disch := simp)
    have h' := h.tendsto
    simp only [zero_div,exp_zero,sub_zero,div_one,sub_self,mul_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' (hb.mono fun η h => by rwa [Real.norm_eq_abs]) hz

/-- The finite part J is the limit of the difference of the two cube rows. -/
theorem scalar_cube_limit : Tendsto (fun η => yuk3 η - line3 K η) (𝓝[>] 0) (𝓝 K.J) := by
  have hR := K.physical.pos
  let f : Cyl R → ℝ := fun b => pFactor R b.1 ^ ((3:ℝ)/2) * EKernel R 1 b.1 (K.north:E3) (b.2:E3) ^ 3
  have hi : Integrable (fun b => f b - K.C K.base b ^ 3) (cylMeasure R) :=
    fp_main_cubic_integrable K.radius K.physical.green K.north one_pos
  have hJ : (∫ b in {b | 0 < chord K.base b}, (f b - K.C K.base b ^ 3) ∂cylMeasure R) = K.J := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
    · rfl
    · filter_upwards [cylDist_pos_ae hR K.north] with b hb hn
      exact (hn (by change 0 < chord K.base b; rw [scalar_chord]; exact hb)).elim
  have h := removal (chord_at K.base) hi.integrableOn
  rw [hJ] at h
  obtain ⟨hs,hl⟩ := scalar_cube_shape hR K.north
  have h' := h.sub hl
  rw [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos hR)] with η hη
  have he : {b | η < chord K.base b} = {b : Cyl R | η < cylDist R b.1 (K.north:E3) (b.2:E3)} := by
    ext b
    change η < chord K.base b ↔ _
    rw [scalar_chord]
    rfl
  have h1 := hs η hη.1 hη.2
  have h2 := scalar_powers K hη.1 1
  rw [← he] at h1 ⊢
  have e := integral_sub h1 h2
  unfold line3
  change (∫ b in {b | η < chord K.base b}, (f b - K.C K.base b ^ 3) ∂cylMeasure R) - _ = _
  have e' : (∫ b in {b | η < chord K.base b}, (f b - K.C K.base b ^ 3) ∂cylMeasure R) =
    (∫ b in {b | η < chord K.base b}, f b ∂cylMeasure R) -
      ∫ b in {b | η < chord K.base b}, K.C K.base b ^ 3 ∂cylMeasure R := e
  rw [e']
  ring

end Line

end Ordered.Profile.Built
end
