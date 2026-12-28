-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingCubeProfile
public import Ordered.Proofs.LatitudeGeoRingCube

/-! Limits on a sequence of ring grids without data of an annulus. The cube difference converges to the integral of the ring cube, and the residual converges for uniformly convergent profiles once its diagonal part converges. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.RingModes.Model
open Longitude Thermal Thermal.Varying Charts Charts.Latitude

variable (Q : Charts.Physical) {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < Q.period)

/-- The cubes of all images minus the resolvent cube, in the volume of the second site. -/
def profileGap (n m N : ℕ) [NeZero m] [NeZero N] (s t : Charts.Physical.RingSites n m N) : ℝ :=
  (∑' l, Q.ringImage n m N l s t ^ 3) / (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n m N).f t ^ 3 -
    (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n m N).C s t ^ 3

section Finite
variable {n : ℕ} (H : Model n Q.R Q.period) (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m]

theorem profileGap_native (hN : 2 ≤ g.N) (y z : IndexAt n g) :
    profileGap Q hℓ hT n g.m g.N (position Q g n y) (position Q g n z) =
      (∑' m, H.wrap g y z m ^ 3) / profileFactor Q hℓ hT g z ^ 3 -
        profileC Q hℓ hT H g hN y z ^ 3 := by
  rw [profileC_ring,profileGap]
  exact congrArg (fun u => u / profileFactor Q hℓ hT g z ^ 3 -
    (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).C (position Q g n y) (position Q g n z) ^ 3)
    (wrap_cubes Q H g y z).symm

theorem profileGap_row (hN : 2 ≤ g.N) (y : IndexAt n g) :
    H.Jg g unitWeight y.2.1 0 - ((H.native g).change (profileFactor Q hℓ hT g)).row
      (profileC Q hℓ hT H g hN) 1 y =
    ∑ t, (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).mesh.w t *
      profileGap Q hℓ hT n g.m g.N (position Q g n y) t := by
  have r := changed_relabel Q H g hℓ hT
  rw [← (position Q g n).sum_comp,H.line_row,Charts.Mesh.row,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : 0 < profileFactor Q hℓ hT g z :=
    zero_lt_one.trans_le (profileFactor_range Q hℓ hT g z).1
  rw [profileGap_native Q hℓ hT H g hN,Pi.one_apply,mul_one]
  have hw : (Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).mesh.w (position Q g n z) =
      profileFactor Q hℓ hT g z ^ 3 * H.volumeCell g z := (r.mass z).symm
  rw [hw]
  change _ - profileFactor Q hℓ hT g z ^ 3 * H.volumeCell g z * _ = _
  field_simp

/-- The four site functions, bounded by the square of the resolvent. -/
theorem gap_square {c u w q I : ℝ} (hc : 0 ≤ c) (hI : 0 ≤ I) (hn : |u-w| ≤ c) (h0 : 0 ≤ q)
    (h1 : q ≤ I) : |u^3 + q - w^3| ≤ (6*c + 4*c^3 + I) * (w^2+1) := by
  have hs : (u-w)^2 ≤ c^2 := by
    rw [← sq_abs (u-w)]
    exact pow_le_pow_left₀ (abs_nonneg _) hn 2
  have h2 : |u^3 - w^3| ≤ c*(6*w^2+4*c^2) := by
    rw [show u^3-w^3 = (u-w)*(u^2+u*w+w^2) by ring,abs_mul]
    refine mul_le_mul hn ?_ (abs_nonneg _) hc
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u+w),sq_nonneg (u-w),sq_nonneg (u-2*w)]
  rw [show u^3 + q - w^3 = (u^3-w^3) + q by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h0]
  have h3 : 0 ≤ (4*c^3 + I) * w^2 := by positivity
  linarith

end Finite

theorem profileGap_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {n : ℕ} (_ : Model n Q.R Q.period)
    (g : Grid Q.period Q.R) [NeZero g.N] [NeZero g.m], 2 ≤ g.N → ∀ s t,
    |profileGap Q hℓ hT n g.m g.N s t| ≤
      c * ((Q.ringModel (Q.smoothFactor ℓ hℓ hT) n g.m g.N).C s t ^ 2 + 1) := by
  obtain ⟨c,hc,h⟩ := profile_near Q hℓ hT
  have hi := imageCost_nonneg
  refine ⟨6*c + 4*c^3 + imageCost^3,by positivity,fun {n} H g _ _ hN s t => ?_⟩
  obtain ⟨y,rfl⟩ := (position Q g n).surjective s
  obtain ⟨z,rfl⟩ := (position Q g n).surjective t
  have hz := (profileFactor_range Q hℓ hT g z).1
  have hz' : 0 < profileFactor Q hℓ hT g z := zero_lt_one.trans_le hz
  have hb := H.beyond_range g Q.period_lower y z
  rw [profileGap_native Q hℓ hT H g hN,← profileC_ring Q hℓ hT H g hN,
    (H.wrap_cube g y z).tsum_eq_add_tsum_ite 0]
  have he : (H.wrap g y z 0 ^ 3 + ∑' m : ℤ, if m = 0 then 0 else H.wrap g y z m ^ 3) /
      profileFactor Q hℓ hT g z ^ 3 = H.near g (profileFactor Q hℓ hT g) y z ^ 3 +
        H.beyond g y z / profileFactor Q hℓ hT g z ^ 3 := by
    rw [add_div,near,div_pow]
    rfl
  rw [he]
  exact gap_square hc (by positivity) (h H g hN y z) (div_nonneg hb.1 (by positivity))
    ((div_le_self hb.1 (one_le_pow₀ hz)).trans hb.2)

section Sequence
variable {v : E} (a : Motion.Axes v) (S : Q.HeatFamily (Q.smoothFactor ℓ hℓ hT))
  (hS : Q.RingLimit hℓ hT S) (K : FiniteParts.Flux.Resolution Q.R)
  {n : ℕ → ℕ} [∀ i, NeZero (n i)] (H : ∀ i, Model (n i) Q.R Q.period)
  (g : ∀ i, Grid Q.period Q.R) [∀ i, NeZero (g i).N] [∀ i, NeZero (g i).m]
  (h2 : ∀ i, 2 ≤ (g i).N) (hn : Tendsto n atTop atTop)
  (hm : Tendsto (fun i : ℕ => (g i).m) atTop atTop) (hN : Tendsto (fun i : ℕ => (g i).N) atTop atTop)

abbrev profileCells (i : ℕ) := Q.partition hℓ hT (n i) (g i).m (g i).N

/-- The site of the i-th ring grid whose cell contains x. -/
def profileSite (n : ℕ → ℕ) [∀ i, NeZero (n i)] (g : ∀ i, Grid Q.period Q.R)
    [∀ i, NeZero (g i).N] [∀ i, NeZero (g i).m] (i : ℕ) (x : Coordinates) : IndexAt (n i) (g i) :=
  (position Q (g i) (n i)).symm (Q.label (n i) (g i).m (g i).N x)

theorem profileSite_position (i : ℕ) (x : Coordinates) :
    position Q (g i) (n i) (profileSite Q n g i x) = Q.label (n i) (g i).m (g i).N x :=
  Equiv.apply_symm_apply _ _

include hS H h2 hn hm hN

/-- The integrands converge in L¹ on pairs of points. -/
theorem profileGap_strong :
    let μ := Q.coordMeasure (Q.smoothFactor ℓ hℓ hT)
    Strong (μ.prod μ) 1 (fun i => (profileCells Q hℓ hT (n := n) g i).integrand
        (profileGap Q hℓ hT (n i) (g i).m (g i).N))
      (fun p => Q.ringCubic a (Q.smoothFactor ℓ hℓ hT) K S p.1 p.2) := by
  intro μ
  let F := Q.smoothFactor ℓ hℓ hT
  let W := profileCells Q hℓ hT (n := n) g
  let R := fun i => Q.ringModel F (n i) (g i).m (g i).N
  have hr : ∀ i, 2 ≤ n i := fun i => (H i).rings
  have hC := Q.resolvent_strong hℓ hT S hS (n := n) (m := fun i => (g i).m)
    (N := fun i => (g i).N) hr hn hm hN
  have hI := Q.image_strong a K hℓ hT S hS (n := n) (m := fun i => (g i).m)
    (N := fun i => (g i).N) hr hn hm hN
  obtain ⟨c,hc,hb⟩ := profileGap_bound Q hℓ hT
  obtain ⟨T,_,hT'⟩ := Q.image_tail
  have hsum : Converges (μ.prod μ) (fun i p => ∑' l : ℤ, Q.ringImage (n i)
      (g i).m (g i).N l ((W i).site p.1) ((W i).site p.2) ^ 3)
      (fun p => ∑' l : ℤ, Q.image a K l p.1 p.2 ^ 3) := by
    refine Converges.series (a := fun l => (|T| / (l:ℝ)^2)^3) (fun i => (W i).measurable_pair
      (fun s t => ∑' l : ℤ, Q.ringImage (n i) (g i).m (g i).N l s t ^ 3))
      (fun l => ?_) ?_ (fun l => by positivity)
      (fun l i p => pow_nonneg (Q.image_nonneg (hr i) _ _ l _ _) 3)
      (fun l p => pow_nonneg (K.positive _ _) 3) ?_
    · have h := (hI l).conv (by norm_num)
      exact (h.sq.mul h).congr (fun i p => (pow_succ _ 2).symm) (fun p => (pow_succ _ 2).symm)
    · have h : Summable (fun l : ℤ => |T|^3 * (1/(l:ℝ)^6)) :=
        (Real.summable_one_div_int_pow.mpr (by decide : 1 < 6)).mul_left _
      refine h.congr fun l => ?_
      rw [div_pow,← pow_mul,mul_one_div]
    · intro l hl i p
      refine pow_le_pow_left₀ (Q.image_nonneg (hr i) _ _ l _ _) ?_ 3
      exact (hT' _ _ _ (hr i) (h2 i) _ _ l hl).trans
        (div_le_div_of_nonneg_right (le_abs_self T) (sq_nonneg _))
  have hf : Converges (μ.prod μ) (fun i p => (R i).f ((W i).site p.2) ^ 3)
      (fun p => F.f (Q.clock p.2) ^ 3) := by
    refine Converges.ae (fun i => ((W i).step (fun t => (R i).f t ^ 3)).comp measurable_snd)
      (ae_of_all _ fun p => ?_)
    have ht := Q.sampled_time (n' := n) (m' := fun i => (g i).m) hN p.2
    have hc : Continuous F.f := F.continuous.pow 2
    exact (hc.continuousAt.tendsto.comp ht).pow 3
  have hd : Converges (μ.prod μ) (fun i p => (W i).density ((W i).site p.2)) (fun _ => 1) :=
    Converges.ae (fun i => ((W i).step (W i).density).comp measurable_snd)
      (ae_of_all _ fun p => Q.partition_density hℓ hT (n' := n) (m' := fun i => (g i).m) hN p.2)
  have hk := hC.conv (by norm_num)
  have hl : Converges (μ.prod μ) (fun i => (W i).integrand
      (profileGap Q hℓ hT (n i) (g i).m (g i).N)) (fun p => Q.ringCubic a F K S p.1 p.2) := by
    refine (hd.mul ((hsum.div hf (ae_of_all _ fun p => (pow_pos (F.positive _) 3).ne')).sub
      (hk.sq.mul hk))).congr (fun i p => ?_) (fun p => ?_)
    · simp only [Cells.integrand,profileGap,Cells.kernel]
      rw [← pow_succ]
    · rw [one_mul,← pow_succ]
      rfl
  have hv : Strong (μ.prod μ) 1 (fun i p => 25^3*c * (Cells.kernel W (fun i => (R i).C) i p *
      Cells.kernel W (fun i => (R i).C) i p) + 25^3*c)
      (fun p => 25^3*c * (Q.resolvent S p * Q.resolvent S p) + 25^3*c) :=
    ((hC.prod hC).weight (Converges.const _ (25^3*c)) (M := |25^3*c|)
      (fun _ => ae_of_all _ fun _ => le_rfl)).add
      ((Converges.const (μ.prod μ) (25^3*c)).bounded_strong (M := |25^3*c|)
        (fun _ _ => le_rfl)).two_one
  refine hl.dominated hv fun i p => ?_
  have h1 := Q.partition_bounds hℓ hT (n := n i) (m := (g i).m) (N := (g i).N) ((W i).site p.2)
  have h3 := hb (H i) (g i) (h2 i) ((W i).site p.1) ((W i).site p.2)
  have h0 : 0 ≤ (W i).density ((W i).site p.2) := by
    have := h1.1
    by_contra! hx
    linarith
  change |(W i).density _ * profileGap Q hℓ hT _ _ _ _ _| ≤ _
  rw [abs_mul,abs_of_nonneg h0]
  refine (mul_le_mul h1.2 h3 (abs_nonneg _) (by norm_num)).trans_eq ?_
  simp only [Cells.kernel]
  ring

/-- The form of `ring_cube` for any sequence of ring grids whose three counts go to infinity. -/
theorem profile_cube_limit :
    let μ := Q.coordMeasure (Q.smoothFactor ℓ hℓ hT)
    (∀ᵐ x ∂μ, Integrable (Q.ringCubic a (Q.smoothFactor ℓ hℓ hT) K S x) μ) ∧
    Measurable (fun x => ∫ y, Q.ringCubic a (Q.smoothFactor ℓ hℓ hT) K S x y ∂μ) ∧
    Converges μ (fun i x => (H i).Jg (g i) unitWeight (profileSite Q n g i x).2.1 0 -
        (((H i).native (g i)).change (profileFactor Q hℓ hT (g i))).row
          (profileC Q hℓ hT (H i) (g i) (h2 i)) 1 (profileSite Q n g i x))
      (fun x => ∫ y, Q.ringCubic a (Q.smoothFactor ℓ hℓ hT) K S x y ∂μ) := by
  intro μ
  have h := profileGap_strong Q hℓ hT a S hS K H g h2 hn hm hN
  refine ⟨(memLp_one_iff_integrable.mp h.limit).prod_right_ae,
    (Q.ringCubic_measurable a _ K S).stronglyMeasurable.integral_prod_right'.measurable,
    (h.rows.conv one_ne_zero).congr (fun i x => ?_) (fun _ => rfl)⟩
  rw [profileGap_row Q hℓ hT (H i) (g i) (h2 i),profileSite_position]
  exact (profileCells Q hℓ hT (n := n) g i).integrate_row _ x

/-- The increment row for profiles which converge uniformly on the period. -/
theorem profile_increment_limit {Λ : ℝ} {q : ℕ → ℝ → ℝ} (hq : ∀ i, Q.LipProfile Λ (q i))
    {r : ℝ → ℝ} (hr : TendstoUniformlyOn q r atTop (Icc 0 Q.period)) :
    let F := Q.smoothFactor ℓ hℓ hT
    let μ := Q.coordMeasure F
    let k := fun x => Q.k (r (Q.clock x)) (F.f (Q.clock x))
    Converges μ (fun i x => (((H i).native (g i)).change (profileFactor Q hℓ hT (g i))).increment
        (profileC Q hℓ hT (H i) (g i) (h2 i)) (profileK Q hℓ hT (g i) (q i)) (profileSite Q n g i x))
      (fun x => ∫ y, (k x - k y) * Q.resolvent S (x,y)^3 ∂μ) := by
  intro F μ k
  have hc : ContinuousOn r (Icc 0 Q.period) :=
    hr.continuousOn (Eventually.frequently (Eventually.of_forall fun i => (hq i).continuousOn))
  have h := (Q.coordinate_rows hℓ hT (n := n) (m := fun i => (g i).m) (N := fun i => (g i).N)
    (fun i => (H i).rings) hN S.kernel S.half
    (hS n (fun i => (g i).m) (fun i => (g i).N) (fun i => (H i).rings) hn hm hN) S.measurable
    hc hr (B := 5) (L := |Λ|) (by norm_num) (abs_nonneg _)
    (fun i => (hq i).weaken.bounds (abs_nonneg Λ))).2.conv one_ne_zero
  refine h.congr (fun i x => ?_) (fun _ => rfl)
  have he := (changed_relabel Q (H i) (g i) hℓ hT).increment
    (profile_valid Q hℓ hT (H i) (g i) (h2 i)) (Q.ringModel F (n i) (g i).m (g i).N).ok
    ((Q.ringModel F (n i) (g i).m (g i).N).k Q (fun x => q i (Q.instant x.1)))
    (profileSite Q n g i x)
  rw [profileSite_position] at he
  rw [profileK_ring]
  exact he.symm

omit hS H h2 hn hm in
theorem profile_sample_limit {q : ℕ → ℝ → ℝ} {r : ℝ → ℝ} (hc : ContinuousOn r (Icc 0 Q.period))
    (hr : TendstoUniformlyOn q r atTop (Icc 0 Q.period)) :
    Converges (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT))
      (fun i x => q i (timeAt (g i) (profileSite Q n g i x))) (fun x => r (Q.clock x)) := by
  have h : Converges (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT))
      (fun i x => q i (Q.instant ((profileCells Q hℓ hT (n := n) g i).site x).1))
      (fun x => r (Q.clock x)) :=
    Converges.ae (fun i => (profileCells Q hℓ hT (n := n) g i).step (fun t => q i (Q.instant t.1)))
      (ae_of_all _ fun x => Q.profile_sampling n (fun i => (g i).m) hN hc hr x)
  refine h.congr (fun i x => ?_) (fun _ => rfl)
  rw [profile_time Q (g i),profileSite_position]
  rfl

omit hS H h2 hn hm in
theorem profile_factor_limit : Converges (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT))
    (fun i x => profileFactor Q hℓ hT (g i) (profileSite Q n g i x))
    (fun x => (Q.smoothFactor ℓ hℓ hT).f (Q.clock x)) := by
  have hcf : Continuous (Q.smoothFactor ℓ hℓ hT).f := (Q.smoothFactor ℓ hℓ hT).continuous.pow 2
  have h := profile_sample_limit Q hℓ hT (n := n) g hN (q := fun _ => (Q.smoothFactor ℓ hℓ hT).f)
    hcf.continuousOn (Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
      Eventually.of_forall fun _ _ _ => by simpa using he)
  refine h.congr (fun i x => ?_) (fun _ => rfl)
  rw [profile_time Q (g i)]
  rfl

omit hS h2 hn hm in
theorem profile_pot_limit : Converges (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT))
    (fun i x => ((H i).native (g i)).pot (profileFactor Q hℓ hT (g i)) (profileSite Q n g i x))
    (fun x => (Q.smoothFactor ℓ hℓ hT).potential (Q.clock x)) := by
  have h := Q.coordinate_potential hℓ hT hN n (fun i => (g i).m)
  refine h.congr (fun i x => ?_) (fun _ => rfl)
  have he := (native_relabel Q (H i) (g i)).pot
    (Q.ringModel (Q.smoothFactor ℓ hℓ hT) (n i) (g i).m (g i).N).f (profileSite Q n g i x)
  rw [profileSite_position] at he
  exact he.symm

/-- The limit of the ring residual. The diagonal part is an input. -/
theorem profile_residual_limit {Λ : ℝ} {q : ℕ → ℝ → ℝ} (hq : ∀ i, Q.LipProfile Λ (q i))
    {r : ℝ → ℝ} (hr : TendstoUniformlyOn q r atTop (Icc 0 Q.period)) {D₁ : Coordinates → ℝ}
    (hD : Converges (Q.coordMeasure (Q.smoothFactor ℓ hℓ hT)) (fun i x =>
      profileC Q hℓ hT (H i) (g i) (h2 i) (profileSite Q n g i x) (profileSite Q n g i x) -
        ((H i).S (g i)).v (profileSite Q n g i x).2 /
          profileFactor Q hℓ hT (g i) (profileSite Q n g i x)) D₁) :
    let F := Q.smoothFactor ℓ hℓ hT
    let μ := Q.coordMeasure F
    let k := fun x => Q.k (r (Q.clock x)) (F.f (Q.clock x))
    Converges μ (fun i x => profileResidual Q hℓ hT (H i) (g i) (h2 i) (q i)
        (profileSite Q n g i x) / 2)
      (fun x => Q.ringE (r (Q.clock x)) (F.f (Q.clock x)) (F.potential (Q.clock x)) (D₁ x)
        (Charts.Physical.bracket (k x) (∫ y, Q.ringCubic a F K S x y ∂μ)
          (∫ y, (k x - k y) * Q.resolvent S (x,y)^3 ∂μ)) / 2) := by
  intro F μ k
  have hc : ContinuousOn r (Icc 0 Q.period) :=
    hr.continuousOn (Eventually.frequently (Eventually.of_forall fun i => (hq i).continuousOn))
  have hclock (x : Coordinates) : Q.clock x ∈ Icc 0 Q.period :=
    Ico_subset_Icc_self (AxisCells.rep_mem Q.period_pos x.1)
  have hrange (x : Coordinates) : 0 < r (Q.clock x) :=
    zero_lt_one.trans_le (ge_of_tendsto (hr.tendsto_at (hclock x))
      (Eventually.of_forall fun i => ((hq i).range _ (hclock x)).1))
  have h := Q.ring_limit (profile_sample_limit Q hℓ hT (n := n) g hN hc hr)
    (profile_factor_limit Q hℓ hT (n := n) g hN) (profile_pot_limit Q hℓ hT H g hN) hD
    (profile_cube_limit Q hℓ hT a S hS K H g h2 hn hm hN).2.2
    (profile_increment_limit Q hℓ hT S hS H g h2 hn hm hN hq hr) hrange
    (fun x => (Q.smoothFactor ℓ hℓ hT).positive (Q.clock x))
  exact h

end Sequence
end Ordered.RingModes.Model
end
