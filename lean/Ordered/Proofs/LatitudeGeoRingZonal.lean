-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderResolution
public import Ordered.Proofs.LatitudeGeoRingScalar

/-! Rotation invariant kernels on the sphere by their coefficients. The harmonics are orthonormal because they are complete and have the right total square. The resolvent of the cylinder at every positive time distance is such a kernel, with the scalar line functions as coefficients. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Ordered.FiniteParts.Flux.Resolution
open Ordered.Curvature Ordered.Singular Ordered.Charts.RingScalar

variable {R : ℝ} (K : Resolution R)

abbrev Modes := Σ j : ℕ, Fin (2*j+1)

instance : CompactSpace (Sphere3 R) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

include K in
theorem rpos : 0 < R := zero_lt_one.trans_le K.radius

include K in
theorem area : (sphereMeasure R).real univ = 4*π*R^2 := by
  have hr := K.rpos
  rw [sphereMeasure,dite_eq_left hr,measureReal_def,smul_apply,smul_eq_mul,
    Measure.map_apply (unitSphereToSphere R hr).measurable MeasurableSet.univ,preimage_univ,
    unitSphereMeasure_univ,← ENNReal.ofReal_mul (sq_nonneg _),ENNReal.toReal_ofReal (by positivity)]
  ring

include K in
theorem open_pos : (sphereMeasure R).IsOpenPosMeasure := by
  have hr := K.rpos
  refine ⟨fun U hU hn => ?_⟩
  rw [sphereMeasure,dite_eq_left hr,smul_apply,smul_eq_mul,
    Measure.map_apply (unitSphereToSphere R hr).measurable hU.measurableSet]
  refine mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
  have h := (hU.preimage (unitSphereToSphere R hr).continuous).measure_ne_zero
    ((volume : Measure E3).toSphere) (hn.preimage (unitSphereToSphere R hr).surjective)
  exact h

theorem mode_product (j k : ℕ) (i : Fin (2*j+1)) (l : Fin (2*k+1)) :
    Integrable (fun y => K.H.Y j y i * K.H.Y k y l) (sphereMeasure R) :=
  (K.lp j i).integrable_mul (K.lp k l)

theorem mode_norm (j : ℕ) (i : Fin (2*j+1)) : ∫ y, K.H.Y j y i^2 ∂sphereMeasure R = 1 := by
  let q := fun i => ∫ y, K.H.Y j y i^2 ∂sphereMeasure R
  have hle (i) : q i ≤ 1 := by
    have h := K.complete _ (K.lp j i)
    have h1 := h.summable.le_tsum j (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [h.tsum_eq] at h1
    have h2 := Finset.single_le_sum (f := fun l => K.H.coord (fun y => K.H.Y j y i) j l^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h3 : K.H.coord (fun y => K.H.Y j y i) j i = q i := by
      unfold q
      simp only [Harmonics.coord,sq]
    have h4 : q i^2 ≤ q i := by
      have := h2.trans h1
      rwa [h3] at this
    by_contra! hc
    nlinarith
  have hs : ∑ i, q i = ∑ _i : Fin (2*j+1), (1:ℝ) := by
    unfold q
    rw [← integral_finsetSum _ fun i _ => (K.lp j i).integrable_sq]
    simp only [K.H.norm,integral_const,smul_eq_mul,K.area,intensity]
    have := K.rpos
    simp
    field_simp
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).mp hs i (Finset.mem_univ _)

theorem mode_ortho (j k : ℕ) (i : Fin (2*j+1)) (l : Fin (2*k+1)) :
    ∫ y, K.H.Y j y i * K.H.Y k y l ∂sphereMeasure R =
      if (⟨j,i⟩ : Modes) = ⟨k,l⟩ then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp h
    rw [eq_of_heq h]
    simpa only [sq] using K.mode_norm j l
  rename_i hne
  have h := K.complete _ (K.lp j i)
  rw [K.mode_norm] at h
  let c := fun k l => K.H.coord (fun y => K.H.Y j y i) k l
  have hself : c j i = 1 := by
    have := K.mode_norm j i
    simpa only [c,Harmonics.coord,sq] using this
  have h1 : 1 ≤ ∑ l, c j l^2 := by
    have := Finset.single_le_sum (f := fun l => c j l^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [hself] using this
  change c k l = 0
  by_cases hk : k = j
  · subst hk
    have h2 : ∑ l, c k l^2 ≤ 1 := by
      have := h.summable.le_tsum k (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rwa [h.tsum_eq] at this
    have hl : l ≠ i := by rintro rfl; exact hne rfl
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i,l})
      (f := fun l => c k l^2) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hl.symm,hself] at h3
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm (by linarith) (sq_nonneg _))
  · have h2 := h.summable.sum_le_tsum {j,k} (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Finset.sum_pair (Ne.symm hk),h.tsum_eq] at h2
    have h3 := Finset.single_le_sum (f := fun l => c k l^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm (by linarith) (sq_nonneg _))

/-- The projection kernel of degree j. -/
def proj (j : ℕ) (x y : Sphere3 R) := ∑ i, K.H.Y j x i * K.H.Y j y i

theorem proj_bound (j : ℕ) (x y : Sphere3 R) : |K.proj j x y| ≤ intensity R j := by
  have hr := K.rpos
  have hi : 0 ≤ intensity R j := by unfold intensity; positivity
  rw [proj,K.H.addition,abs_mul,abs_of_nonneg hi]
  exact mul_le_of_le_one_right hi (K.H.p_bound hr x y j)

theorem proj_cont (j : ℕ) : Continuous (fun p : Sphere3 R × Sphere3 R => K.proj j p.1 p.2) :=
  continuous_finsetSum _ fun i _ =>
    ((K.continuous j i).comp continuous_fst).mul ((K.continuous j i).comp continuous_snd)

def zonal (b : ℕ → ℝ) (x y : Sphere3 R) := ∑' j, b j * K.proj j x y

variable {b : ℕ → ℝ} (hb : Summable fun j => |b j| * intensity R j)
include hb

theorem zonal_term (j : ℕ) (x y : Sphere3 R) : ‖b j * K.proj j x y‖ ≤ |b j| * intensity R j := by
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (K.proj_bound j x y) (abs_nonneg _)

theorem zonal_cont : Continuous (fun p : Sphere3 R × Sphere3 R => K.zonal b p.1 p.2) :=
  continuous_tsum (fun j => (K.proj_cont j).const_mul (b j)) hb
    fun j p => K.zonal_term hb j p.1 p.2

theorem zonal_bound (x y : Sphere3 R) : |K.zonal b x y| ≤ ∑' j, |b j| * intensity R j :=
  tsum_of_norm_bounded hb.hasSum fun j => K.zonal_term hb j x y

theorem zonal_lp (x : Sphere3 R) : MemLp (K.zonal b x) 2 (sphereMeasure R) := by
  have hc : Continuous (K.zonal b x) := (K.zonal_cont hb).comp (Continuous.prodMk_right x)
  exact MemLp.of_bound hc.aestronglyMeasurable _ (ae_of_all _ fun y => K.zonal_bound hb x y)

theorem zonal_coord (x : Sphere3 R) (k : ℕ) (l : Fin (2*k+1)) :
    ∫ y, K.zonal b x y * K.H.Y k y l ∂sphereMeasure R = b k * K.H.Y k x l := by
  let f := fun j y => b j * K.proj j x y * K.H.Y k y l
  have hp (j) : MemLp (fun y => b j * K.proj j x y) 2 (sphereMeasure R) :=
    MemLp.of_bound (((K.proj_cont j).comp (Continuous.prodMk_right x)).const_mul _).aestronglyMeasurable
      _ (ae_of_all _ fun y => K.zonal_term hb j x y)
  have hi (j) : Integrable (f j) (sphereMeasure R) := (hp j).integrable_mul (K.lp k l)
  have hY : Integrable (fun y => ‖K.H.Y k y l‖) (sphereMeasure R) :=
    ((K.lp k l).integrable (by norm_num)).norm
  have hs : Summable (fun j => ∫ y, ‖f j y‖ ∂sphereMeasure R) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
      (hb.mul_right (∫ y, ‖K.H.Y k y l‖ ∂sphereMeasure R))
    rw [← integral_const_mul]
    refine integral_mono (hi j).norm (hY.const_mul _) fun y => ?_
    dsimp only [f]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (K.zonal_term hb j x y) (norm_nonneg _)
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have he : ∀ y, ∑' j, f j y = K.zonal b x y * K.H.Y k y l := fun y => tsum_mul_right
  simp only [he] at h
  rw [← h.tsum_eq]
  have hj (j) : ∫ y, f j y ∂sphereMeasure R = if j = k then b k * K.H.Y k x l else 0 := by
    have h1 : f j = fun y => ∑ i, b j * K.H.Y j x i * (K.H.Y j y i * K.H.Y k y l) := by
      funext y
      simp only [f,proj,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1,integral_finsetSum _ fun i _ => (K.mode_product j k i l).const_mul _]
    simp only [integral_const_mul,K.mode_ortho]
    by_cases hjk : j = k
    · subst hjk
      simp
    · rw [ite_eq_right hjk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (fun h => hjk (Sigma.mk.inj_iff.mp h).1),mul_zero]
  simp only [hj,tsum_ite_eq]

theorem zonal_diag (x : Sphere3 R) : K.zonal b x x = ∑' j, b j * intensity R j :=
  tsum_congr fun j => by rw [proj]; simp only [← sq,K.H.norm]

theorem zonal_square (x : Sphere3 R) :
    ∫ y, K.zonal b x y^2 ∂sphereMeasure R = ∑' j, b j^2 * intensity R j := by
  rw [← (K.complete _ (K.zonal_lp hb x)).tsum_eq]
  refine tsum_congr fun j => ?_
  have h (i) : K.H.coord (K.zonal b x) j i = b j * K.H.Y j x i := K.zonal_coord hb x j i
  simp only [h,mul_pow,← Finset.mul_sum,K.H.norm]

omit hb

theorem freq_one (j : ℕ) : 1 ≤ cylinderFreq R j := one_le_sqrt.mpr (one_le_cylinderFreqSq R j)

include K in
theorem base_sum : Summable fun j => intensity R j / cylinderFreq R j^3 := by
  have hr := K.rpos
  refine ((summable_resolvent_row_spectral K.radius).mul_left (1/(4*π*R^2))).congr fun j => ?_
  have he : (cylinderFreq R j)^3 = (cylinderFreqSq R j)^((3:ℝ)/2) := by
    rw [cylinderFreq,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast
      (zero_le_one.trans (one_le_cylinderFreqSq R j))]
    norm_num
  rw [he]
  unfold intensity cylinderFreqSq
  ring

include K in
theorem coef_sum {g : ℝ → ℝ} {t : ℝ} (h0 : ∀ w, 1 ≤ w → 0 ≤ g w)
    (h : ∀ w, 1 ≤ w → g w * w^3 ≤ 48/t^3) :
    Summable (fun j => |g (cylinderFreq R j)| * intensity R j) ∧
    ∑' j, |g (cylinderFreq R j)| * intensity R j ≤
      48/t^3 * ∑' j, intensity R j / cylinderFreq R j^3 := by
  have hr := K.rpos
  have hs := K.base_sum.mul_left (48/t^3)
  have hle (j : ℕ) : |g (cylinderFreq R j)| * intensity R j ≤
      48/t^3 * (intensity R j / cylinderFreq R j^3) := by
    have hw : 1 ≤ cylinderFreq R j := freq_one j
    have hi : 0 ≤ intensity R j := by unfold intensity; positivity
    have hp : 0 < cylinderFreq R j^3 := by positivity
    rw [abs_of_nonneg (h0 _ hw),mul_div_assoc',le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right (h _ hw) hi]
  have h1 := Summable.of_nonneg_of_le (fun j => by
    have : 0 ≤ intensity R j := by unfold intensity; positivity
    positivity) hle hs
  exact ⟨h1,(h1.tsum_le_tsum hle hs).trans_eq tsum_mul_left⟩

def far (R t : ℝ) (j : ℕ) := lineGreenKernel (cylinderFreq R j) t
def halfFar (R t : ℝ) (j : ℕ) := root t (cylinderFreq R j)

include K in
theorem far_sum {t : ℝ} (ht : 0 < t) :
    Summable (fun j => |far R t j| * intensity R j) ∧
    ∑' j, |far R t j| * intensity R j ≤
      48/t^3 * ∑' j, intensity R j / cylinderFreq R j^3 :=
  K.coef_sum (g := fun w => lineGreenKernel w t) (fun w hw => (green_pos t (by linarith)).le)
    fun w hw => green_cube ht hw

include K in
theorem half_sum {t : ℝ} (ht : 0 < t) :
    Summable (fun j => |halfFar R t j| * intensity R j) :=
  (K.coef_sum (g := root t) (fun w hw => (root_pos (by linarith)).le)
    fun w hw => root_cube ht hw).1

/-- The Fourier coefficients of a row hold at every time different from the first point. -/
theorem modes_all (p : Cyl R) {t : ℝ} (ht : t ≠ p.1) (j : ℕ) (i : Fin (2*j+1)) :
    ∫ y, K.C p (t,y) * K.H.Y j y i ∂sphereMeasure R =
      lineGreenKernel (cylinderFreq R j) (t-p.1) * K.H.Y j p.2 i := by
  let I := fun t => ∫ y, K.C p (t,y) * K.H.Y j y i ∂sphereMeasure R
  let W := fun t => K.H.wave p j t i
  let U : Set ℝ := {p.1}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hW : Continuous W := by unfold W Harmonics.wave lineGreenKernel; fun_prop
  have hI : ContinuousOn I U := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU s hs
    let V := Metric.closedBall s (δ/2)
    have hV : V ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hc : ContinuousOn (K.C p) (V ×ˢ univ) := by
      intro q hq
      refine (K.away p q ?_).continuousWithinAt
      rintro rfl
      exact hV hq.1 rfl
    obtain ⟨M,hM⟩ := ((isCompact_closedBall s (δ/2)).prod isCompact_univ).exists_bound_of_continuousOn hc
    have hn : ∀ᶠ r in 𝓝 s, r ∈ V := Metric.closedBall_mem_nhds s (by linarith)
    refine continuousAt_of_dominated (bound := fun y => M*‖K.H.Y j y i‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun r =>
        (((K.meas p).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
          (K.lp j i).aestronglyMeasurable
    · filter_upwards [hn] with r hr
      refine ae_of_all _ fun y => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM (r,y) ⟨hr,mem_univ _⟩) (norm_nonneg _)
    · exact ((K.lp j i).integrable (by norm_num)).norm.const_mul M
    · refine ae_of_all _ fun y => ?_
      have hne : p ≠ (s,y) := by rintro rfl; exact hs rfl
      have h1 : ContinuousAt (fun r : ℝ => K.C p (r,y)) s :=
        (K.away p (s,y) hne).comp (f := fun r : ℝ => (r,y)) (by fun_prop)
      exact h1.mul continuousAt_const
  have hae : I =ᵐ[volume.restrict U] W := by
    refine ae_restrict_of_ae ?_
    filter_upwards [K.modes p] with s hs
    exact hs.2 j i
  exact Measure.eqOn_open_of_ae_eq hae hU hI hW.continuousOn ht

theorem row_cont (p : Cyl R) {t : ℝ} (ht : t ≠ p.1) : Continuous fun y => K.C p (t,y) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hne : p ≠ (t,y) := by rintro rfl; exact ht rfl
  exact (K.away p (t,y) hne).comp (f := fun y => (t,y)) (by fun_prop)

theorem row_lp (p : Cyl R) {t : ℝ} (ht : t ≠ p.1) :
    MemLp (fun y => K.C p (t,y)) 2 (sphereMeasure R) :=
  (K.row_cont p ht).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The resolvent off its first time is the zonal series. -/
theorem resolvent_series (p : Cyl R) {t : ℝ} (ht : t ≠ p.1) (y : Sphere3 R) :
    K.C p (t,y) = K.zonal (far R |t-p.1|) p.2 y := by
  have h0 : 0 < |t-p.1| := abs_pos.mpr (sub_ne_zero.mpr ht)
  have hs := (K.far_sum h0).1
  have h1 := K.row_lp p ht
  have h2 := K.zonal_lp hs p.2
  have hc := K.complete _ (h1.sub h2)
  have hz (j i) : K.H.coord ((fun y => K.C p (t,y)) - K.zonal (far R |t-p.1|) p.2) j i = 0 := by
    have e1 := K.modes_all p ht j i
    have e2 := K.zonal_coord hs p.2 j i
    simp only [Harmonics.coord,Pi.sub_apply,sub_mul]
    refine (integral_sub (h1.integrable_mul (K.lp j i)) (h2.integrable_mul (K.lp j i))).trans ?_
    change (∫ y, K.C p (t,y) * K.H.Y j y i ∂sphereMeasure R) -
      (∫ y, K.zonal (far R |t-p.1|) p.2 y * K.H.Y j y i ∂sphereMeasure R) = 0
    rw [e1,e2,far,lineGreenKernel,lineGreenKernel,abs_abs,sub_self]
  simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero] at hc
  have h3 := hc.unique hasSum_zero
  have h4 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (h1.sub h2).integrable_sq).mp h3
  have h5 : (fun y => K.C p (t,y)) =ᵐ[sphereMeasure R] K.zonal (far R |t-p.1|) p.2 := by
    filter_upwards [h4] with y hy
    exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy)
  have := K.open_pos
  exact congrFun ((K.row_cont p ht).ae_eq_iff_eq _
    ((K.zonal_cont hs).comp (Continuous.prodMk_right p.2)) |>.mp h5) y

def total (R : ℝ) := ∑' j, intensity R j / cylinderFreq R j^3

/-- Pointwise bound away from the first time. -/
theorem resolvent_far (p : Cyl R) {t : ℝ} (ht : t ≠ p.1) (y : Sphere3 R) :
    K.C p (t,y) ≤ 48/|t-p.1|^3 * total R := by
  have h0 : 0 < |t-p.1| := abs_pos.mpr (sub_ne_zero.mpr ht)
  rw [K.resolvent_series p ht]
  exact ((le_abs_self _).trans (K.zonal_bound (K.far_sum h0).1 _ _)).trans (K.far_sum h0).2

end Ordered.FiniteParts.Flux.Resolution
end
