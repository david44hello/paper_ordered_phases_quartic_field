-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingImages
public import Mathlib.Data.Finset.Functor

/-! Diagonals of the nonzero images. Each is the square of a half function, so its diagonal converges in L¹. The limits are constants, and the far images are summable uniformly in the mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal
namespace Ordered.Charts.Physical
open FiniteParts FiniteParts.Flux Curvature Singular RingModes AxisCells Square RingScalar

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)

/-- The value of a nonzero image at coinciding points. It does not depend on the point. -/
def trace (l : ℤ) := ∑' j, lineGreenKernel (cylinderFreq P.R j) (|(l:ℝ)| * P.period) * intensity P.R j

theorem image_trace {l : ℤ} (hl : l ≠ 0) (x : Coordinates) : P.image a K l x x = P.trace l := by
  have hT := P.period_pos
  have h0 : (l:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
  have hne : P.clock x + l*P.period ≠ P.clock x := by
    intro h
    have : (l:ℝ)*P.period = 0 := by linarith
    exact (mul_ne_zero h0 hT.ne') this
  have h := K.resolvent_series (P.ringPoint a x) (t := P.clock x + l*P.period) hne (P.orient a x.2)
  have he : |P.clock x + l*P.period - (P.ringPoint a x).1| = |(l:ℝ)| * P.period := by
    change |P.clock x + l*P.period - P.clock x| = _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hT]
  rw [he] at h
  have hp : 0 < |(l:ℝ)| * P.period := mul_pos (abs_pos.mpr h0) hT
  exact h.trans (K.zonal_diag (K.far_sum hp).1 _)

theorem trace_nonneg (l : ℤ) : 0 ≤ P.trace l := by
  have hr := P.radius_pos
  refine tsum_nonneg fun j => ?_
  have h1 : 0 < cylinderFreq P.R j := cylinderFreq_pos _ _
  have h2 : 0 ≤ intensity P.R j := by unfold intensity; positivity
  exact mul_nonneg (green_pos _ h1).le h2

include a K in
theorem trace_far {l : ℤ} (hl : 2 ≤ |l|) : P.trace l ≤ P.farBound * (1/(l:ℝ)^2) := by
  have h0 : l ≠ 0 := by rintro rfl; simp at hl
  rw [← P.image_trace a K h0 0]
  exact P.image_far a K hl _ _

/-- The half function of a row, as a kernel on the box. -/
theorem half_acts {τ : ℝ} (hτ : 0 < τ) : Spectral.Acts (P.ringFrame a K)
    (fun w : Angles × Angles => K.zonal (Resolution.halfFar P.R τ) (P.orient a w.1) (P.orient a w.2))
    (fun k => root τ (cylinderFreq P.R k.1)) := by
  have hs := K.half_sum hτ
  refine ae_of_all _ fun z => ⟨?_,fun k => ?_⟩
  · exact (K.zonal_lp hs (P.orient a z)).comp_measurePreserving (P.orient_preserving a)
  · refine Eq.trans ?_ (K.zonal_coord hs (P.orient a z) k.1 k.2)
    have hc : Continuous (K.zonal (Resolution.halfFar P.R τ) (P.orient a z)) :=
      (K.zonal_cont hs).comp (Continuous.prodMk_right _)
    have h2 := integral_map (μ := P.angleMeasure) (P.orient_measurable a).aemeasurable
      (f := fun y => K.zonal (Resolution.halfFar P.R τ) (P.orient a z) y * K.H.Y k.1 y k.2)
      ((hc.measurable.mul (K.continuous k.1 k.2).measurable).aestronglyMeasurable)
    rw [(P.orient_preserving a).map_eq] at h2
    exact h2.symm

theorem half_square {τ : ℝ} (hτ : 0 < τ) (z : Angles) :
    ∫ z', K.zonal (Resolution.halfFar P.R τ) (P.orient a z) (P.orient a z') *
      K.zonal (Resolution.halfFar P.R τ) (P.orient a z) (P.orient a z') ∂P.angleMeasure =
      ∑' j, lineGreenKernel (cylinderFreq P.R j) τ * intensity P.R j := by
  have hs := K.half_sum hτ
  have hc : Continuous (K.zonal (Resolution.halfFar P.R τ) (P.orient a z)) :=
    (K.zonal_cont hs).comp (Continuous.prodMk_right _)
  have h2 := integral_map (μ := P.angleMeasure) (P.orient_measurable a).aemeasurable
    (f := fun y => K.zonal (Resolution.halfFar P.R τ) (P.orient a z) y^2)
    (hc.measurable.pow_const 2).aestronglyMeasurable
  rw [(P.orient_preserving a).map_eq,K.zonal_square hs] at h2
  simp only [← sq]
  refine h2.symm.trans (tsum_congr fun j => ?_)
  have hw : 0 < cylinderFreq P.R j := cylinderFreq_pos _ _
  rw [Resolution.halfFar,root_sq hτ hw]

def off (l : ℤ) := if l = 0 then 0 else P.trace l
def offAt (n m N : ℕ) [NeZero m] [NeZero N] (y : RingSites n m N) (l : ℤ) :=
  if l = 0 then 0 else P.ringImage n m N l y y

theorem tail_sum {f b : ℤ → ℝ} (J : Finset ℤ) (h0 : ∀ l, 0 ≤ f l) (hf : Summable f)
    (h : ∀ l ∉ J, f l ≤ b l) (hb : Summable b) :
    |(∑' l, f l) - ∑ l ∈ J, f l| ≤ (∑' l, b l) - ∑ l ∈ J, b l := by
  have h1 := hf.sum_add_tsum_compl (s := J)
  have h2 := hb.sum_add_tsum_compl (s := J)
  have h3 : ∑' l : ↥((J : Set ℤ)ᶜ), f l ≤ ∑' l : ↥((J : Set ℤ)ᶜ), b l :=
    (hf.subtype _).tsum_le_tsum (fun l => h l l.2) (hb.subtype _)
  have h4 : 0 ≤ ∑' l : ↥((J : Set ℤ)ᶜ), f l := tsum_nonneg fun l => h0 l
  rw [← h1,← h2,add_sub_cancel_left,add_sub_cancel_left,abs_of_nonneg h4]
  exact h3

variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
variable (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S)
  {n m N : ℕ → ℕ} [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)]
  (hn : ∀ r, 2 ≤ n r) (hn' : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
  (hN : Tendsto N atTop atTop) (hN2 : ∀ r, 2 ≤ N r)
include hS hn hn' hm hN hN2

include a K in
/-- The diagonal of one function at a fixed positive distance. -/
theorem diagonal_limit {τ : ℝ} (hτ : 0 < τ) :
    Converges P.angleMeasure (fun r z => P.specAt hn (m := m)
      (fun r w => Longitude.line (P.period/(N r)) w τ) r (z,z))
      (fun _ => ∑' j, lineGreenKernel (cylinderFreq P.R j) τ * intensity P.R j) := by
  have hs := K.half_sum hτ
  let F := fun w : Angles × Angles =>
    K.zonal (Resolution.halfFar P.R τ) (P.orient a w.1) (P.orient a w.2)
  have mF : Measurable F := (K.zonal_cont hs).measurable.comp
    (((P.orient_measurable a).comp measurable_fst).prodMk ((P.orient_measurable a).comp measurable_snd))
  have hF : MemLp F 2 (P.angleMeasure.prod P.angleMeasure) :=
    MemLp.of_bound mF.aestronglyMeasurable _ (ae_of_all _ fun w => K.zonal_bound hs _ _)
  have h := P.function_strong a K hℓ hT S hS hn hn' hm hN hN2 (g := root τ)
    (gr := fun r w => √(Longitude.line (P.period/(N r)) w τ)) (L := cap τ) (cap_pos hτ).le
    (fun u w hu hw => root_compare hτ hu hw)
    (fun w hw => weight_bound hτ hw (root_pos (by linarith)).le (root_cube hτ hw))
    (fun δ hδ => by
      filter_upwards [line_uniform (fun r => P.step_pos (N r))
        (P.step_limit hℓ hT S hS hn hn' hm hN) hτ (tendsto_const_nhds (x := τ))
        (show 0 < δ^2 by positivity)] with r hr w hw
      have h0 : 0 < w := by linarith
      have h1 := hr w hw
      have h2 : root τ w = √(lineGreenKernel w τ) := by
        rw [← root_sq hτ h0,sqrt_sq (root_pos h0).le]
      rw [h2]
      refine abs_le_of_sq_le_sq' ?_ hδ.le |>.2
      rw [mul_pow,sq_abs]
      have h3 := line_nonneg (e := P.period/(N r)) h0 τ
      have h4 := (green_pos τ h0).le
      have h5 : (√(Longitude.line (P.period/(N r)) w τ) - √(lineGreenKernel w τ))^2 ≤
          |Longitude.line (P.period/(N r)) w τ - lineGreenKernel w τ| := by
        rw [← sq_abs,sq]
        have h6 : |√(Longitude.line (P.period/(N r)) w τ) - √(lineGreenKernel w τ)| ≤
            √(Longitude.line (P.period/(N r)) w τ) + √(lineGreenKernel w τ) := by
          rw [abs_le]
          constructor <;> linarith [sqrt_nonneg (Longitude.line (P.period/(N r)) w τ),
            sqrt_nonneg (lineGreenKernel w τ)]
        have h7 := mul_le_mul_of_nonneg_left h6
          (abs_nonneg (√(Longitude.line (P.period/(N r)) w τ) - √(lineGreenKernel w τ)))
        refine h7.trans (le_of_eq ?_)
        have h8 : 0 ≤ √(Longitude.line (P.period/(N r)) w τ) + √(lineGreenKernel w τ) := by positivity
        rw [← abs_of_nonneg h8,← abs_mul]
        congr 1
        nlinarith [sq_sqrt h3,sq_sqrt h4]
      calc
        _ ≤ (w^2)^2 * |Longitude.line (P.period/(N r)) w τ - lineGreenKernel w τ| :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ δ^2 := by rw [← pow_mul]; exact h1)
    mF hF (P.half_acts a K hτ)
  have h2 := ((h.prod h).rows).conv one_ne_zero
  refine h2.congr (fun r z => ?_) (fun z => P.half_square a K hτ z)
  refine (Spectral.spec_square (P.ringSystem (hn r) (m r)) _ z).trans ?_
  unfold specAt Spectral.spec
  refine Finset.sum_congr rfl fun α _ => ?_
  have h0 := frequency_pos P.radius_pos (hn r) α
  exact congrArg (fun q => q * _ * _) (sq_sqrt (line_nonneg h0 _))

include a K in
/-- The sum of the nonzero images on the diagonal converges to a constant. -/
theorem images_limit :
    let ν := P.coordMeasure (P.smoothFactor ℓ hℓ hT)
    Converges ν (fun r x => ∑' l, P.offAt (n r) (m r) (N r) (P.label (n r) (m r) (N r) x) l)
      (fun _ => ∑' l, P.off l) := by
  intro ν
  let F := P.smoothFactor ℓ hℓ hT
  let Q := fun r => P.partition hℓ hT (n r) (m r) (N r)
  obtain ⟨B,hB0,hB⟩ := P.image_tail
  let b := fun l : ℤ => (B + P.farBound) * (1/(l:ℝ)^2)
  have hb : Summable b := (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
  have hfb := P.farBound_nonneg
  have hone (l : ℤ) : Converges ν (fun r x => P.offAt (n r) (m r) (N r) (P.label (n r) (m r) (N r) x) l)
      (fun _ => P.off l) := by
    by_cases hl : l = 0
    · subst hl
      refine (Converges.const ν 0).congr (fun r x => ?_) (fun x => ?_) <;> simp [off,offAt]
    have h0 : 0 < |(l:ℝ)| * P.period := mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hl)) P.period_pos
    have h := P.diagonal_limit a K hℓ hT S hS hn hn' hm hN hN2 h0
    have h2 : Converges ν (fun r x => P.specAt hn (m := m) (fun r w => Longitude.line (P.period/(N r)) w
        (|(l:ℝ)| * P.period)) r (x.2,x.2)) (fun _ => P.trace l) := by
      refine ⟨fun r => (h.meas r).comp measurable_snd,fun ε hε => ?_⟩
      have h3 := ENNReal.Tendsto.const_mul (a := P.clockMeasure F univ) (h.lim ε hε)
        (.inr (measure_ne_top _ _))
      rw [mul_zero] at h3
      refine h3.congr fun r => ?_
      rw [← Measure.prod_prod]
      change ν _ = ν _
      congr 1
      ext x
      simp only [mem_prod,mem_univ,true_and]
      rfl
    refine h2.congr (fun r x => ?_) (fun x => by simp [off,hl])
    rw [offAt,ite_eq_right hl,P.ringImage_spectral (hn r)]
    have h4 : (raw (P.label (n r) (m r) (N r) x) (P.label (n r) (m r) (N r) x) l : ℝ) *
        (P.period/(N r)) = l*P.period := by rw [P.raw_step,sub_self,zero_add]
    rw [h4]
    have h5 (w : ℝ) : Longitude.line (P.period/(N r)) w (l*P.period) =
        Longitude.line (P.period/(N r)) w (|(l:ℝ)| * P.period) := by
      rw [line_abs,abs_mul,abs_of_pos P.period_pos]
    simp only [h5]
    rfl
  have hs (r) (y : RingSites (n r) (m r) (N r)) : Summable (P.offAt (n r) (m r) (N r) y) := by
    refine (P.image_periodic (hn r) (hN2 r) (m r) y y).summable.of_nonneg_of_le (fun l => ?_)
      (fun l => ?_)
    · unfold offAt; split_ifs
      · exact le_rfl
      · exact P.image_nonneg (hn r) _ _ _ _ _
    · unfold offAt; split_ifs
      · exact P.image_nonneg (hn r) _ _ _ _ _
      · exact le_rfl
  have hn1 (r) (y : RingSites (n r) (m r) (N r)) (l) : 0 ≤ P.offAt (n r) (m r) (N r) y l := by
    unfold offAt; split_ifs
    · exact le_rfl
    · exact P.image_nonneg (hn r) _ _ _ _ _
  have hn2 (l) : 0 ≤ P.off l := by
    unfold off; split_ifs
    · exact le_rfl
    · exact P.trace_nonneg l
  have hb1 (r) (y : RingSites (n r) (m r) (N r)) (l : ℤ) (hl : 2 ≤ |l|) :
      P.offAt (n r) (m r) (N r) y l ≤ b l := by
    have h0 : l ≠ 0 := by rintro rfl; simp at hl
    rw [offAt,ite_eq_right h0]
    refine (hB (n r) (m r) (N r) (hn r) (hN2 r) y y l hl).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hb2 (l : ℤ) (hl : 2 ≤ |l|) : P.off l ≤ b l := by
    have h0 : l ≠ 0 := by rintro rfl; simp at hl
    rw [off,ite_eq_right h0]
    exact (P.trace_far a K hl).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hso : Summable P.off := by
    refine (Finset.summable_compl_iff near).mp ?_
    exact Summable.of_nonneg_of_le (fun m => hn2 m) (fun m => hb2 m (near_mem m.2)) (hb.subtype _)
  refine Converges.remove_tail (fun r => (Q r).step fun y => ∑' l, P.offAt (n r) (m r) (N r) y l) ?_
  intro η hη
  obtain ⟨J₀,hJ₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hb.hasSum η hη)
  let J := J₀ ∪ near
  have hJ : (∑' l, b l) - ∑ l ∈ J, b l ≤ η := by
    have h := hJ₀ J Finset.subset_union_left
    rw [Real.dist_eq,abs_sub_comm] at h
    exact ((le_abs_self _).trans_lt h).le
  have hout (l) (hl : l ∉ J) : 2 ≤ |l| := near_mem fun h => hl (Finset.mem_union_right _ h)
  have hfin : ∀ T : Finset ℤ, Converges ν
      (fun r x => ∑ l ∈ T, P.offAt (n r) (m r) (N r) (P.label (n r) (m r) (N r) x) l)
      (fun _ => ∑ l ∈ T, P.off l) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using Converges.const ν 0
    | insert l T hl ih =>
      refine ((hone l).add ih).congr (fun r x => ?_) (fun x => ?_) <;> rw [Finset.sum_insert hl]
  refine ⟨_,_,(hfin J).lim,Eventually.of_forall fun r x => ?_,fun x => ?_⟩
  · exact (tail_sum J (hn1 r _) (hs r _) (fun l hl => hb1 r _ l (hout l hl)) hb).trans hJ
  · exact (tail_sum J hn2 hso (fun l hl => hb2 l (hout l hl)) hb).trans hJ

end Ordered.Charts.Physical
end
