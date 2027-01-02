-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingSphere
public import Ordered.Proofs.LatitudeGeoRingZonal

/-! The cylinder resolvent summed over all periods. It is square integrable on the box, symmetric, and inverts the cylinder operator on products of a periodic function and a harmonic. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal
namespace Ordered.Charts.Physical
open FiniteParts FiniteParts.Flux Curvature Singular

section Unfold
variable {S : Type*} [MeasurableSpace S] {σ : Measure S} [SFinite σ] {T : ℝ}

def translate (T : ℝ) (m : ℤ) : ℝ × S ≃ᵐ ℝ × S :=
  (MeasurableEquiv.addRight ((m:ℝ)*T)).prodCongr (MeasurableEquiv.refl S)

theorem translate_preserving (T : ℝ) (m : ℤ) : MeasurePreserving (translate (S := S) T m)
    ((volume.restrict (Ico 0 T)).prod σ)
    ((volume.prod σ).restrict (Ico ((m:ℝ)*T) (((m:ℝ)+1)*T) ×ˢ univ)) := by
  rw [← Measure.prod_restrict,Measure.restrict_univ]
  have h := (measurePreserving_add_right (volume : Measure ℝ) ((m:ℝ)*T)).restrict_preimage
    (measurableSet_Ico (a := (m:ℝ)*T) (b := ((m:ℝ)+1)*T))
  have he : (fun x : ℝ => x + (m:ℝ)*T) ⁻¹' Ico ((m:ℝ)*T) (((m:ℝ)+1)*T) = Ico 0 T := by
    ext x
    simp only [mem_preimage,mem_Ico]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [he] at h
  exact h.prod (MeasurePreserving.id σ)

/-- Integrate over the line period by period. -/
theorem unfold_sum (hT : 0 < T) {g : ℝ × S → ℝ} (hg : Integrable g (volume.prod σ)) :
    (∀ m : ℤ, Integrable (fun q : ℝ × S => g (q.1+m*T,q.2)) ((volume.restrict (Ico 0 T)).prod σ)) ∧
    HasSum (fun m : ℤ => ∫ q : ℝ × S, g (q.1+m*T,q.2) ∂(volume.restrict (Ico 0 T)).prod σ)
      (∫ q, g q ∂volume.prod σ) := by
  let A := fun m : ℤ => Ico ((m:ℝ)*T) (((m:ℝ)+1)*T) ×ˢ (univ : Set S)
  have hA (m) : MeasurableSet (A m) := measurableSet_Ico.prod MeasurableSet.univ
  have hu : ⋃ m, A m = univ := by
    refine eq_univ_of_forall fun q => mem_iUnion.mpr ⟨⌊q.1/T⌋,⟨?_,?_⟩,mem_univ _⟩
    · exact (le_div_iff₀ hT).mp (Int.floor_le _)
    · exact (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro m k hmk
    refine Set.disjoint_left.mpr fun q hq hq' => hmk ?_
    have h1 := hq.1
    have h2 := hq'.1
    have e1 : (m:ℝ) < k+1 := lt_of_mul_lt_mul_right (h1.1.trans_lt h2.2) hT.le
    have e2 : (k:ℝ) < m+1 := lt_of_mul_lt_mul_right (h2.1.trans_lt h1.2) hT.le
    have e1' : m < k+1 := by exact_mod_cast e1
    have e2' : k < m+1 := by exact_mod_cast e2
    omega
  refine ⟨fun m => ?_,?_⟩
  · exact (translate_preserving T m).integrable_comp_of_integrable hg.integrableOn
  · have h := hasSum_integral_iUnion hA hd (hg.integrableOn (s := ⋃ m, A m))
    rw [hu,Measure.restrict_univ] at h
    refine h.congr_fun fun m => ?_
    exact (translate_preserving T m).integral_comp (translate T m).measurableEmbedding g

theorem unfold_tsum (hT : 0 < T) {g : ℝ × S → ℝ} (hg : Integrable g (volume.prod σ)) :
    ∫ q : ℝ × S, ∑' m : ℤ, g (q.1+m*T,q.2) ∂(volume.restrict (Ico 0 T)).prod σ =
      ∫ q, g q ∂volume.prod σ := by
  have h := unfold_sum hT hg
  exact (hasSum_integral_of_summable_integral_norm h.1 (unfold_sum hT hg.norm).2.summable).unique h.2

end Unfold

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)

/-- The box with the volume of the cylinder. -/
def boxMeasure : Measure Coordinates := (volume.restrict (Ico 0 P.period)).prod P.angleMeasure

instance : IsFiniteMeasure P.boxMeasure := by unfold boxMeasure; infer_instance

/-- The point of the cylinder with given coordinates. -/
def ringPoint (x : Coordinates) : Cyl P.R := (P.clock x,P.orient a x.2)

theorem point_measurable : Measurable (P.ringPoint a) :=
  ((AxisCells.rep_measurable _).comp measurable_fst).prodMk
    ((P.orient_measurable a).comp measurable_snd)

theorem image_point (m : ℤ) (x y : Coordinates) : P.image a K m x y =
    K.C (P.ringPoint a x) ((P.ringPoint a y).1 + m*P.period,(P.ringPoint a y).2) := rfl

theorem point_preserving : MeasurePreserving (P.ringPoint a) P.boxMeasure
    ((volume.restrict (Ico 0 P.period)).prod (sphereMeasure P.R)) := by
  have h : MeasurePreserving (AxisCells.rep P.period) (volume.restrict (Ico 0 P.period))
      (volume.restrict (Ico 0 P.period)) := by
    refine ⟨AxisCells.rep_measurable _,?_⟩
    have he : AxisCells.rep P.period =ᵐ[volume.restrict (Ico 0 P.period)] id := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      exact AxisCells.rep_eq ht
    rw [Measure.map_congr he,Measure.map_id]
  exact h.prod (P.orient_preserving a)

def per (x y : Coordinates) := ∑' m : ℤ, P.image a K m x y

theorem clock_mem (x : Coordinates) : P.clock x ∈ Ico 0 P.period := AxisCells.rep_mem P.period_pos _

theorem image_measurable (m : ℤ) :
    Measurable (fun p : Coordinates × Coordinates => P.image a K m p.1 p.2) := by
  have h := P.point_measurable a
  exact K.joint.comp ((h.comp measurable_fst).prodMk
    (((h.comp measurable_snd).fst.add_const _).prodMk (h.comp measurable_snd).snd))

theorem image_pos (m : ℤ) (x y : Coordinates) : 0 ≤ P.image a K m x y := K.positive _ _

def farBound := 48*8/P.period^3 * Resolution.total P.R

theorem total_nonneg : 0 ≤ Resolution.total P.R := by
  have hr := P.radius_pos
  refine tsum_nonneg fun j => ?_
  have h1 : 1 ≤ cylinderFreq P.R j := Resolution.freq_one j
  have : 0 ≤ intensity P.R j := by unfold intensity; positivity
  positivity

theorem farBound_nonneg : 0 ≤ P.farBound := by
  have := P.total_nonneg
  have := P.period_pos
  unfold farBound
  positivity

/-- An image at least two periods away in the index. -/
theorem image_far {m : ℤ} (hm : 2 ≤ |m|) (x y : Coordinates) :
    P.image a K m x y ≤ P.farBound * (1/(m:ℝ)^2) := by
  have hT := P.period_pos
  have hx := P.clock_mem x
  have hy := P.clock_mem y
  have hm' : (2:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast hm
  have hd : |(m:ℝ)| * P.period/2 ≤ |P.clock y + m*P.period - P.clock x| := by
    have h1 : |(m:ℝ)*P.period| = |(m:ℝ)| * P.period := by rw [abs_mul,abs_of_pos hT]
    have h2 := abs_sub_abs_le_abs_sub ((m:ℝ)*P.period) (P.clock x - P.clock y)
    have h3 : |P.clock x - P.clock y| ≤ P.period := by
      rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    rw [show P.clock y + m*P.period - P.clock x = m*P.period - (P.clock x - P.clock y) by ring]
    nlinarith
  have hpos : 0 < |(m:ℝ)| * P.period/2 := by positivity
  have hne : P.clock y + m*P.period ≠ P.clock x := by
    intro h
    rw [h,sub_self,abs_zero] at hd
    linarith
  have h := K.resolvent_far (P.ringPoint a x) (t := P.clock y + m*P.period) hne (P.orient a y.2)
  refine h.trans ?_
  have hz := P.total_nonneg
  change 48/|P.clock y + m*P.period - P.clock x|^3 * _ ≤ _
  have h4 : 48/|P.clock y + m*P.period - P.clock x|^3 ≤ 48*8/P.period^3*(1/(m:ℝ)^2) := by
    have h5 := pow_le_pow_left₀ hpos.le hd 3
    have h6 : (m:ℝ)^2 ≤ |(m:ℝ)|^3 := by
      rw [← sq_abs]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h7 : 0 < (m:ℝ)^2 := by rw [← sq_abs]; positivity
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) h5).trans ?_
    rw [div_mul_div_comm,mul_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 48*P.period^3 by positivity)
    nlinarith
  unfold farBound
  calc
    _ ≤ (48*8/P.period^3*(1/(m:ℝ)^2)) * Resolution.total P.R := mul_le_mul_of_nonneg_right h4 hz
    _ = _ := by ring

def near : Finset ℤ := {-1,0,1}

theorem near_mem {m : ℤ} (h : m ∉ near) : 2 ≤ |m| := by
  simp only [near,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  rcases abs_cases m with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega

theorem image_summable (x y : Coordinates) : Summable fun m : ℤ => P.image a K m x y := by
  have hs : Summable fun m : ℤ => P.farBound * (1/(m:ℝ)^2) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
  refine (Finset.summable_compl_iff near).mp ?_
  exact Summable.of_nonneg_of_le (fun m => P.image_pos a K m x y)
    (fun m => P.image_far a K (near_mem m.2) x y) (hs.subtype _)

def tailBound := P.farBound * ∑' m : ℤ, 1/(m:ℝ)^2

theorem per_split (x y : Coordinates) :
    P.per a K x y ≤ (∑ m ∈ near, P.image a K m x y) + P.tailBound := by
  have h := P.image_summable a K x y
  rw [per,← h.sum_add_tsum_compl (s := near)]
  refine add_le_add le_rfl ?_
  have hb : Summable fun m : ℤ => 1/(m:ℝ)^2 := Real.summable_one_div_int_pow.mpr (by norm_num)
  have hs := hb.mul_left P.farBound
  have hs' : Summable fun m : ↥((near : Set ℤ)ᶜ) => P.farBound * (1/((m:ℤ):ℝ)^2) := hs.subtype _
  refine ((h.subtype _).tsum_le_tsum
    (fun m : ↥((near : Set ℤ)ᶜ) => P.image_far a K (near_mem m.2) x y) hs').trans ?_
  rw [tailBound,← tsum_mul_left]
  exact Summable.tsum_subtype_le _ _ (fun m => mul_nonneg P.farBound_nonneg (by positivity)) hs

theorem per_nonneg (x y : Coordinates) : 0 ≤ P.per a K x y :=
  tsum_nonneg fun m => P.image_pos a K m x y

theorem per_measurable : Measurable (fun p : Coordinates × Coordinates => P.per a K p.1 p.2) :=
  Measurable.tsum fun m => P.image_measurable a K m

def rowSquare := (1/(16*π*P.R^2)) *
  ∑' j : ℕ, (2*(j:ℝ)+1)/(1+(j:ℝ)*(j+1)/P.R^2)^((3:ℝ)/2)

/-- The square row of one image over a period. -/
theorem image_row (m : ℤ) (x : Coordinates) :
    Integrable (fun y => P.image a K m x y^2) P.boxMeasure ∧
    ∫ y, P.image a K m x y^2 ∂P.boxMeasure ≤ P.rowSquare := by
  have h := K.norm (P.ringPoint a x)
  have hu := unfold_sum P.period_pos (σ := sphereMeasure P.R) h.1
  have hp := P.point_preserving a
  have hm : Measurable fun q : Cyl P.R => K.C (P.ringPoint a x) (q.1+m*P.period,q.2)^2 :=
    ((K.meas _).comp ((measurable_fst.add_const _).prodMk measurable_snd)).pow_const 2
  refine ⟨(hp.integrable_comp_of_integrable (hu.1 m)),?_⟩
  rw [show rowSquare P = ∫ q, K.C (P.ringPoint a x) q^2 ∂cylMeasure P.R from h.2.symm]
  have h1 := le_hasSum hu.2 m (fun k _ => integral_nonneg fun q => sq_nonneg _)
  refine le_trans (le_of_eq ?_) h1
  have h2 := integral_map (μ := P.boxMeasure) (P.point_measurable a).aemeasurable
    (f := fun q : Cyl P.R => K.C (P.ringPoint a x) (q.1+m*P.period,q.2)^2)
    (hm.aestronglyMeasurable)
  rw [hp.map_eq] at h2
  exact h2.symm

theorem image_mem (m : ℤ) : MemLp (fun p : Coordinates × Coordinates => P.image a K m p.1 p.2) 2
    (P.boxMeasure.prod P.boxMeasure) := by
  have hm := P.image_measurable a K m
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  refine (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x => (P.image_row a K m x).1,?_⟩
  refine (integrable_const P.rowSquare).mono'
    ((hm.pow_const 2).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact (P.image_row a K m x).2

theorem image_row_mem (m : ℤ) (x : Coordinates) :
    MemLp (P.image a K m x) 2 P.boxMeasure :=
  (memLp_two_iff_integrable_sq
    ((P.image_measurable a K m).comp measurable_prodMk_left).aestronglyMeasurable).mpr
    (P.image_row a K m x).1

theorem per_mem : MemLp (fun p : Coordinates × Coordinates => P.per a K p.1 p.2) 2
    (P.boxMeasure.prod P.boxMeasure) := by
  have h := (memLp_finsetSum near fun m _ => P.image_mem a K m).add
    (memLp_const (μ := P.boxMeasure.prod P.boxMeasure) (p := 2) P.tailBound)
  refine h.of_le (P.per_measurable a K).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (P.per_nonneg a K _ _)]
  exact (P.per_split a K p.1 p.2).trans (le_abs_self _)

theorem per_row_mem (x : Coordinates) : MemLp (P.per a K x) 2 P.boxMeasure := by
  have h := (memLp_finsetSum near fun m _ => P.image_row_mem a K m x).add
    (memLp_const (μ := P.boxMeasure) (p := 2) P.tailBound)
  refine h.of_le ((P.per_measurable a K).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (P.per_nonneg a K _ _)]
  exact (P.per_split a K x y).trans (le_abs_self _)

theorem image_symm (m : ℤ) (x y : Coordinates) : P.image a K m x y = P.image a K (-m) y x := by
  rw [image_point,image_point,K.sym]
  have h := K.shift (m*P.period,(P.ringPoint a y).2)
    ((P.ringPoint a y).1 + m*P.period,(P.ringPoint a y).2) (P.ringPoint a x)
  rw [← h]
  congr 1
  · apply Prod.ext
    · change (P.ringPoint a y).1 + m*P.period + -(m*P.period) = _
      ring
    · rfl
  · apply Prod.ext
    · change (P.ringPoint a x).1 + -(m*P.period) = (P.ringPoint a x).1 + ((-m:ℤ):ℝ)*P.period
      push_cast
      ring
    · rfl

theorem per_symm (x y : Coordinates) : P.per a K x y = P.per a K y x := by
  rw [per,per,← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [P.image_symm]
  simp

/-- The sum over the periods inverts the operator on separated tests. -/
theorem per_inverts {η η₁ η₂ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt η (η₁ t) t)
    (h2 : ∀ t, HasDerivAt η₁ (η₂ t) t) (hc : Continuous η₂) (hp : Function.Periodic η P.period)
    (j : ℕ) (i : Fin (2*j+1)) (x : Coordinates) :
    ∫ y, P.per a K x y * (K.H.Y j (P.orient a y.2) i *
      (cylinderFreq P.R j^2 * η (P.clock y) - η₂ (P.clock y))) ∂P.boxMeasure =
      K.H.Y j (P.orient a x.2) i * η (P.clock x) := by
  let p := P.ringPoint a x
  let h := fun t => cylinderFreq P.R j^2 * η t - η₂ t
  have hp1 : Function.Periodic η₁ P.period := fun t =>
    (((h1 (t+P.period)).comp_add_const t P.period).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (hp s).symm)).unique (h1 t)
  have hp2 : Function.Periodic η₂ P.period := fun t =>
    (((h2 (t+P.period)).comp_add_const t P.period).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (hp1 s).symm)).unique (h2 t)
  have c0 : Continuous η := continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt
  have c1 : Continuous η₁ := continuous_iff_continuousAt.mpr fun t => (h2 t).continuousAt
  have hh : Function.Periodic h P.period := fun t => by
    change _ * η (t+P.period) - η₂ (t+P.period) = _
    rw [hp t,hp2 t]
  have hhc : Continuous h := (continuous_const.mul c0).sub hc
  obtain ⟨B0,hB0⟩ := (hp.isBounded_of_continuous P.period_pos.ne' c0).exists_norm_le
  obtain ⟨B1,hB1⟩ := (hp1.isBounded_of_continuous P.period_pos.ne' c1).exists_norm_le
  obtain ⟨B2,hB2⟩ := (hp2.isBounded_of_continuous P.period_pos.ne' hc).exists_norm_le
  obtain ⟨B,hB⟩ := (hh.isBounded_of_continuous P.period_pos.ne' hhc).exists_norm_le
  let φ : ℝ → ℂ := fun t => (η t : ℂ)
  have d1 : deriv φ = fun t => (η₁ t : ℂ) := funext fun t => (h1 t).ofReal_comp.deriv
  have d2 : deriv (deriv φ) = fun t => (η₂ t : ℂ) := by
    rw [d1]; exact funext fun t => (h2 t).ofReal_comp.deriv
  have hφ : Spectrum.boundedTest φ := by
    constructor
    · have e1 : ContDiff ℝ 2 η := by
        rw [show (2:WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv]
        refine ⟨fun t => (h1 t).differentiableAt,by simp,?_⟩
        rw [show deriv η = η₁ from funext fun t => (h1 t).deriv,contDiff_one_iff_deriv]
        refine ⟨fun t => (h2 t).differentiableAt,?_⟩
        rw [show deriv η₁ = η₂ from funext fun t => (h2 t).deriv]
        exact hc
      exact Complex.ofRealCLM.contDiff.comp e1
    · refine ⟨B0+B1+B2,fun t => ?_⟩
      rw [d2,d1]
      simp only [φ,Complex.norm_real]
      exact add_le_add (add_le_add (hB0 _ (mem_range_self t)) (hB1 _ (mem_range_self t)))
        (hB2 _ (mem_range_self t))
  have hs := K.separated p j i φ hφ
  let g : Cyl P.R → ℝ := fun q => K.C p q * (K.H.Y j q.2 i * h q.1)
  have hg : Integrable g (cylMeasure P.R) := by
    have h3 := Spectrum.pair_int (H := K.H) (i := i) (K.integrable p) (K.continuous j i)
    have h4 := h3.bdd_mul (c := B) (f := fun q : Cyl P.R => h q.1)
      (hhc.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun q => hB _ (mem_range_self q.1))
    refine h4.congr (ae_of_all _ fun q => ?_)
    simp only [g,Spectrum.pair]
    ring
  have hreal : ∫ q, g q ∂cylMeasure P.R = K.H.Y j p.2 i * η p.1 := by
    have h5 : (∫ q : Cyl P.R, (Spectrum.pair K.H (K.C p) j i q:ℂ) *
        Spectrum.action (cylinderFreq P.R j) φ q.1 ∂cylMeasure P.R) =
        ((∫ q, g q ∂cylMeasure P.R : ℝ):ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only [Spectrum.action]
      rw [d2]
      simp only [g,φ,h,Spectrum.pair]
      push_cast
      ring
    rw [h5] at hs
    change ((∫ q, g q ∂cylMeasure P.R : ℝ):ℂ) = (K.H.Y j p.2 i:ℂ) * (η p.1:ℂ) at hs
    exact_mod_cast hs
  have hu := unfold_tsum P.period_pos (σ := sphereMeasure P.R) hg
  rw [show (∫ q, g q ∂volume.prod (sphereMeasure P.R)) = _ from hreal] at hu
  refine Eq.trans ?_ hu
  let G : Cyl P.R → ℝ := fun q => ∑' m : ℤ, g (q.1+m*P.period,q.2)
  have hGm : Measurable G := by
    refine Measurable.tsum fun m => ?_
    have h6 : Measurable g := (K.meas p).mul
      (((K.continuous j i).measurable.comp measurable_snd).mul (hhc.measurable.comp measurable_fst))
    exact h6.comp ((measurable_fst.add_const _).prodMk measurable_snd)
  have h7 := integral_map (μ := P.boxMeasure) (P.point_measurable a).aemeasurable
    (f := G) hGm.aestronglyMeasurable
  rw [(P.point_preserving a).map_eq] at h7
  rw [h7]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [G,per]
  rw [← tsum_mul_right]
  refine tsum_congr fun m => ?_
  simp only [g]
  have h8 : h ((P.ringPoint a y).1 + m*P.period) = h (P.clock y) := by
    have := hh.int_mul m (P.ringPoint a y).1
    exact this
  rw [h8]
  rfl

end Ordered.Charts.Physical
end
