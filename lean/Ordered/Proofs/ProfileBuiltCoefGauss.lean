-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltCoefMean
public import Ordered.Proofs.ScaleEvolutionWhite
public import Ordered.Proofs.ScaleEvolutionConstruction
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! The heat equation for the polynomial moments of a Gaussian path, derived from its exponential moments at each time. At the starting time the derivative is one-sided. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical
namespace Ordered.Profile.Built.Coef
open ScaleEvolution

variable {I J : Type} [Fintype I] [Fintype J] {Ω : Type} [MeasurableSpace Ω]

theorem white_exp (c : I → ℝ) : Integrable (fun y => Real.exp (∑ i, c i * y i)) (white I) ∧
    ∫ y, Real.exp (∑ i, c i * y i) ∂white I = Real.exp (∑ i, c i^2/2) := by
  simp only [Real.exp_sum]
  constructor
  · exact Integrable.fintype_prod (f := fun i (v : ℝ) => Real.exp (c i * v))
      (fun i => integrable_exp_mul_gaussianReal (c i))
  · unfold white
    rw [integral_fintype_prod_eq_prod (fun i (v : ℝ) => Real.exp (c i * v))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (c i)
    unfold mgf at h
    rw [h]
    simp

theorem law_ext {μ ν : Measure (J → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ b : J → ℝ, Integrable (fun x => Real.exp (∑ j, b j * x j)) μ ∧
      ∫ x, Real.exp (∑ j, b j * x j) ∂μ = ∫ x, Real.exp (∑ j, b j * x j) ∂ν) : μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one]
  suffices he : μ.map L = ν.map L by rw [he]
  have hL (t : ℝ) (x : J → ℝ) : t * L x = ∑ j, (t * L (Pi.single j 1)) * x j := by
    have hx : x = ∑ j, x j • (Pi.single j (1:ℝ) : J → ℝ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hx,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul]
    ring
  have hE (t : ℝ) : (fun x => Real.exp (t * L x)) =
      fun x => Real.exp (∑ j, (t * L (Pi.single j 1)) * x j) := funext fun x => by rw [← hL t x]
  have hm : mgf L μ = mgf L ν := by
    funext t
    unfold mgf
    rw [hE t]
    exact (h _).2
  have hu : integrableExpSet L μ = univ := by
    refine eq_univ_of_forall fun t => ?_
    change Integrable (fun x => Real.exp (t * L x)) μ
    rw [hE t]
    exact (h _).1
  refine Measure.ext_of_complexMGF_eq L.continuous.measurable.aemeasurable
    L.continuous.measurable.aemeasurable (funext fun z => ?_)
  exact eqOn_complexMGF_of_mgf hm (by simp [hu])

variable (M : Modes (J → ℝ) I)

/-- Exponential moments of the centered Gaussian of covariance C - (t+L)⁻¹. -/
structure GaussPath (P : Measure Ω) (Y : ℝ → Ω → J → ℝ) : Prop where
  meas : ∀ t ≥ 1, Measurable (Y t)
  exp : ∀ t ≥ 1, ∀ b : J → ℝ, Integrable (fun x => Real.exp (∑ i, b i * Y t x i)) P ∧
    ∫ x, Real.exp (∑ i, b i * Y t x i) ∂P =
      Real.exp ((∑ i, ∑ j, b i * b j * (M.kernel 0 i j - M.kernel (t-1) i j)) / 2)

def width (t : ℝ) (i : I) : ℝ := Real.sqrt (M.r 0 i - M.r (t-1) i)

omit [Fintype I] [Fintype J] in
theorem r_gap {t : ℝ} (ht : 1 ≤ t) (i : I) : 0 ≤ M.r 0 i - M.r (t-1) i := by
  have hp := M.pos i
  unfold Modes.r
  rw [sub_nonneg]
  exact inv_anti₀ (by linarith) (by linarith)

omit [Fintype I] [Fintype J] in
theorem r_gap_pos {t : ℝ} (ht : 1 < t) (i : I) : 0 < M.r 0 i - M.r (t-1) i := by
  have hp := M.pos i
  unfold Modes.r
  rw [sub_pos]
  exact inv_strictAnti₀ (by linarith) (by linarith)

namespace GaussPath
variable {M} {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ → Ω → J → ℝ} (h : GaussPath M P Y)

theorem shift_meas (a : Params (J → ℝ) I) : Measurable (ScaleEvolution.shift M.b a) := by
  have hc : Continuous (ScaleEvolution.shift M.b a) := by
    unfold ScaleEvolution.shift
    fun_prop
  exact hc.measurable

include h in
theorem law {t : ℝ} (ht : 1 ≤ t) :
    P.map (Y t) = (white I).map (ScaleEvolution.shift M.b (0,width M t)) := by
  have hm := h.meas t ht
  have hs : Measurable (ScaleEvolution.shift M.b ((0 : J → ℝ),width M t)) := shift_meas _
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable (μ := P)).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable (μ := white I)).mpr inferInstance
  refine law_ext fun b => ?_
  have hc : Continuous (fun x : J → ℝ => Real.exp (∑ j, b j * x j)) := by fun_prop
  rw [integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hc.aestronglyMeasurable,
    integral_map hs.aemeasurable hc.aestronglyMeasurable]
  refine ⟨(h.exp t ht b).1,(h.exp t ht b).2.trans ?_⟩
  have he (y : I → ℝ) : ∑ j, b j * ScaleEvolution.shift M.b ((0 : J → ℝ),width M t) y j =
      ∑ i, (width M t i * ∑ j, b j * M.b i j) * y i := by
    simp only [ScaleEvolution.shift,zero_add,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [he]
  rw [(white_exp _).2]
  congr 1
  rw [← Finset.sum_div]
  congr 1
  have hk (i j : J) : M.kernel 0 i j - M.kernel (t-1) i j =
      ∑ l, (M.r 0 l - M.r (t-1) l) * (M.b l i * M.b l j) := by
    unfold Modes.kernel
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hw (l : I) : width M t l^2 = M.r 0 l - M.r (t-1) l := Real.sq_sqrt (r_gap M ht l)
  have hq (l : I) : (width M t l * ∑ j, b j * M.b l j)^2 =
      ∑ i, ∑ j, b i * b j * ((M.r 0 l - M.r (t-1) l) * (M.b l i * M.b l j)) := by
    rw [mul_pow,hw,sq,Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ => (hq l).symm)
  symm
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [hk,Finset.mul_sum]

include h in
theorem value {f : (J → ℝ) → ℝ} (hf : Test f) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun x => f (Y t x)) P ∧
      ∫ x, f (Y t x) ∂P = avg M.b (white I) f (0,width M t) := by
  have hc := hf.smooth.continuous
  have hm := (h.meas t ht).aemeasurable (μ := P)
  have hs : AEMeasurable (ScaleEvolution.shift M.b ((0 : J → ℝ),width M t)) (white I) :=
    (shift_meas _).aemeasurable
  constructor
  · refine (integrable_map_measure hc.aestronglyMeasurable hm).mp ?_
    rw [h.law ht,integrable_map_measure hc.aestronglyMeasurable hs]
    exact (white_standard I).moment _ ((hf.translate M.b).right _)
  · rw [← integral_map hm hc.aestronglyMeasurable,h.law ht,
      integral_map hs hc.aestronglyMeasurable]
    rfl

omit [Fintype I] [Fintype J] in
theorem width_cont : ContinuousOn (width M) (Ici 1) := by
  intro t ht
  refine continuousWithinAt_pi.mpr fun i => ?_
  have hs : 0 ≤ t-1 := sub_nonneg.mpr ht
  have h₁ : ContinuousAt (fun s => M.r (s-1) i) t :=
    ((M.r_deriv hs i).comp_sub_const t 1).continuousAt
  exact ((continuousAt_const.sub h₁).sqrt).continuousWithinAt

theorem width_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (width M) (fun i => M.r (t-1) i^2 / (2 * width M t i)) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have hs : 0 ≤ t-1 := by linarith
  have h₁ := (((M.r_deriv hs i).comp_sub_const t 1).const_sub (M.r 0 i)).sqrt (r_gap_pos M ht i).ne'
  refine h₁.congr_deriv ?_
  rw [neg_neg]
  rfl

/-- The derivative of the Gaussian average, for all times from 1 on. -/
def rate (M : Modes (J → ℝ) I) (f : (J → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (1/2:ℝ) * (M.amp (t-1) i^4 * avg M.b (white I) (D (M.b i) (D (M.b i) f)) (0,width M t))

theorem avg_deriv {f : (J → ℝ) → ℝ} (hf : Test f) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => avg M.b (white I) f (0,width M s)) (rate M f t) t := by
  have hs := white_standard I
  have h₁ : HasDerivAt (fun s => ((0 : J → ℝ),width M s))
      ((0 : J → ℝ),fun i => M.r (t-1) i^2 / (2 * width M t i)) t :=
    (hasDerivAt_const t _).prodMk (width_deriv ht)
  have h₂ := ((hf.avg M.b hs).diff (0,width M t)).hasFDerivAt.comp_hasDerivAt t h₁
  refine h₂.congr_deriv ?_
  change D _ _ _ = _
  rw [avg_amplitude M.b hs hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : 0 < width M t i := Real.sqrt_pos.mpr (r_gap_pos M ht i)
  have hr : M.r (t-1) i = M.amp (t-1) i^2 :=
    (Real.sq_sqrt (M.r_pos (by linarith) i).le).symm
  change M.r (t-1) i^2 / (2 * width M t i) * width M t i * _ = _
  rw [hr]
  field_simp

theorem avg_cont {f : (J → ℝ) → ℝ} (hf : Test f) :
    ContinuousOn (fun s => avg M.b (white I) f ((0 : J → ℝ),width M s)) (Ici 1) :=
  (hf.avg M.b (white_standard I)).smooth.continuous.comp_continuousOn
    (continuousOn_const.prodMk width_cont)

theorem rate_cont {f : (J → ℝ) → ℝ} (hf : Test f) : ContinuousOn (rate M f) (Ici 1) := by
  unfold rate
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (ContinuousOn.mul ?_
    (avg_cont ((hf.dir _).dir _)))
  intro t ht
  have h₁ : ContinuousAt (fun s => M.amp (s-1)) t :=
    ((M.amp_deriv (sub_nonneg.mpr ht)).comp_sub_const t 1).continuousAt
  exact (((continuousAt_pi.mp h₁) i).pow 4).continuousWithinAt

theorem avg_within {f : (J → ℝ) → ℝ} (hf : Test f) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivWithinAt (fun s => avg M.b (white I) f ((0 : J → ℝ),width M s))
      (rate M f t) (Ici 1) t := by
  rcases ht.eq_or_lt with h₁ | h₁
  · subst h₁
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 1)
      (fun s hs => (avg_deriv hf hs).differentiableAt.differentiableWithinAt)
      ((avg_cont hf 1 self_mem_Ici).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
    have hl : Tendsto (rate M f) (𝓝[>] 1) (𝓝 (rate M f 1)) :=
      ((rate_cont hf 1 self_mem_Ici).mono Ioi_subset_Ici_self)
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (avg_deriv hf hs).deriv.symm
  · exact (avg_deriv hf h₁).hasDerivWithinAt

include h in
/-- The heat equation for the moments. -/
theorem heat {f : (J → ℝ) → ℝ} (hf : Test f) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivWithinAt (fun s => ∫ x, f (Y s x) ∂P)
      (∫ x, ∑ i, (1/2:ℝ) * (M.amp (t-1) i^4 * D (M.b i) (D (M.b i) f) (Y t x)) ∂P) (Ici 1) t := by
  have hd (i : I) := h.value ((hf.dir (M.b i)).dir (M.b i)) ht
  have hv : (∫ x, ∑ i, (1/2:ℝ) * (M.amp (t-1) i^4 * D (M.b i) (D (M.b i) f) (Y t x)) ∂P) =
      rate M f t := by
    rw [integral_finsetSum _ (fun i _ => ((hd i).1.const_mul _).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,integral_const_mul,(hd i).2]
  rw [hv]
  exact (avg_within hf ht).congr (fun s hs => (h.value hf hs).2) (h.value hf ht).2

end GaussPath
end Ordered.Profile.Built.Coef
end
