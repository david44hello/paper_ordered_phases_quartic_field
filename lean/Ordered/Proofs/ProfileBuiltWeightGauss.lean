-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWickThree
public import Ordered.Proofs.RingModesGaussian

/-! The three-vertex Wick rule for the normalized free law of a finite massive operator, at any list of coordinates. The covariance is the mode sum. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical ENNReal NNReal
namespace Ordered.Profile.Built.WeightGauss
open Scale ScaleEvolution ScaleEvolution.Site

section Map
variable {J Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {T : Ω → Ω'}

theorem mean_map (hT : Measurable T) {f : Ω' → ℝ} (hf : Measurable f) {a : ℝ} :
    HasMean (μ.map T) f a ↔ HasMean μ (fun x => f (T x)) a := by
  unfold HasMean
  rw [integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable,
    integral_map hT.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem wick_meas {v : ℝ} {f : Ω → ℝ} (hf : Measurable f) (d : Bool) :
    Measurable (fun x => wick v (f x) d) := by
  cases d
  · change Measurable (fun x => f x^2 - v)
    fun_prop
  · change Measurable (fun x => f x^4 - 6*v*f x^2 + 3*v^2)
    fun_prop

/-- The Wick rule only depends on the joint law. -/
theorem wick_map (hT : Measurable T) {k : J → J → ℝ} {Y : J → Ω' → ℝ} (hY : ∀ i, Measurable (Y i)) :
    WickRule (μ.map T) k Y ↔ WickRule μ k (fun i x => Y i (T x)) := by
  have h (i) (d) := wick_meas (v := k i i) (hY i) d
  constructor
  · intro w
    exact ⟨fun i d => (mean_map hT (h i d)).mp (w.one i d),
      fun i j d e => (mean_map hT ((h i d).mul (h j e))).mp (w.two i j d e),
      fun i j l d e f => (mean_map hT (((h i d).mul (h j e)).mul (h l f))).mp (w.three i j l d e f)⟩
  · intro w
    exact ⟨fun i d => (mean_map hT (h i d)).mpr (w.one i d),
      fun i j d e => (mean_map hT ((h i d).mul (h j e))).mpr (w.two i j d e),
      fun i j l d e f => (mean_map hT (((h i d).mul (h j e)).mul (h l f))).mpr (w.three i j l d e f)⟩

end Map

variable {J K : Type} [Fintype K]

theorem read_meas (a : K → ℝ) : Measurable (Site.read 0 a) := by
  unfold Site.read
  fun_prop

/-- Linear readings of standard normal coordinates. -/
theorem wick_standard {μ : Measure (K → ℝ)} [IsProbabilityMeasure μ] (h : Standard μ)
    (a : J → K → ℝ) : WickRule μ (fun i j => cov (a i) (a j)) (fun i => read 0 (a i)) := by
  have hb (i : J) (z : K → ℝ) (d : Bool) :
      wick (cov (a i) (a i)) (read 0 (a i) z) d = basis (a i) (degree d) z := by
    cases d
    · exact pol_four (cov (a i) (a i)) (read 0 (a i) z) 1
    · exact pol_four (cov (a i) (a i)) (read 0 (a i) z) 3
  have hz (i : J) (n : ℕ) : ∫ z, basis (a i) (n+1) z ∂μ = 0 := by
    simpa only [pairing,basis,pol,mul_one] using zero_right h (a i) (a i) n
  constructor
  · intro i d
    simp_rw [hb]
    refine ⟨h.moment _ (basis_test _ _),?_⟩
    cases d
    · exact hz i 1
    · exact hz i 3
  · intro i j d e
    simp_rw [hb]
    refine ⟨h.moment _ ((basis_test _ _).mul (basis_test _ _)),?_⟩
    refine (pair_value h (a i) (a j) (degree d) (degree e)).trans ?_
    cases d <;> cases e <;> simp [degree]
  · intro i j l d e f
    simp_rw [hb]
    exact ⟨h.moment _ (((basis_test _ _).mul (basis_test _ _)).mul (basis_test _ _)),
      tri_eval h (a i) (a j) (a l) d e f⟩

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq K] {w : I → ℝ} {L : I → I → ℝ}
    {d : K → ℝ} (A : RingModes.Modes w L d)

/-- Coordinates in the mode basis, scaled to variance one. -/
def whitening (x : I → ℝ) (k : K) := √(d k) * A.coeff x k

theorem whitening_meas : Measurable (whitening A) := by
  have hc : Continuous A.coeff := A.coeff.toContinuousLinearEquiv.continuous
  have : Continuous (whitening A) := by unfold whitening; fun_prop
  exact this.measurable

theorem functional_law (l : (K → ℝ) →L[ℝ] ℝ) :
    ∃ q : ℝ≥0, (q:ℝ) = ∑ k, l (e k)^2 ∧
      ((RingModes.freeLaw w L).map (whitening A)).map l = gaussianReal 0 q := by
  obtain ⟨q,hq,h⟩ := A.test_law (fun k => l (e k) * √(d k))
  refine ⟨q,?_,?_⟩
  · rw [hq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := A.hd k
    rw [mul_pow,Real.sq_sqrt hk.le]
    field_simp
  · rw [Measure.map_map l.continuous.measurable (whitening_meas A),← h.map_eq]
    congr 1
    funext x
    have hs : whitening A x = ∑ k, whitening A x k • e k := by
      funext j
      simp [e,Finset.sum_apply,Pi.single_apply]
    change l (whitening A x) = _
    rw [hs,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,smul_eq_mul,whitening]
    ring

theorem standard_modes : Standard ((RingModes.freeLaw w L).map (whitening A)) := by
  let _ := RingModes.probability A.norm_pos
  let ν := (RingModes.freeLaw w L).map (whitening A)
  have hG : IsGaussian ν := isGaussian_of_map_eq_gaussianReal fun l => by
    obtain ⟨q,_,hq⟩ := functional_law A l
    exact ⟨0,q,hq⟩
  have hmean (l : (K → ℝ) →L[ℝ] ℝ) : ∫ z, l z ∂ν = 0 := by
    obtain ⟨q,_,hq⟩ := functional_law A l
    have h := integral_map (μ := ν) l.continuous.measurable.aemeasurable
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    rw [← h,hq]
    exact integral_id_gaussianReal
  have hsq (l : (K → ℝ) →L[ℝ] ℝ) : ∫ z, l z^2 ∂ν = ∑ k, l (e k)^2 := by
    obtain ⟨q,hq₁,hq⟩ := functional_law A l
    have hlaw : HasLaw l (gaussianReal 0 q) ν := ⟨l.continuous.measurable.aemeasurable,hq⟩
    have hv := hlaw.variance_eq
    rw [variance_id_gaussianReal,variance_eq_sub (IsGaussian.memLp_dual ν l 2 (by simp)),
      hmean l,hq₁] at hv
    simpa using hv
  refine Standard.of_gaussian ν ?_ ?_
  · funext k
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) k).integral_comp_id_comm
      (μ := ν) IsGaussian.integrable_id
    exact h.symm.trans (hmean _)
  · intro i l
    let p : (K → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) i
    have hi (u v : (K → ℝ) →L[ℝ] ℝ) : Integrable (fun z => u z * v z) ν :=
      (IsGaussian.memLp_dual ν u 2 (by simp)).integrable_mul (IsGaussian.memLp_dual ν v 2 (by simp))
    have hs := hsq (p+l)
    have he : (fun z => (p+l) z^2) = fun z => p z*p z + 2*(p z*l z) + l z*l z := by
      funext z
      change (p z + l z)^2 = _
      ring
    have hp := hsq p
    have hl := hsq l
    simp only [sq] at hp hl
    have hq : ∫ z, (p z*p z + 2*(p z*l z) + l z*l z) ∂ν =
        ∫ z, p z*p z ∂ν + 2 * ∫ z, p z*l z ∂ν + ∫ z, l z*l z ∂ν := by
      rw [← integral_const_mul,← integral_add (hi p p) ((hi p l).const_mul 2)]
      exact integral_add ((hi p p).add ((hi p l).const_mul 2)) (hi l l)
    rw [he,hq,hp,hl] at hs
    have hpe (k : K) : p (e k) = if k = i then 1 else 0 := by
      change e k i = _
      by_cases h : k = i
      · subst h
        simp [e]
      · simp [e,Pi.single_apply,h,Ne.symm h]
    have hx : ∑ k, (p+l) (e k)^2 = ∑ k, p (e k)*p (e k) + 2*l (e i) + ∑ k, l (e k)*l (e k) := by
      have : ∑ k, p (e k)*l (e k) = l (e i) := by simp [hpe]
      rw [← this,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (p (e k) + l (e k))^2 = _
      ring
    rw [hx] at hs
    change ∫ z, p z*l z ∂ν = _
    linarith

/-- Any list of coordinates, including repeated ones. -/
theorem wick_modes (y : J → I) : WickRule (RingModes.freeLaw w L)
    (fun i j => ∑ k, A.v k (y i) * A.v k (y j) / d k) (fun i x => x (y i)) := by
  let _ := RingModes.probability A.norm_pos
  have hm := whitening_meas A
  have : IsProbabilityMeasure ((RingModes.freeLaw w L).map (whitening A)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h := (wick_map hm (fun i => read_meas _)).mp
    (wick_standard (standard_modes A) (fun i k => A.v k (y i) / √(d k)))
  have h₁ : (fun i j => cov (fun k => A.v k (y i) / √(d k)) (fun k => A.v k (y j) / √(d k))) =
      fun i j => ∑ k, A.v k (y i) * A.v k (y j) / d k := by
    funext i j
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_mul_div_comm,Real.mul_self_sqrt (A.hd k).le]
  have h₂ : (fun (i : J) (x : I → ℝ) => read 0 (fun k => A.v k (y i) / √(d k)) (whitening A x)) =
      fun i x => x (y i) := by
    funext i x
    rw [Site.read,zero_add,← A.reconstruct x (y i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := Real.sqrt_pos.mpr (A.hd k)
    unfold whitening
    field_simp
  rw [h₁,h₂] at h
  exact h

end Ordered.Profile.Built.WeightGauss
end
