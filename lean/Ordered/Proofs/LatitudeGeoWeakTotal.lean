-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoWeakZonal
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Separation.CompletelyRegular

/-! Zonal eigenfunctions around all axes are total on the sphere, and jointly with sets in a second variable. The proof expands characters in polynomials of the height. -/
@[expose] public section
noncomputable section
open Polynomial Real Set Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
namespace Ordered.Charts.Zonal

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}

def part (ρ : Measure X) (v : X → ℝ) := ρ.withDensity fun x => ENNReal.ofReal (v x)

theorem part_finite {v : X → ℝ} (hv : Integrable v ρ) : IsFiniteMeasure (part ρ v) :=
  isFiniteMeasure_withDensity_ofReal hv.2

theorem set_parts {v : X → ℝ} (hv : Integrable v ρ) {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, v x ∂ρ = (part ρ v s).toReal - (part ρ (fun x => -v x) s).toReal := by
  rw [part, part, withDensity_apply _ hs, withDensity_apply _ hs]
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hv.restrict

/-- Equal parts on all sets give a null function. -/
theorem zero_of_parts {v : X → ℝ} (hv : Integrable v ρ)
    (h : part ρ v = part ρ fun x => -v x) : v =ᵐ[ρ] 0 :=
  hv.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => by
    rw [set_parts hv hs, h, sub_self]

variable [IsFiniteMeasure ρ]

omit [IsFiniteMeasure ρ] in
theorem zero_of_characters {D : X → V} (hD : Measurable D) {v : X → ℝ} (hv : Integrable v ρ)
    (h : ∀ y : V, ∫ x, (v x : ℂ) * Complex.exp (⟪D x,y⟫ * Complex.I) ∂ρ = 0)
    {B : Set V} (hB : MeasurableSet B) : ∫ x in D ⁻¹' B, v x ∂ρ = 0 := by
  have f1 := part_finite hv
  have f2 := part_finite hv.neg
  change IsFiniteMeasure (part ρ fun x => -v x) at f2
  have hc (u : X → ℝ) (hu : Integrable u ρ) (y : V) : charFun ((part ρ u).map D) y =
      ∫ x, ((max (u x) 0 : ℝ) : ℂ) * Complex.exp (⟪D x,y⟫ * Complex.I) ∂ρ := by
    rw [charFun_apply, integral_map hD.aemeasurable (by fun_prop), part,
      integral_withDensity_eq_integral_toReal_smul₀ hu.1.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', Complex.real_smul]
  have hi (u : X → ℝ) (hu : Integrable u ρ) (y : V) : Integrable (fun x =>
      ((max (u x) 0 : ℝ) : ℂ) * Complex.exp (⟪D x,y⟫ * Complex.I)) ρ := by
    refine (hu.pos_part.ofReal (𝕜 := ℂ)).mul_bdd (c := 1) ?_ ?_
    · have : Measurable fun x => Complex.exp (⟪D x,y⟫ * Complex.I) := by fun_prop
      exact this.aestronglyMeasurable
    · exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have he : (part ρ v).map D = (part ρ fun x => -v x).map D := by
    apply Measure.ext_of_charFun
    funext y
    have hv' : Integrable (fun x => -v x) ρ := hv.neg
    rw [hc v hv, hc _ hv', ← sub_eq_zero, ← integral_sub (hi v hv y) (hi _ hv' y), ← h y]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e : max (v x) 0 - max (-v x) 0 = v x := by
      rcases le_total 0 (v x) with g | g
      · rw [max_eq_left g, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right g, max_eq_left (by linarith)]; ring
    dsimp only
    rw [← sub_mul, ← Complex.ofReal_sub, e]
  rw [set_parts hv (hD hB), ← Measure.map_apply hD hB, he, Measure.map_apply hD hB, sub_self]

variable {D : X → V}

theorem height_le {e y : V} (he : ‖e‖ = 1) (hy : ‖y‖ = 1) : |⟪e,y⟫| ≤ 1 := by
  simpa [he, hy] using abs_real_inner_le_norm e y

theorem poly_bound (p : ℝ[X]) : ∃ M, ∀ z : ℝ, |z| ≤ 1 → |p.eval z| ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1)
    p.continuous.continuousOn
  exact ⟨M, fun z hz => hM z (abs_le.mp hz)⟩

omit [IsFiniteMeasure ρ] in
theorem poly_int (hD : Measurable D) (h1 : ∀ x, ‖D x‖ = 1) {v : X → ℝ} (hv : Integrable v ρ)
    {e : V} (he : ‖e‖ = 1) (p : ℝ[X]) : Integrable (fun x => v x * p.eval ⟪e,D x⟫) ρ := by
  obtain ⟨M,hM⟩ := poly_bound p
  refine hv.mul_bdd (c := M) ?_ (ae_of_all _ fun x => hM _ (height_le he (h1 x)))
  exact (p.continuous.measurable.comp (by fun_prop)).aestronglyMeasurable

omit [IsFiniteMeasure ρ] in
theorem total (hD : Measurable D) (h1 : ∀ x, ‖D x‖ = 1) {v : X → ℝ} (hv : Integrable v ρ)
    (h : ∀ e, ‖e‖ = 1 → ∀ p k, Eigen p k → ∫ x, v x * p.eval ⟪e,D x⟫ ∂ρ = 0)
    {B : Set V} (hB : MeasurableSet B) : ∫ x in D ⁻¹' B, v x ∂ρ = 0 := by
  have hp (e : V) (he : ‖e‖ = 1) (p : ℝ[X]) : ∫ x, v x * p.eval ⟪e,D x⟫ ∂ρ = 0 := by
    let φ : ℝ[X] →ₗ[ℝ] ℝ := {
      toFun q := ∫ x, v x * q.eval ⟪e,D x⟫ ∂ρ
      map_add' q r := by
        rw [← integral_add (poly_int hD h1 hv he q) (poly_int hD h1 hv he r)]
        simp only [eval_add, mul_add]
      map_smul' c q := by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        simp only [eval_smul, smul_eq_mul, mul_left_comm] }
    exact functional_zero φ (fun q k hq => h e he q k hq) p
  refine zero_of_characters hD hv (fun y => ?_) hB
  obtain ⟨e,r,he,hr⟩ : ∃ (e : V) (r : ℝ), ‖e‖ = 1 ∧ y = r • e := by
    by_cases hy : y = 0
    · exact ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, 0,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0, by simp [hy]⟩
    · exact ⟨‖y‖⁻¹ • y, ‖y‖, norm_smul_inv_norm hy, by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]⟩
  let F (k : ℕ) (x : X) : ℂ := ((r:ℂ)*Complex.I)^k/(k.factorial:ℂ) *
    ((v x * (Polynomial.X^k : ℝ[X]).eval ⟪e,D x⟫ : ℝ) : ℂ)
  have hF (k : ℕ) : Integrable (F k) ρ :=
    ((poly_int hD h1 hv he (Polynomial.X^k)).ofReal (𝕜 := ℂ)).const_mul _
  have hz (k : ℕ) : ∫ x, F k x ∂ρ = 0 := by
    simp only [F]
    rw [integral_const_mul, integral_complex_ofReal, hp e he, Complex.ofReal_zero, mul_zero]
  have hn (k : ℕ) (x : X) : ‖F k x‖ ≤ |r|^k/k.factorial * ‖v x‖ := by
    simp only [F, eval_pow, eval_X, norm_mul, norm_div, norm_pow, Complex.norm_real,
      Complex.norm_I, mul_one, Complex.norm_natCast, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (height_le he (h1 x)))) (by positivity)
  have hs : Summable fun k => ∫ x, ‖F k x‖ ∂ρ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) ((Real.summable_pow_div_factorial |r|).mul_right (∫ x, ‖v x‖ ∂ρ))
    rw [← integral_const_mul]
    exact integral_mono (hF k).norm (hv.norm.const_mul _) (hn k)
  have h2 := hasSum_integral_of_summable_integral_norm hF hs
  simp only [hz] at h2
  have h3 := h2.unique hasSum_zero
  rw [← h3]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h4 := (NormedSpace.expSeries_div_hasSum_exp ((r:ℂ)*Complex.I*(⟪e,D x⟫:ℝ))).mul_left (v x : ℂ)
  dsimp only
  rw [hr, real_inner_smul_right, real_inner_comm]
  have h5 : HasSum (fun k => F k x)
      ((v x : ℂ) * NormedSpace.exp ((r:ℂ)*Complex.I*(⟪e,D x⟫:ℝ))) := by
    refine h4.congr_fun fun k => ?_
    simp only [F, eval_pow, eval_X]
    push_cast
    ring
  rw [h5.tsum_eq, ← Complex.exp_eq_exp_ℂ]
  push_cast
  ring_nf

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

theorem zero_of_rectangles {w : Y × X → ℝ} (hw : Integrable w (μ.prod ρ))
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∫ z in A ×ˢ B, w z ∂μ.prod ρ = 0) :
    w =ᵐ[μ.prod ρ] 0 := by
  have f1 := part_finite hw
  have f2 := part_finite hw.neg
  change IsFiniteMeasure (part (μ.prod ρ) fun x => -w x) at f2
  refine zero_of_parts hw (Measure.ext_prod fun {A B} hA hB => ?_)
  have h1 := set_parts hw (hA.prod hB)
  rw [h A B hA hB] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (sub_eq_zero.mp h1.symm)

/-- Joint uniqueness. The direction map is injective off a null set. -/
theorem product_zero [StandardBorelSpace X] (hD : Measurable D) (h1 : ∀ x, ‖D x‖ = 1)
    {S : Set X} (hS : MeasurableSet S) (hc : ∀ᵐ x ∂ρ, x ∈ S) (hi : InjOn D S)
    {w : Y × X → ℝ} (hw : Integrable w (μ.prod ρ))
    (h : ∀ A, MeasurableSet A → ∀ e, ‖e‖ = 1 → ∀ p k, Eigen p k →
      ∫ z in A ×ˢ univ, w z * p.eval ⟪e,D z.2⟫ ∂μ.prod ρ = 0) : w =ᵐ[μ.prod ρ] 0 := by
  refine zero_of_rectangles hw fun A C hA hC => ?_
  have hwA : Integrable w ((μ.restrict A).prod ρ) := by
    have := hw.integrableOn (s := A ×ˢ univ)
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at this
  let v (x : X) := ∫ y in A, w (y,x) ∂μ
  have hv : Integrable v ρ := hwA.integral_prod_right
  have h2 : ∀ e, ‖e‖ = 1 → ∀ p k, Eigen p k → ∫ x, v x * p.eval ⟪e,D x⟫ ∂ρ = 0 := by
    intro e he p k hp
    have h3 := h A hA e he p k hp
    rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _
      (poly_int (D := fun z : Y × X => D z.2) (hD.comp measurable_snd) (fun z => h1 _) hwA he p)]
      at h3
    simpa only [v, integral_mul_const] using h3
  have hB : MeasurableSet (D '' (C ∩ S)) := (hC.inter hS).image_of_measurable_injOn hD
    (hi.mono inter_subset_right)
  have h4 := total hD h1 hv h2 hB
  have h5 : (D ⁻¹' (D '' (C ∩ S)) : Set X) =ᵐ[ρ] C := by
    filter_upwards [hc] with x hx
    refine ⟨?_, fun hxC => ⟨x,⟨hxC,hx⟩,rfl⟩⟩
    rintro ⟨y,hy,hyx⟩
    rw [← hi hy.2 hx hyx]
    exact hy.1
  rw [setIntegral_congr_set h5] at h4
  have hwC : Integrable w ((μ.restrict A).prod (ρ.restrict C)) := by
    have := hw.integrableOn (s := A ×ˢ C)
    rwa [IntegrableOn, ← Measure.prod_restrict] at this
  rw [← Measure.prod_restrict, integral_prod_symm _ hwC]
  exact h4

end Ordered.Charts.Zonal
end
