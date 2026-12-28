-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientSecond

/-! The Gaussian increment estimate for Duhamel. Compare the variance of
each linear reading with the root field at twice the upper scale. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {d q s t : ℝ}

namespace IncGaussian

def K (d : ℝ) := max (Concrete.normalConstant d) 0

theorem K_nonneg (d : ℝ) : 0 ≤ K d := le_max_right _ _

lemma read_law (b : I → ℝ) :
    (white I).map (Site.read 0 b) =
      (gaussianReal 0 1).map (fun x => Real.sqrt (∑ i, b i ^ 2) * x) := by
  have hw : HasGaussianLaw (id : (I → ℝ) → (I → ℝ)) (white I) := by
    refine ⟨measurable_id.aemeasurable,?_⟩
    rw [Measure.map_id,white_eq]
    infer_instance
  have hg : HasGaussianLaw (Site.read 0 b) (white I) := by
    have he : Site.read 0 b = fun z => Site.vec b z := by
      funext z
      rw [Site.apply_vec,Site.read,zero_add]
    rw [he]
    exact hw.map_fun (Site.vec b)
  have hz := Site.first (white_standard I) 0 b
  have hv : Var[Site.read 0 b; white I] = ∑ i, b i ^ 2 := by
    rw [variance_eq_integral hg.aemeasurable,hz]
    simpa only [sub_zero,zero_pow (by decide : 2 ≠ 0),zero_add] using
      Site.second (white_standard I) 0 b
  have hp : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hg.map_eq_gaussianReal,hz,hv,gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  ext
  simp [Real.sq_sqrt hp,Real.toNNReal_of_nonneg hp]

lemma read_moment (b : I → ℝ) :
    (∫ z, Site.read 0 b z ^ 128 ∂white I) =
      normalMoment * (∑ i, b i ^ 2)^64 := by
  have hu : Measurable (fun x : ℝ => x^128) := by fun_prop
  have he := integral_map (μ := white I)
    (Site.polynomial 0 b).smooth.continuous.measurable.aemeasurable
    hu.aestronglyMeasurable
  rw [read_law,integral_map (by fun_prop) hu.aestronglyMeasurable] at he
  refine he.symm.trans ?_
  have hp : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : Real.sqrt (∑ i, b i ^ 2)^128 = (∑ i, b i ^ 2)^64 := by
    rw [show 128 = 2*64 by rfl,pow_mul,Real.sq_sqrt hp]
  simp_rw [mul_pow,hv,integral_const_mul]
  exact mul_comm _ _

variable {g : TruePair.Model I}

lemma cost_moment (p : Heat g) (M : Modes (I → ℝ) I) (t : ℝ) (σ : I → ℝ) :
    Integrable (fun z => p.cost t (noiseMap M.b σ z)) (white I) ∧
    (∫ z, p.cost t (noiseMap M.b σ z) ∂white I) =
      ∑ k : Index I, p.weight t k *
        (normalMoment * (∑ i, (σ i * TruePair.Block.coord k (M.b i))^2)^64) := by
  have he (k : Index I) (z : I → ℝ) :
      TruePair.Block.coord k (noiseMap M.b σ z) =
        Site.read 0 (fun i => σ i * TruePair.Block.coord k (M.b i)) z := by
    change TruePair.Block.coord k (∑ i, (σ i * z i) • M.b i) = _
    rw [map_sum,Site.read,zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    ring
  have hi (k : Index I) : Integrable (fun z =>
      p.weight t k * (TruePair.Block.coord k (noiseMap M.b σ z))^128) (white I) :=
    ((white_standard I).moment _
      ((Test.linear ((TruePair.Block.coord k).toContinuousLinearMap.comp (noiseMap M.b σ))).pow 128)).const_mul _
  unfold TruePair.Block.Heat.cost
  refine ⟨integrable_finsetSum _ fun k _ => hi k,?_⟩
  rw [integral_finsetSum _ (fun k _ => hi k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [he,integral_const_mul,read_moment]

theorem cost_mono (p : Heat g) (M : Modes (I → ℝ) I) (ht : 0 < t)
    {σ τ : I → ℝ} (h : ∀ i, σ i ^ 2 ≤ τ i ^ 2) :
    (∫ z, p.cost t (noiseMap M.b σ z) ∂white I) ≤
      ∫ z, p.cost t (noiseMap M.b τ z) ∂white I := by
  rw [(cost_moment p M t σ).2,(cost_moment p M t τ).2]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ normal_nonneg) (p.weight_pos ht k)
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_le_sum fun i _ => ?_) 64
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

variable {M : Modes (I → ℝ) I}

/-- White noise scaled to variance 2t in the orthonormal coordinates. -/
lemma graph_normal (ho : M.Orthonormal g.w) (ht : 0 ≤ t) :
    TruePair.Block.Normal g (white I) t
      (noiseMap M.b (fun _ => Real.sqrt (2*t))) := by
  let X := noiseMap M.b (fun _ => Real.sqrt (2*t))
  refine ⟨X.continuous.measurable,fun f => ?_⟩
  let b := fun i => Real.sqrt (2*t) * smear g.w f (M.b i)
  have he : smear g.w f ∘ X = Site.read 0 b := by
    funext z
    change smear g.w f (M.synth (fun i => Real.sqrt (2*t) * z i)) = _
    rw [M.smear_synth,Site.read,zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold b
    ring
  have hv : (∑ i, b i ^ 2) = TruePair.Block.variance t g.w f := by
    simp only [b,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*t)]
    rw [← Finset.mul_sum,Modes.parseval ho f,TruePair.Block.variance]
  change (white I).map (smear g.w f ∘ X) = _
  rw [he,read_law,hv]

lemma root_bound {p : Heat g} {P D V : ℝ}
    (hr : NoiseRows p t P D (M.root t)) (ho : M.Orthonormal g.w)
    (ht : 0 < t) (hp : 0 ≤ P) (hv : ∑ i, g.w i ≤ V) :
    (∫ z, p.cost t (noiseMap M.b
      (fun i => M.rootCoeff t i * Real.sqrt (2*t)) z) ∂white I) ≤
      noiseConst P D V * t^32 := by
  let X := noiseMap M.b (fun _ => Real.sqrt (2*t))
  have hi (f : (I → ℝ) →ₗ[ℝ] ℝ) :
      Integrable (fun z => f (X z)^128) (white I) :=
    (white_standard I).moment _ ((Test.linear (f.toContinuousLinearMap.comp X)).pow 128)
  have he (z : I → ℝ) :
      noiseMap M.b (fun i => M.rootCoeff t i * Real.sqrt (2*t)) z =
        TruePair.Block.act g (M.root t) (X z) := by
    change M.synth (fun i => M.rootCoeff t i * Real.sqrt (2*t) * z i) =
      TruePair.Block.act g (M.root t) (M.synth (fun i => Real.sqrt (2*t) * z i))
    rw [Modes.root_act ho]
    simp only [mul_assoc]
  simp_rw [he]
  exact hr.terminal ht hp hv (graph_normal ho ht.le) hi

omit [Fintype I] in
lemma inc_le (M : Modes (I → ℝ) I) (hs : 0 < s) (ht : s < t) (i : I) :
    M.inc s t i ^ 2 ≤ (M.rootCoeff t i * Real.sqrt (2*t))^2 := by
  have ht' := hs.trans ht
  have hi : 0 < M.r s i - M.r t i := Real.sqrt_pos.mp (M.inc_pos hs ht i)
  rw [Modes.inc,Real.sq_sqrt hi.le,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*t),
    M.root_scaled ht'.le]
  have hm := M.pos i
  unfold Modes.r
  exact sub_le_sub
    (inv_anti₀ (by positivity : 0 < M.mass i + 0) (by linarith))
    (inv_anti₀ (add_pos hm ht') (by linarith))

/-- The 128th moment of the Gaussian increment in the heat norm at t. -/
theorem bound (B : Concrete I d q) (he : HeatEquation B.heat)
    (hs : 1 ≤ s) (ht : s < t) :
    Integrable (fun z => B.heat.cost t (B.M.translate s 0 t z)) (white I) ∧
    (∫ z, B.heat.cost t (B.M.translate s 0 t z) ∂white I) ≤ K d * t^32 := by
  have ht' := hs.trans ht.le
  have hp := zero_lt_one.trans_le ht'
  have hreg := regular B.path B.a.heat rfl rfl
  have hr := RootEstimate.rows hreg he B.ortho B.massOne rfl
    B.a.heat.sizes.volume ht'
  have hroot := root_bound hr B.ortho hp
    (mul_nonneg (by norm_num) hreg.nonneg) B.a.heat.sizes.volume
  have hinc := cost_mono B.heat B.M hp (inc_le B.M (zero_lt_one.trans_le hs) ht)
  have hk : Concrete.normalConstant d ≤ K d := le_max_left _ _
  have hy (z : I → ℝ) :
      B.M.translate s 0 t z = noiseMap B.M.b (B.M.inc s t) z := by
    change (0 : I → ℝ) + noiseMap B.M.b (B.M.inc s t) z = _
    exact zero_add _
  simp_rw [hy]
  exact ⟨(cost_moment B.heat B.M t (B.M.inc s t)).1,
    hinc.trans (hroot.trans (mul_le_mul_of_nonneg_right hk (by positivity)))⟩

end IncGaussian

end Ordered.ScaleEvolution
end
