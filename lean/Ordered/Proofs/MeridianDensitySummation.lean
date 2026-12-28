-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.MeridianDensityCutoff
public import Ordered.Proofs.MeridianDensityReflection

/-! Section 22. Time inversion of the symmetric Fourier sums. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
namespace Ordered.MeridianDensity
open Pressure

open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

namespace Rings.TimeSpectrum

variable {P : Rings E} (Q : TimeSpectrum P) (x y : E) (t θ : ℝ)

def truncatedTerms (N : ℕ) (ξ : ℝ) :=
  cutoff (fun k => wave k θ *
    ∑ i, entry (P.basis k) x y i * (phase t ξ * inverse (P.omega k i) ξ)) N

theorem partial_eq (N : ℕ) (ξ : ℝ) :
    truncatedTerms (P := P) x y t θ N ξ =
      ∑ j, Q.amplitude x y t ξ j * cutoff (angularSum (Q.root ξ j) θ) N := by
  simp_rw [← cutoff_mul]
  rw [← cutoff_sum]
  unfold truncatedTerms
  congr 1
  funext k
  have h := Q.matrix_identity k ξ x y
  trans wave k θ * (phase t ξ * ∑ i, entry (P.basis k) x y i * inverse (P.omega k i) ξ)
  · congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [← h, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by unfold angularSum amplitude kernel rational; ring

theorem partial_integral (P : Rings E) (N : ℕ) :
    Integrable (truncatedTerms (P := P) x y t θ N) ∧
    (∫ ξ, truncatedTerms (P := P) x y t θ N ξ) =
      cutoff (fun k => wave k θ * P.covariance x y t k) N := by
  let f := fun k ξ => wave k θ *
    ∑ i, entry (P.basis k) x y i * (phase t ξ * inverse (P.omega k i) ξ)
  have hf (k) : Integrable (f k) := by
    unfold f
    apply Integrable.const_mul
    refine integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ _
    have hm : Measurable (phase t) := by unfold phase freq; fun_prop
    exact (inverse_integrable (zero_lt_one.trans_le (P.one_le _ _))).bdd_mul
      hm.aestronglyMeasurable (ae_of_all _ fun _ => (phase_norm _ _).le)
  have h1 := integrable_finsetSum (Finset.range (N+1)) (fun i _ => hf (i:ℤ))
  have h2 := integrable_finsetSum (Finset.range (N+1)) (fun i _ => hf (-(i:ℤ)))
  refine ⟨(h1.add h2).sub (hf 0),?_⟩
  change (∫ ξ, (∑ i ∈ Finset.range (N+1), f i ξ) +
    (∑ i ∈ Finset.range (N+1), f (-(i:ℤ)) ξ) - f 0 ξ) = _
  have ha : Integrable (fun ξ => (∑ i ∈ Finset.range (N+1), f i ξ) +
      (∑ i ∈ Finset.range (N+1), f (-(i:ℤ)) ξ)) := h1.add h2
  rw [integral_sub ha (hf 0), integral_add h1 h2,
    integral_finsetSum _ (f := fun i : ℕ => f i) (fun i _ => hf (i:ℤ)),
    integral_finsetSum _ (f := fun i : ℕ => f (-(i:ℤ))) (fun i _ => hf (-(i:ℤ)))]
  simp only [f, integral_const_mul,time_integral,cutoff]

variable {θ}

theorem partial_limit (hθ : θ ∈ Ioo 0 (2*π)) (ξ : ℝ) :
    Tendsto (fun N => truncatedTerms (P := P) x y t θ N ξ) atTop
      (𝓝 ((2*π) • Q.imageTerm x y t θ ξ)) := by
  simp_rw [Q.partial_eq, imageTerm, Finset.smul_sum]
  refine tendsto_finsetSum _ fun j _ => ?_
  rw [← mul_smul_comm]
  exact tendsto_const_nhds.mul (angular_converges hθ (Q.root_pos ξ j))

/-- Ordinary symmetric Fourier summation at all real longitude differences
in the open reflected interval, including zero time separation. -/
theorem cutoff_time (hθ : θ ∈ Ioo 0 (2*π)) :
    Tendsto (cutoff (fun k => wave k θ * P.coeff x y t k)) atTop
      (𝓝 (Q.image x y t θ)) := by
  let C := 2 * geometricBound θ + 1
  have hc : 0 ≤ C := by unfold C geometricBound; positivity
  have hi : Integrable (fun ξ => ∑ _ : Index E, majorant P x y ξ * C) :=
    integrable_finsetSum _ fun _ _ => (majorant_int x y P).mul_const _
  have ht : Tendsto (fun N => ∫ ξ, truncatedTerms (P := P) x y t θ N ξ) atTop
      (𝓝 (∫ ξ, (2*π) • Q.imageTerm x y t θ ξ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ξ => ∑ _ : Index E, majorant P x y ξ * C)
      (fun N => (partial_integral x y t θ P N).1.aestronglyMeasurable) hi
      (fun N => ae_of_all _ fun ξ => ?_)
      (ae_of_all _ (Q.partial_limit x y t hθ))
    rw [Q.partial_eq]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (cutoff_bound hθ (Q.root_pos ξ j) N)
      (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Q.dominated x y t ξ j) hc
  rw [integral_smul] at ht
  have h := ht.const_smul ((2*π)⁻¹)
  rw [inv_smul_smul₀ Real.two_pi_pos.ne'] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [(partial_integral x y t θ P N).2]
  simp only [cutoff, coeff, mul_smul_comm, smul_sub, smul_add, Finset.smul_sum]

end Rings.TimeSpectrum

variable {c : ℤ → ℂ} {a C : ℝ}

theorem Decay.cutoff (h : Decay c a C) {z : ℂ} (hz : |z.im| < a) :
    Tendsto (cutoff (fun k => wave k z * c k)) atTop (𝓝 (series c z)) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hz
  apply cutoff_limit
  apply Summable.hasSum
  refine Summable.of_norm_bounded ((geometric (a-d) (sub_pos.mpr hd')).mul_right C) ?_
  intro k
  rw [norm_mul]
  have h₁ : z ∈ strip d := hd
  refine (mul_le_mul (wave_growth k h₁) (h.le k) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

namespace Rings

variable (P : Rings E) {I : Type}

def truncation (x : I → E) (t θ c : I → ℝ) (N : ℕ) : Matrix I I ℂ :=
  Matrix.of fun i j => cutoff (fun k =>
    wave k (location (θ i) (c i) + conj (location (θ j) (c j))) *
    P.coeff (x i) (x j) (t i - t j) k) N

/-- Each finite list has a single cutoff. At equal times the imaginary
parts cancel exactly and the ordinary symmetric cutoff converges. -/
theorem truncation_limit (x : I → E) (t θ c : I → ℝ)
    (h : ∀ i, θ i ∈ Ioo 0 π) (hc : P.Compatible t c) :
    Tendsto (P.truncation x t θ c) atTop (𝓝 (P.crossMatrix x t θ c)) := by
  suffices h' : Tendsto (fun N i j => P.truncation x t θ c N i j) atTop
      (@nhds (I → I → ℂ) Pi.topologicalSpace (fun i j => P.crossMatrix x t θ c i j)) from h'
  refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => ?_))
  simp only [truncation,crossMatrix,Matrix.of_apply,cross]
  split_ifs with ht
  · have he : location (θ i) (c i) + conj (location (θ j) (c j)) = ↑(θ i + θ j) := by
      rw [(hc i j).1 ht]
      simp only [location,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_add]
      ring
    have ha : θ i + θ j ∈ Ioo 0 (2*π) :=
      ⟨add_pos (h i).1 (h j).1,by linarith [(h i).2,(h j).2]⟩
    rw [he,ht,sub_self,(P.spectrum.equal_time (x i) (x j) ha).limUnder_eq]
    exact P.spectrum.cutoff_time _ _ _ ha
  · refine (P.coeff_decay _ _ (sub_ne_zero.mpr ht)).cutoff ?_
    simpa [location, sub_eq_add_neg] using (hc i j).2 ht

namespace Sample

variable {P} (S : P.Sample)

/-- Finite-dimensional Wick contraction with symmetric Fourier cutoffs. -/
def gramAt (N : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (S.degree+1),
    wickGram (P.truncation S.x S.t S.θ S.c N) m (S.coeff m)

theorem gramAt_limit : Tendsto S.gramAt atTop (𝓝 S.gram) := by
  let f := fun A : Matrix (Fin S.labels) (Fin S.labels) ℂ =>
    ∑ m ∈ Finset.range (S.degree+1), wickGram A m (S.coeff m)
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro m _
    apply continuous_finsetSum
    intro σ _
    apply continuous_matrix
    intro i j
    simp only [Matrix.mul_apply,Matrix.submatrix_apply,powerKernel,Matrix.of_apply]
    refine continuous_finsetSum _ fun v _ => continuous_const.mul ?_
    refine continuous_finsetSum _ fun w _ => Continuous.mul ?_ continuous_const
    exact continuous_finsetProd _ fun _ _ => continuous_id.matrix_elem _ _
  exact (hf.tendsto _).comp (P.truncation_limit S.x S.t S.θ S.c S.half S.ok)

end Sample

end Rings

end Ordered.MeridianDensity
end
