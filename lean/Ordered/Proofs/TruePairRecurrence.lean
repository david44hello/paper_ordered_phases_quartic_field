-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairSmear

/-! Four-copy estimate for arbitrary nonnegative smears and all even
orders. Constants may depend on the order but not on the graph. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk

namespace Moments
open Four Parity

def mixedSum (k : ℕ) (x : Row) := ∑ i : Fin 4, (x i ^ 2)^k * (mass x - x i ^ 2)

theorem le_mass (x : Row) (i : Fin 4) : x i ^ 2 ≤ mass x := by
  have he : mass x = ∑ j : Fin 4, x j ^ 2 := by rw [Fin.sum_univ_four,mass]
  rw [he]
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma quartic (x : Row) (i : Fin 4) :
    16 * mark (reflect x) ≤ -(mass x)^2 + 8 * mass x * (mass x - x i ^ 2) := by
  have h : 16 * mark (reflect x) ≤ -(mass x)^2 + 4 * ((mass x)^2 - fourth x) := by
    simp only [mass,fourth,mark,reflect,LinearMap.coe_mk,AddHom.coe_mk]
    linear_combination 4 * sq_nonneg (x 0*x 1 - x 2*x 3) +
      4 * sq_nonneg (x 0*x 2) + 4 * sq_nonneg (x 0*x 3) +
      4 * sq_nonneg (x 1*x 2) + 4 * sq_nonneg (x 1*x 3)
  have h4 : (x i)^4 ≤ fourth x := by
    rw [show fourth x = ∑ j : Fin 4, x j ^ 4 by rw [Fin.sum_univ_four,fourth]]
    exact Finset.single_le_sum (f := fun j => x j ^ 4) (fun _ _ => by positivity) (Finset.mem_univ i)
  linarith only [h,h4,sq_nonneg (mass x - x i ^ 2)]

lemma mark_le (x : Row) (k : ℕ) :
    16 * (mass (reflect x))^k * mark (reflect x) ≤
      8 * 4^(k+1) * mixedSum (k+1) x - (x 0 ^ 2)^(k+2) := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j : Fin 4 => x j ^ 2) Finset.univ_nonempty
  have hm : mass x ≤ 4 * x i ^ 2 := by
    unfold mass
    linarith [hi 0 (Finset.mem_univ _),hi 1 (Finset.mem_univ _),
      hi 2 (Finset.mem_univ _),hi 3 (Finset.mem_univ _)]
  have hp := (sq_nonneg _).trans (le_mass x i)
  have hs : (x i ^ 2)^(k+1) * (mass x - x i ^ 2) ≤ mixedSum (k+1) x :=
    Finset.single_le_sum (f := fun j => (x j ^ 2)^(k+1) * (mass x - x j ^ 2))
      (fun j _ => mul_nonneg (by positivity) (sub_nonneg.mpr (le_mass x j))) (Finset.mem_univ _)
  rw [mass_reflect,mul_comm 16,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (quartic x i) (pow_nonneg hp k)).trans ?_
  calc
    _ = 8 * (mass x)^(k+1) * (mass x - x i ^ 2) - mass x ^ (k+2) := by
      rw [pow_add,pow_add]; ring
    _ ≤ 8 * (4 * x i ^ 2)^(k+1) * (mass x - x i ^ 2) - (x 0 ^ 2)^(k+2) :=
      sub_le_sub (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hm _) (by norm_num))
        (sub_nonneg.mpr (le_mass x i))) (pow_le_pow_left₀ (sq_nonneg _) (le_mass x 0) _)
    _ = 8 * 4^(k+1) * ((x i ^ 2)^(k+1) * (mass x - x i ^ 2)) - (x 0 ^ 2)^(k+2) := by
      rw [mul_pow]; ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl

variable {I : Type} [Fintype I]

def vector (f : I → ℝ) (z : Quad I) : Row :=
  ![smear f 1 z.1.1,smear f 1 z.1.2,smear f 1 z.2.1,smear f 1 z.2.2]

lemma vector_eq (f : I → ℝ) (z : Quad I) (k : Fin 4) :
    vector f z k = ∑ i, f i * Four.row z i k := by
  fin_cases k <;> simp [vector,smear,Four.row]

lemma rotated (f : I → ℝ) (z : Quad I) (k : Fin 4) :
    reflect (vector f z) k = ∑ i, f i * y z i k := by
  simp only [y,reflect,LinearMap.coe_mk,AddHom.coe_mk,vector_eq,← Finset.sum_add_distrib,
    Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma sign_row {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (z : Quad I) (k : Fin 4) :
    SignPositive (fun s => reflect (vector f (sample z s)) k) := by
  simp_rw [rotated,y_sample]
  exact signs_sum _ fun i => .mul (.const (hf i)) (.mul (.const (abs_nonneg _)) (.coord _))

lemma sign_mark {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (z : Quad I) (k : ℕ) :
    SignPositive (fun s => 16 * mass (reflect (vector f (sample z s)))^k *
      mark (reflect (vector f (sample z s)))) := by
  have h := sign_row hf z
  have a (i) := signs_pow (h i) 2
  have b := signs_pow (SignPositive.add (.add (.add (a 0) (a 1)) (a 2)) (a 3)) k
  exact .mul (.mul (.const (by norm_num)) b)
    (.mul (.mul (.mul (h 0) (h 1)) (h 2)) (h 3))

variable (J : I → I → ℝ) (r l : I → ℝ)
/-- Lower bounds by an even factor times the four-spin monomial can
be integrated without expanding any infinite series. -/
lemma lower (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (k : ℕ) {F : Quad I → ℝ} (hF : Integrable F (prob J r l))
    (h : ∀ z, 16 * mass (reflect (vector f z))^k * mark (reflect (vector f z)) ≤ F z) :
    0 ≤ ∫ z, F z ∂prob J r l := by
  have hm : Measurable (fun z => ENNReal.ofReal (dens J r l z)) := by
    have hp : Continuous (pairDensity J r l) :=
      ((continuous_density J 0 r l).comp continuous_fst).mul
        ((continuous_density J 0 r l).comp continuous_snd)
    exact ((hp.comp continuous_fst).mul (hp.comp continuous_snd)).measurable.ennreal_ofReal
  have hr (z : Quad I) : (ENNReal.ofReal (dens J r l z)).toReal = dens J r l z :=
    ENNReal.toReal_ofReal (dens_nonneg J r l hl z)
  rw [prob_eq J r l hl,integrable_withDensity_iff_integrable_smul' hm (by simp)] at hF
  rw [prob_eq J r l hl,integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [hr,smul_eq_mul] at hF ⊢
  let G := fun z => dens J r l z * F z
  have hsign (z : Quad I) : 0 ≤ ∑ s : Signs I, G (flip s z) := by
    rw [← Equiv.sum_comp (Parity.shift (orient z))]
    have hp := (density_signs J r l hj hl z).mul (sign_mark hf z k)
    refine hp.sum_nonneg.trans (Finset.sum_le_sum fun s _ => ?_)
    exact mul_le_mul_of_nonneg_left (h (sample z s)) (dens_nonneg J r l hl _)
  have hi (s : Signs I) : Integrable (fun z => G (flip s z)) :=
    (preserving s).integrable_comp_of_integrable hF
  have he (s : Signs I) : (∫ z, G (flip s z)) = ∫ z, G z := by
    have hp := preserving s
    have hu : AEStronglyMeasurable G (Measure.map (flip s) volume) := by
      rw [hp.map_eq]
      exact hF.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hu, hp.map_eq]
  have hsum : 0 ≤ ∫ z, ∑ s : Signs I, G (flip s z) := integral_nonneg hsign
  rw [integral_finsetSum _ (fun s _ => hi s)] at hsum
  simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
  exact nonneg_of_mul_nonneg_right hsum (by positivity)


end Moments
end Ordered.TruePair
end
