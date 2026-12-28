-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairSlope
public import Ordered.Proofs.TruePairConcavity

/-! A zero-field Lebowitz bound from four reflected copies. We use a
symmetrized observable, so the odd cross terms cancel identically. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Lebowitz
open Parity Bulk.Four

variable {I : Type}
def A (i j : I) (z : Config I) := z.1 i * z.1 j + z.2 i * z.2 j
def B (i j : I) (z : Config I) := z.1 i * z.2 j + z.1 j * z.2 i
def plus (i j : I) (z : Config I) := A i j z + B i j z
def minus (i j : I) (z : Config I) := A i j z - B i j z
def combo (i j k : I) (z : Config I) := A i j z * A k k z - B i j z * B k k z

def obs (i j k : I) (z : Quad I) :=
  (plus k k z.1 * plus i j z.2 + minus i j z.1 * minus k k z.2) +
  (plus i j z.1 * plus k k z.2 + minus k k z.1 * minus i j z.2) -
  2 * (combo i j k z.1 + combo i j k z.2)

theorem sign (i j k : I) (z : Quad I) :
    SignPositive (fun s => obs i j k (sample z s)) := by
  have eq (u : Quad I) : obs i j k u = 8 * (
      (y u i 0 * y u j 1 + y u i 1 * y u j 0) * (y u k 2 * y u k 3) +
      (y u i 2 * y u j 3 + y u i 3 * y u j 2) * (y u k 0 * y u k 1)) := by
    simp [obs,combo,plus,minus,A,B,y,reflect,Four.row]
    ring
  have hy (u : I) (c) : SignPositive (fun s : Signs I => y (sample z s) u c) := by
    simp_rw [y_sample]
    exact .mul (.const (abs_nonneg _)) (.coord _)
  simp_rw [eq]
  exact .mul (.const (by norm_num))
    (.add (.mul (.add ((hy _ _).mul (hy _ _)) ((hy _ _).mul (hy _ _))) ((hy _ _).mul (hy _ _)))
      (.mul (.add ((hy _ _).mul (hy _ _)) ((hy _ _).mul (hy _ _))) ((hy _ _).mul (hy _ _))))

variable [Fintype I] (J : I → I → ℝ) (r l : I → ℝ)

lemma positive (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    {F : Quad I → ℝ} (hF : Integrable F (prob J r l))
    (h : ∀ z, SignPositive (fun s => F (sample z s))) :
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
    exact ((density_signs J r l hj hl z).mul (h z)).sum_nonneg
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


def fourth (i j k : I) := ∫ x, x i * x j * (x k * x k) ∂gibbsMeasure J 0 r l

lemma int4 (hl : ∀ i, 0 < l i) (i j k : I) :
    Integrable (fun x => x i * x j * (x k * x k)) (gibbsMeasure J 0 r l) := by
  simpa [Fin.prod_univ_four,mul_assoc] using
    integrable_coordProd J 0 r l hl Finset.univ ![i,j,k,k]

lemma value_combo (hl : ∀ i, 0 < l i) (i j k : I) :
    Value (twoCopies J r l) (combo i j k)
      (2 * fourth J r l i j k + 2 * Pair.G J r l i j * Pair.G J r l k k -
        4 * Pair.G J r l i k * Pair.G J r l j k) := by
  have : IsProbabilityMeasure (gibbsMeasure J 0 r l) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have h₄ : Value (gibbsMeasure J 0 r l) (fun x => x i * x j * (x k * x k))
      (fourth J r l i j k) := ⟨int4 J r l hl i j k,rfl⟩
  have h₂ := Pair.valG J r l hl
  have he := ((h₄.left.add h₄.right).add
    (((h₂ i j).tensor (h₂ k k)).add ((h₂ k k).tensor (h₂ i j)))).sub
    ((((h₂ i k).tensor (h₂ j k)).add ((h₂ j k).tensor (h₂ i k))).scale 2)
  convert! he using 1
  · funext z; unfold combo A B; ring
  · ring

lemma value_signs (hl : ∀ i, 0 < l i) (i j : I) :
    Value (twoCopies J r l) (plus i j) (2 * Pair.G J r l i j) ∧
    Value (twoCopies J r l) (minus i j) (2 * Pair.G J r l i j) := by
  have : IsProbabilityMeasure (gibbsMeasure J 0 r l) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have hx (u : I) : Value (gibbsMeasure J 0 r l) (fun x => x u) 0 := by
    refine ⟨?_,?_⟩
    · simpa using integrable_eval J 0 r l hl (MvPolynomial.X u)
    · have hh := Field.m_neg J r l hl 0 u
      rw [neg_zero] at hh
      change Field.m J r l 0 u = 0
      linarith
  have h₂ := Pair.valG J r l hl i j
  have ha : Value (twoCopies J r l) (A i j) (2*Pair.G J r l i j) := by
    rw [two_mul]
    exact h₂.left.add h₂.right
  have hb : Value (twoCopies J r l) (B i j) 0 := by
    simpa only [zero_mul,zero_add] using! (((hx i).tensor (hx j)).add ((hx j).tensor (hx i)))
  exact ⟨by simpa only [add_zero] using! ha.add hb, by simpa only [sub_zero] using! ha.sub hb⟩

theorem fourth_le (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) (i j k : I) :
    fourth J r l i j k - Pair.G J r l i j * Pair.G J r l k k ≤
      2 * Pair.G J r l i k * Pair.G J r l j k := by
  have : IsProbabilityMeasure (gibbsMeasure J 0 r l) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have : IsProbabilityMeasure (twoCopies J r l) := by unfold twoCopies; infer_instance
  obtain ⟨p,q⟩ := value_signs J r l hl k k
  obtain ⟨a,b⟩ := value_signs J r l hl i j
  have hh := value_combo J r l hl i j k
  have he := (((p.tensor a).add (b.tensor q)).add
    ((a.tensor p).add (q.tensor b))).sub ((hh.left.add hh.right).scale 2)
  have h := (positive J r l hj hl (F := obs i j k) he.1 (sign i j k)).trans_eq he.2
  linarith only [h]

end Lebowitz
end Ordered.TruePair
end
