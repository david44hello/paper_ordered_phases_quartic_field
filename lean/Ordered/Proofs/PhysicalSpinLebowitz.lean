-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairConcavity

/-! Section 8. Lebowitz's positive-field bound for two squared spins.
Two pairs of independent replicas have fields (-h,-h) and (h,-h).
After reflection the field is concentrated on a single coordinate.
Differences of the two sum products and of the two difference products
have opposite covariance sign. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic
open scoped Classical ENNReal Topology
open Ordered.TruePair
open Ordered.TruePair.Field
open Ordered.Bulk.Four
open Ordered.Parity

namespace Lebowitz
variable {I : Type}

def plus (i j : I) (x : Config I) := (x.1 i + x.2 i) * (x.1 j + x.2 j)
def minus (i j : I) (x : Config I) := (x.1 i - x.2 i) * (x.1 j - x.2 j)
def sqDiff (i j : I) (x : Config I) :=
  (x.1 i * x.1 i - x.2 i * x.2 i) * (x.1 j * x.1 j - x.2 j * x.2 j)

def observable (i j : I) (z : Quad I) :=
  (plus i j z.1 * plus i j z.2 + minus i j z.1 * minus i j z.2) -
    (sqDiff i j z.1 + sqDiff i j z.2)

theorem sign (i j : I) (z : Quad I) :
    SignPositive (fun s => observable i j (sample z s)) := by
  have he (u : Quad I) : observable i j u =
      4 * (y u i 2 * y u j 3 + y u i 3 * y u j 2) *
        (y u i 0 * y u j 1 + y u i 1 * y u j 0) := by
    simp [observable,plus,minus,sqDiff,y,reflect,Ordered.Bulk.Four.row]
    ring
  have hy (u : I) (k) : SignPositive (fun s : Signs I => y (sample z s) u k) := by
    simp_rw [y_sample]
    exact .mul (.const (abs_nonneg _)) (.coord _)
  simp_rw [he]
  exact .mul (.mul (.const (by norm_num)) (.add ((hy _ _).mul (hy _ _)) ((hy _ _).mul (hy _ _))))
    (.add ((hy _ _).mul (hy _ _)) ((hy _ _).mul (hy _ _)))

variable [Fintype I] (J : I → I → ℝ) (r l : I → ℝ)

-- Generalize the sign test of TruePair.Field.weighted from its
-- second-order insertion to a polynomial with a positive sign expansion.
lemma weighted (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) {H h : I → ℝ}
    (hp : ∀ i, 0 ≤ h i) (hh : ∀ i, h i ≤ H i)
    {F : Quad I → ℝ} (hs : ∀ z, SignPositive (fun s => F (sample z s)))
    (hint : Integrable F ((μ J r l (-H) (-H)).prod (μ J r l h (-h)))) :
    0 ≤ ∫ z, F z ∂(μ J r l (-H) (-H)).prod (μ J r l h (-h)) := by
  let D := prodD J r l H h
  have he : (μ J r l (-H) (-H)).prod (μ J r l h (-h)) =
      volume.withDensity (fun z => ENNReal.ofReal (D z)) := by
    rw [pd_law J r l hl,pd_law J r l hl,prod_withDensity
      (pd_cont _ _ _ _ _).measurable.ennreal_ofReal
      (pd_cont _ _ _ _ _).measurable.ennreal_ofReal,Measure.volume_eq_prod]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (pd_pos J r l hl _ _ z.1)).symm
  have hm : Measurable (fun z => ENNReal.ofReal (D z)) :=
    (((pd_cont J r l (-H) (-H)).comp continuous_fst).mul
      ((pd_cont J r l h (-h)).comp continuous_snd)).measurable.ennreal_ofReal
  have hr (z : Quad I) : (ENNReal.ofReal (D z)).toReal = D z :=
    ENNReal.toReal_ofReal (mul_nonneg (pd_pos J r l hl _ _ _) (pd_pos J r l hl _ _ _))
  rw [he,integrable_withDensity_iff_integrable_smul' hm (by simp)] at hint
  rw [he,integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [hr,smul_eq_mul] at hint ⊢
  let R := fun h => partitionFn J 0 r l / partitionFn J h r l
  have rp (h) : 0 ≤ R h := div_nonneg (partitionFn_pos _ _ _ _ hl).le (partitionFn_pos _ _ _ _ hl).le
  let G := fun z => D z * F z
  have hsign (z : Quad I) : 0 ≤ ∑ s : Signs I, G (flip s z) := by
    rw [← Equiv.sum_comp (Parity.shift (orient z))]
    have hk := mul_nonneg (mul_nonneg (rp (-H)) (rp (-H))) (mul_nonneg (rp h) (rp (-h)))
    refine (signs_exp (fields_pos r hp hh z) (.mul (.const hk)
      (.mul (density_signs J r l hj hl z) (hs z)))).trans_eq ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    change _ = D (sample z s) * F (sample z s)
    unfold D prodD pd fields dens pairDensity R
    rw [density_eq hl J r r (-H) (sample z s).1.1,density_eq hl J r r (-H) (sample z s).1.2,
      density_eq hl J r r h (sample z s).2.1,density_eq hl J r r (-h) (sample z s).2.2]
    simp only [Real.exp_add]
    ring
  have hi (s : Signs I) : Integrable (fun z => G (flip s z)) :=
    (preserving s).integrable_comp_of_integrable hint
  have he (s : Signs I) : (∫ z, G (flip s z)) = ∫ z, G z := by
    have hp := preserving s
    have hu : AEStronglyMeasurable G (Measure.map (flip s) volume) := by
      rw [hp.map_eq]
      exact hint.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hu, hp.map_eq]
  have hsum : 0 ≤ ∫ z, ∑ s : Signs I, G (flip s z) := integral_nonneg hsign
  rw [integral_finsetSum _ (fun s _ => hi s)] at hsum
  simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
  exact nonneg_of_mul_nonneg_right hsum (by positivity)


def raw (h : I → ℝ) (i j : I) :=
  ∫ x, x i * x i * (x j * x j) ∂gibbsMeasure J h r l

lemma raw_integrable (hl : ∀ i, 0 < l i) (h : I → ℝ) (i j : I) :
    Integrable (fun x => x i * x i * (x j * x j)) (gibbsMeasure J h r l) := by
  simpa [Fin.prod_univ_four,mul_assoc] using
    integrable_coordProd J h r l hl Finset.univ ![i,i,j,j]

lemma raw_neg (hl : ∀ i, 0 < l i) (h : I → ℝ) (i j : I) :
    raw J r l (-h) i j = raw J r l h i j := by
  rw [raw,Ordered.TruePair.Field.neg _ _ _ hl]
  simp [raw]

lemma pair_values (hl : ∀ i, 0 < l i) (h k : I → ℝ) (i j : I) :
    Value (μ J r l h k) (plus i j)
      (e J r l h i j + e J r l k i j + (m J r l h i*m J r l k j + m J r l h j*m J r l k i)) ∧
    Value (μ J r l h k) (minus i j)
      (e J r l h i j + e J r l k i j - (m J r l h i*m J r l k j + m J r l h j*m J r l k i)) ∧
    Value (μ J r l h k) (sqDiff i j)
      (raw J r l h i j + raw J r l k i j -
        (e J r l h i i * e J r l k j j + e J r l h j j * e J r l k i i)) := by
  let ν := fun f => gibbsMeasure J f r l
  have inst (f) : IsProbabilityMeasure (ν f) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have hm (f) (u : I) : Value (ν f) (fun x => x u) (m J r l f u) := by
    refine ⟨?_,rfl⟩
    simpa using integrable_eval J f r l hl (MvPolynomial.X u)
  have he (f) (a b : I) : Value (ν f) (fun x => x a * x b) (e J r l f a b) :=
    ⟨integrable_pair _ _ _ _ hl a b,rfl⟩
  have hr (f) : Value (ν f) (fun x => x i*x i*(x j*x j)) (raw J r l f i j) :=
    ⟨raw_integrable J r l hl f i j,rfl⟩
  have hA := (left (he h i j) (ν k)).add (right (ν h) (he k i j))
  have hB := (tensor (hm h i) (hm k j)).add (tensor (hm h j) (hm k i))
  have hC := ((left (hr h) (ν k)).add (right (ν h) (hr k))).sub
    ((tensor (he h i i) (he k j j)).add (tensor (he h j j) (he k i i)))
  refine ⟨?_,?_,?_⟩
  · convert! hA.add hB using 1
    funext z; unfold plus; ring
  · convert! hA.sub hB using 1
    funext z; unfold minus; ring
  · convert! hC using 1
    funext z; unfold sqDiff; ring

/-- Single summand of the derivative estimate. C is the connected pair.
The factor 1/2 will come from differentiating the quadratic coefficient. -/
theorem bound (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    {h : I → ℝ} (hh : ∀ i, 0 ≤ h i) (i j : I) :
    raw J r l h i j - e J r l h i i * e J r l h j j ≤
      2 * (c J r l h i j ^ 2 + 2*m J r l h i*m J r l h j*c J r l h i j) := by
  have inst (f) : IsProbabilityMeasure (gibbsMeasure J f r l) :=
    isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have inst' (f g) : IsProbabilityMeasure (μ J r l f g) := by
    unfold μ
    infer_instance
  obtain ⟨a,b,d⟩ := pair_values J r l hl (-h) (-h) i j
  obtain ⟨p,q,u⟩ := pair_values J r l hl h (-h) i j
  have hv := ((tensor a p).add (tensor b q)).sub
    ((left d (μ J r l h (-h))).add (right (μ J r l (-h) (-h)) u))
  have he := (weighted J r l hj hl hh (fun _ => le_rfl) (F := observable i j)
    (sign i j) hv.1).trans_eq hv.2
  simp only [raw_neg _ _ _ hl,e_neg _ _ _ hl,m_neg _ _ _ hl] at he
  unfold c
  linarith only [he]

end Lebowitz
end Ordered.PhysicalSpin
end
