-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairFKG
public import Ordered.Proofs.TruePairComparison

/-! Monotonicity of the connected pair with the external field.
Use two copies at field -H and two at opposite fields h and -h.
After reflection the four fields are 0, 0, H+h and H-h. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Field
open Parity Bulk.Four

variable {I : Type} [Fintype I] (J : I → I → ℝ) (r l : I → ℝ)

def m (h : I → ℝ) (i : I) := ∫ x, x i ∂gibbsMeasure J h r l
def e (h : I → ℝ) (i j : I) := ∫ x, x i * x j ∂gibbsMeasure J h r l
def c (h : I → ℝ) (i j : I) := e J r l h i j - m J r l h i * m J r l h j

lemma flip_weight (h x : I → ℝ) : weight J (-h) r l (-x) = weight J h r l x := by
  simp [weight,logWeight,(show Even 4 by decide).neg_pow]

lemma neg (hl : ∀ i, 0 < l i) (h : I → ℝ) (f : (I → ℝ) → ℝ) :
    (∫ x, f x ∂gibbsMeasure J (-h) r l) = ∫ x, f (-x) ∂gibbsMeasure J h r l := by
  rw [integral_gibbsMeasure _ _ _ _ hl,integral_gibbsMeasure _ _ _ _ hl,gibbsMean,gibbsMean,
    partitionFn,partitionFn]
  congr 1
  · rw [← integral_neg_eq_self]
    simp_rw [flip_weight]
  · rw [← integral_neg_eq_self]
    simp_rw [flip_weight]

lemma m_neg (hl : ∀ i, 0 < l i) (h : I → ℝ) (i : I) :
    m J r l (-h) i = -m J r l h i := by rw [m,neg _ _ _ hl]; simp [m,integral_neg]

lemma e_neg (hl : ∀ i, 0 < l i) (h : I → ℝ) (i j : I) :
    e J r l (-h) i j = e J r l h i j := by rw [e,neg _ _ _ hl]; simp [e]

def pd (h k : I → ℝ) (z : Config I) := density J h r l z.1 * density J k r l z.2
def μ (h k : I → ℝ) := (gibbsMeasure J h r l).prod (gibbsMeasure J k r l)

lemma pd_cont (h k : I → ℝ) : Continuous (pd J r l h k) :=
  ((continuous_density J h r l).comp continuous_fst).mul ((continuous_density J k r l).comp continuous_snd)

lemma pd_pos (hl : ∀ i, 0 < l i) (h k : I → ℝ) (z : Config I) : 0 ≤ pd J r l h k z :=
  mul_nonneg (density_pos _ _ _ _ hl _).le (density_pos _ _ _ _ hl _).le

lemma pd_law (hl : ∀ i, 0 < l i) (h k : I → ℝ) :
    μ J r l h k = volume.withDensity (fun z => ENNReal.ofReal (pd J r l h k z)) := by
  rw [μ,gibbsMeasure,gibbsMeasure,prod_withDensity (measurable_density _ _ _ _)
    (measurable_density _ _ _ _),Measure.volume_eq_prod]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul (density_pos J h r l hl z.1).le).symm

def fields (H h : I → ℝ) (z : Quad I) :=
  tilt r r (-H) z.1.1 + tilt r r (-H) z.1.2 + (tilt r r h z.2.1 + tilt r r (-h) z.2.2)

lemma fields_eq (H h : I → ℝ) (z : Quad I) :
    fields r H h z =
      ∑ i, ((H i + h i)*y z i 2 + (H i - h i)*y z i 3) := by
  simp only [fields,tilt,sub_self,zero_div,zero_mul,Finset.sum_const_zero,add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [y,reflect,Four.row]
  ring

lemma fields_pos {H h : I → ℝ} (hp : ∀ i, 0 ≤ h i) (hh : ∀ i, h i ≤ H i) (z : Quad I) :
    SignPositive (fun s => fields r H h (sample z s)) := by
  simp_rw [fields_eq,y_sample]
  exact signs_sum _ fun i => .add
    (.mul (.const (add_nonneg ((hp i).trans (hh i)) (hp i))) (.mul (.const (abs_nonneg _)) (.coord _)))
    (.mul (.const (sub_nonneg.mpr (hh i))) (.mul (.const (abs_nonneg _)) (.coord _)))

def pairDiff (i j : I) (z : Quad I) :=
  (z.2.1 i + z.2.2 i)*(z.2.1 j + z.2.2 j) - (z.1.1 i - z.1.2 i)*(z.1.1 j - z.1.2 j)

omit [Fintype I] in
lemma diff_sign (i j : I) (z : Quad I) :
    SignPositive (fun s => pairDiff i j (sample z s)) := by
  have he (u : Quad I) : pairDiff i j u =
      2 * (y u i 0*y u j 1 + y u i 1*y u j 0) := by
    simp [pairDiff,y,reflect,Four.row]
    ring
  simp_rw [he,y_sample]
  have hp (k : I) (m : Fin 4) :
      SignPositive (fun s : Signs I => |y z k m| * spin (s (k,m))) :=
    .mul (.const (abs_nonneg _)) (.coord _)
  exact .mul (.const (by norm_num)) (.add ((hp _ _).mul (hp _ _)) ((hp _ _).mul (hp _ _)))

def prodD (H h : I → ℝ) (z : Quad I) := pd J r l (-H) (-H) z.1 * pd J r l h (-h) z.2

lemma weighted (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i) {H h : I → ℝ}
    (hp : ∀ i, 0 ≤ h i) (hh : ∀ i, h i ≤ H i)
    (i j : I) (hint : Integrable (pairDiff i j) ((μ J r l (-H) (-H)).prod (μ J r l h (-h)))) :
    0 ≤ ∫ z, pairDiff i j z ∂(μ J r l (-H) (-H)).prod (μ J r l h (-h)) := by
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
  let G := fun z => D z * pairDiff i j z
  have hsign (z : Quad I) : 0 ≤ ∑ s : Signs I, G (flip s z) := by
    rw [← Equiv.sum_comp (Parity.shift (orient z))]
    have hk := mul_nonneg (mul_nonneg (rp (-H)) (rp (-H))) (mul_nonneg (rp h) (rp (-h)))
    refine (signs_exp (fields_pos r hp hh z) (.mul (.const hk)
      (.mul (density_signs J r l hj hl z) (diff_sign i j z)))).trans_eq ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    change _ = D (sample z s) * pairDiff i j (sample z s)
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

section Product
variable {α : Type} [MeasurableSpace α] {ν ξ : Measure α}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
  {f g : α → ℝ} {a b : ℝ}

lemma left (h : Value ν f a) (ξ : Measure α) [IsProbabilityMeasure ξ] :
    Value (ν.prod ξ) (fun x => f x.1) a :=
  ⟨h.1.comp_fst ξ,by rw [integral_fun_fst,probReal_univ,one_smul,h.2]⟩

lemma right (ν : Measure α) [IsProbabilityMeasure ν] (h : Value ξ g b) :
    Value (ν.prod ξ) (fun x => g x.2) b :=
  ⟨h.1.comp_snd ν,by rw [integral_fun_snd,probReal_univ,one_smul,h.2]⟩

lemma tensor (h : Value ν f a) (k : Value ξ g b) :
    Value (ν.prod ξ) (fun x => f x.1 * g x.2) (a*b) :=
  ⟨h.1.mul_prod k.1,by rw [integral_prod_mul,h.2,k.2]⟩
end Product

theorem decreasing (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    {H h : I → ℝ} (hp : ∀ i, 0 ≤ h i) (hh : ∀ i, h i ≤ H i) (i j : I) :
    c J r l H i j ≤ c J r l h i j := by
  let ν := fun k => gibbsMeasure J k r l
  have inst (k) : IsProbabilityMeasure (ν k) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have hv (k) (u : I) : Value (ν k) (fun x => x u) (m J r l k u) := by
    refine ⟨?_,rfl⟩
    simpa using integrable_eval J k r l hl (MvPolynomial.X u)
  have he (k) : Value (ν k) (fun x => x i * x j) (e J r l k i j) :=
    ⟨integrable_pair J k r l hl i j,rfl⟩
  have h₁ := ((left (he h) (ν (-h))).add (right (ν h) (he (-h)))).add
    ((tensor (hv h i) (hv (-h) j)).add (tensor (hv h j) (hv (-h) i)))
  have h₂ := ((left (he (-H)) (ν (-H))).add (right (ν (-H)) (he (-H)))).sub
    ((tensor (hv (-H) i) (hv (-H) j)).add (tensor (hv (-H) j) (hv (-H) i)))
  have hd := (right ((ν (-H)).prod (ν (-H))) h₁).sub (left h₂ ((ν h).prod (ν (-h))))
  have HE : Value ((μ J r l (-H) (-H)).prod (μ J r l h (-h))) (pairDiff i j)
      (2 * (c J r l h i j - c J r l H i j)) := by
    have eq (z : Quad I) : pairDiff i j z =
        ((z.2.1 i * z.2.1 j + z.2.2 i * z.2.2 j) +
          (z.2.1 i * z.2.2 j + z.2.1 j * z.2.2 i)) -
        ((z.1.1 i * z.1.1 j + z.1.2 i * z.1.2 j) -
          (z.1.1 i * z.1.2 j + z.1.1 j * z.1.2 i)) := by unfold pairDiff; ring
    rw [funext eq]
    refine ⟨hd.1,hd.2.trans ?_⟩
    simp only [m_neg _ _ _ hl,e_neg _ _ _ hl,c]
    ring
  have hpos := (weighted J r l hj hl hp hh i j HE.1).trans_eq HE.2
  linarith only [hpos]


end Field
end Ordered.TruePair
end
