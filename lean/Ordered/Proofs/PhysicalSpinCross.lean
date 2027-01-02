-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinPhysical

/-! A mixed-pair version of the positive-field two-copy estimate.
Only the first two coordinates of the fourth moment vary. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.TruePair
open Ordered.TruePair.Field
open Ordered.Bulk.Four
open Ordered.Parity
namespace Lebowitz

variable {I : Type}

def A (i j : I) (x : Config I) := x.1 i * x.1 j + x.2 i * x.2 j
def B (i j : I) (x : Config I) := x.1 i * x.2 j + x.1 j * x.2 i
def combo (i j k : I) (x : Config I) :=
  A i j x * A k k x - B i j x * B k k x

def cross (i j k : I) (z : Quad I) :=
  (plus i j z.1 * plus k k z.2 + minus k k z.1 * minus i j z.2) +
  (plus k k z.1 * plus i j z.2 + minus i j z.1 * minus k k z.2) -
  2 * (combo i j k z.1 + combo i j k z.2)

lemma cross_sign (i j k : I) (z : Quad I) :
    SignPositive (fun s => cross i j k (sample z s)) := by
  have he (u : Quad I) : cross i j k u = 8 * (
      (y u i 2 * y u j 3 + y u i 3 * y u j 2) * (y u k 0 * y u k 1) +
      (y u i 0 * y u j 1 + y u i 1 * y u j 0) * (y u k 2 * y u k 3)) := by
    simp [cross,plus,minus,combo,A,B,y,reflect,Ordered.Bulk.Four.row]
    ring
  have hy (u : I) (k) : SignPositive (fun s : Signs I => y (sample z s) u k) := by
    simp_rw [y_sample]
    exact .mul (.const (abs_nonneg _)) (.coord _)
  simp_rw [he]
  exact .mul (.const (by norm_num))
    (.add (.mul (.add ((hy _ _).mul (hy _ _)) ((hy _ _).mul (hy _ _))) ((hy _ _).mul (hy _ _)))
      (.mul (.add ((hy _ _).mul (hy _ _)) ((hy _ _).mul (hy _ _))) ((hy _ _).mul (hy _ _))))

variable [Fintype I] (J : I → I → ℝ) (r l : I → ℝ)

def four (h : I → ℝ) (i j k : I) :=
  ∫ x, x i * x j * (x k*x k) ∂gibbsMeasure J h r l

lemma four_int (hl : ∀ i, 0 < l i) (h : I → ℝ) (i j k : I) :
    Integrable (fun x => x i*x j*(x k*x k)) (gibbsMeasure J h r l) := by
  simpa [Fin.prod_univ_four,mul_assoc] using
    integrable_coordProd J h r l hl Finset.univ ![i,j,k,k]

lemma four_neg (hl : ∀ i, 0 < l i) (h : I → ℝ) (i j k : I) :
    four J r l (-h) i j k = four J r l h i j k := by
  rw [four,Ordered.TruePair.Field.neg _ _ _ hl]
  simp [four]

lemma combo_value (hl : ∀ i, 0 < l i) (h t : I → ℝ) (i j k : I) :
    Value (μ J r l h t) (combo i j k)
      ((four J r l h i j k + four J r l t i j k) +
        (e J r l h i j * e J r l t k k + e J r l h k k * e J r l t i j)
        - 2 * (e J r l h i k * e J r l t j k + e J r l h j k * e J r l t i k)) := by
  let ν := fun f => gibbsMeasure J f r l
  have inst (f) : IsProbabilityMeasure (ν f) := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have he (f) (a b : I) : Value (ν f) (fun x => x a * x b) (e J r l f a b) :=
    ⟨integrable_pair _ _ _ _ hl a b,rfl⟩
  have hr (f) : Value (ν f) (fun x => x i*x j*(x k*x k)) (four J r l f i j k) :=
    ⟨four_int J r l hl f i j k,rfl⟩
  have hx := (((left (hr h) (ν t)).add (right (ν h) (hr t))).add
    ((tensor (he h i j) (he t k k)).add (tensor (he h k k) (he t i j)))).sub
    (((tensor (he h i k) (he t j k)).add (tensor (he h j k) (he t i k))).scale 2)
  convert! hx using 1
  funext x; unfold combo A B; ring

theorem cross_bound (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    {h : I → ℝ} (hh : ∀ i, 0 ≤ h i) (i j k : I) :
    four J r l h i j k - e J r l h i j * e J r l h k k ≤
      2 * (c J r l h i k * c J r l h j k +
        m J r l h i * m J r l h k * c J r l h j k +
        m J r l h j * m J r l h k * c J r l h i k) := by
  have inst (f) : IsProbabilityMeasure (gibbsMeasure J f r l) :=
    isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have inst' (f g) : IsProbabilityMeasure (μ J r l f g) := by unfold μ; infer_instance
  obtain ⟨a,b,_⟩ := pair_values J r l hl (-h) (-h) i j
  obtain ⟨p,q,_⟩ := pair_values J r l hl h (-h) i j
  obtain ⟨a',b',_⟩ := pair_values J r l hl (-h) (-h) k k
  obtain ⟨p',q',_⟩ := pair_values J r l hl h (-h) k k
  have h₁ := combo_value J r l hl (-h) (-h) i j k
  have h₂ := combo_value J r l hl h (-h) i j k
  have hv := (((tensor a p').add (tensor b' q)).add
    ((tensor a' p).add (tensor b q'))).sub
    (((left h₁ (μ J r l h (-h))).add (right (μ J r l (-h) (-h)) h₂)).scale 2)
  have he := (weighted J r l hj hl hh (fun _ => le_rfl) (F := cross i j k)
    (cross_sign i j k) hv.1).trans_eq hv.2
  simp only [four_neg _ _ _ hl,e_neg _ _ _ hl,m_neg _ _ _ hl] at he
  unfold c
  linarith only [he]

end Lebowitz
end Ordered.PhysicalSpin
end
