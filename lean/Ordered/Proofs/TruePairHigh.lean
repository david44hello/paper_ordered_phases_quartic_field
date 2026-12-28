-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairMotion
public import Ordered.Proofs.TruePairInput
public import Ordered.Proofs.TruePairODE

/-! High-mass sufficient conditions. At mass v = 1+τ the only
interacting inputs are the high-mass pair bootstrap and the indicated
specialization of the one-site third-moment inequality at maximum mean.
The latter remains an explicit hypothesis. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Ordered.TruePair.Block
namespace Reference

variable {I : Type} [Fintype I] {d τ lmin : ℝ} (a : Data I d) (b : Path a.model)

def gamma (τ : ℝ) := a.model.refPair (highMass a b τ)

def fieldSize (lmin A : ℝ) := max 1 (4 * A^3 / lmin)
def starting (lmin A : ℝ) := fieldSize lmin A / (2*A)

def budget (d τ : ℝ) := freeConst d / Real.sqrt τ + 4/(1+τ)

def cubeRow (ref : Scale.Graph I) (K : Kernel I) (i : I) :=
  Scale.single ref.w (fun j => ref.lam j * K i j ^ 3)

def highMean (τ h : ℝ) (i : I) :=
  Field.m a.J (highMass a b τ) a.l (Field.field a.ref.w h) i

/-- Compare the actual third moment to the high-mass *zero-field*
pair at a maximizing site. The two error rows retain the factors
24 and 36 before multiplication by the equation of motion. -/
def Third (τ h : ℝ) : Prop :=
  ∀ i, (∀ j, highMean a b τ h j ≤ highMean a b τ h i) →
    let m := highMean a b τ h i
    let Γ := gamma a b τ
    3 * Γ i i * m - 24 * cubeRow a.ref Γ i * m +
      (1 - 36 * d * TruePair.square a.ref.w (Γ i)) * m^3 ≤
        Motion.third a.J (highMass a b τ) a.l (Field.field a.ref.w h) i

/-- The two pair estimates have exactly the fixed-volume high-mass
normalization of (fr:input). -/
structure High (τ lmin : ℝ) : Prop where
  shift : 1 ≤ τ
  large : lowCost d ≤ Real.sqrt τ
  small : 36*d*budget d τ ≤ 1/2
  positive : 12*d + 288*d^2*budget d τ ≤ 1+τ
  lower : 0 < lmin
  coupling : ∀ i, lmin ≤ a.ref.lam i
  reference : ∀ i j, |gamma a b τ i j - b.C τ i j| ≤ 1
  rows : ∀ i, row a.ref.w (gamma a b τ i) ≤ 2 / (1+τ)

variable {a b}

theorem High.square (x : High a b τ lmin) (i : I) :
    TruePair.square a.ref.w (gamma a b τ i) ≤ budget d τ := by
  have hr : b.Regular (freeConst d) := regular b a.heat rfl rfl
  have hk : TruePair.square a.ref.w (b.C τ i) ≤ freeConst d / Real.sqrt τ :=
    hr.square τ x.shift i
  have hle (j) : (gamma a b τ i j)^2 ≤ b.C τ i j ^ 2 + 2*gamma a b τ i j := by
    have ht := (abs_le.mp (x.reference i j)).2
    have hn : 0 ≤ gamma a b τ i j := nonneg_pair a.ferro a.model.quartic _ _ _
    nlinarith [sq_nonneg (gamma a b τ i j - b.C τ i j),
      mul_le_mul_of_nonneg_right ht hn]
  have he : TruePair.square a.ref.w (gamma a b τ i) ≤
      TruePair.square a.ref.w (b.C τ i) + 2 * row a.ref.w (gamma a b τ i) := by
    rw [TruePair.square,TruePair.square,row,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_left (hle j) (a.volume j).le).trans_eq (by ring)
  unfold budget
  exact he.trans (add_le_add hk
    ((mul_le_mul_of_nonneg_left (x.rows i) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)))

theorem High.cube (x : High a b τ lmin) (i : I) :
    cubeRow a.ref (gamma a b τ) i - cubeRow a.ref (b.C τ) i ≤ 3*d*budget d τ := by
  have hd := a.heat.sizes.nonneg
  unfold cubeRow Scale.single
  rw [← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (x.square i) (by positivity : 0 ≤ 3*d))
  rw [TruePair.square,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let X := gamma a b τ i j
  let Y := b.C τ i j
  have hn : 0 ≤ X := nonneg_pair a.ferro a.model.quartic _ _ _
  have hy : 0 ≤ Y := b.cpos x.shift i j
  have ht : X-Y ≤ 1 := (abs_le.mp (x.reference i j)).2
  have he : X^3 - Y^3 ≤ 3 * X^2 := by
    rcases le_total X Y with h|h
    · exact (sub_nonpos.mpr (pow_le_pow_left₀ hn h 3)).trans (by positivity)
    · have hs : X^2 + X*Y + Y^2 ≤ 3*X^2 := by
        nlinarith [mul_le_mul_of_nonneg_left h hn,pow_le_pow_left₀ hy h 2]
      exact (le_of_eq (by ring : X^3 - Y^3 = (X-Y)*(X^2 + X*Y + Y^2))).trans
        ((mul_le_of_le_one_left (by positivity) ht).trans hs)
  have hl := (abs_le.mp (a.heat.sizes.lam j)).2
  have hu := mul_le_mul_of_nonneg_left he (a.coupling j).le
  have hv := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 3 * X^2)
  exact (le_of_eq (by ring : a.ref.w j * (a.ref.lam j * X ^ 3) -
    a.ref.w j * (a.ref.lam j * Y ^ 3) = a.ref.w j * (a.ref.lam j * (X^3 - Y^3)))).trans
    ((mul_le_mul_of_nonneg_left (hu.trans hv) (a.volume j).le).trans_eq (by unfold X; ring))

theorem High.effective (x : High a b τ lmin) (i : I) :
    0 ≤ mass a.ref (b.C τ) τ i + 12*a.ref.lam i*gamma a b τ i i -
      96*a.ref.lam i*cubeRow a.ref (gamma a b τ) i := by
  have hd := a.heat.sizes.nonneg
  have hn : 0 ≤ budget d τ := (Finset.sum_nonneg (fun j _ =>
    mul_nonneg (a.volume j).le (sq_nonneg _))).trans (x.square i)
  have hl := (abs_le.mp (a.heat.sizes.lam i)).2
  have hp := a.coupling i
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (x.reference i i)).1 hp.le
  have hv := (mul_le_mul_of_nonneg_left (x.cube i) hp.le).trans
    (mul_le_mul_of_nonneg_right hl (by positivity))
  have hh := x.positive
  unfold mass
  unfold cubeRow at hv ⊢
  linarith only [hu,hv,hl,hh]

lemma fieldSize_pos (lmin A : ℝ) : 0 < fieldSize lmin A :=
  zero_lt_one.trans_le (le_max_left _ _)

lemma start_bound {A m : ℝ} (hl : 0 < lmin) (ha : 0 < A)
    (h : 2*lmin*m^3 ≤ fieldSize lmin A) : m ≤ starting lmin A := by
  let h₀ := fieldSize lmin A
  have hh : 1 ≤ h₀ := le_max_left _ _
  have hu : 4*A^3/lmin ≤ h₀ := le_max_right _ _
  have hp : 0 < h₀ := fieldSize_pos _ _
  have he : 4*A^3 ≤ h₀^2 * lmin :=
    ((div_le_iff₀ hl).mp hu).trans
      (mul_le_mul_of_nonneg_right (by nlinarith : h₀ ≤ h₀^2) hl.le)
  have h₁ : h₀ ≤ 2*lmin*(h₀/(2*A))^3 := by
    field_simp
    linarith only [he]
  have hf : m^3 ≤ (h₀/(2*A))^3 := le_of_mul_le_mul_left (h.trans h₁) (by positivity)
  exact (show Odd 3 by decide).strictMono_pow.le_iff_le.mp hf

theorem High.positive_span (x : High a b τ lmin) : 0 < span d τ := by
  have hd := a.heat.sizes.nonneg
  have ht : 0 < τ := zero_lt_one.trans_le x.shift
  unfold span freeConst betaBound Scale.Graph.sliceBound
  positivity

theorem High.bound_at_max (x : High a b τ lmin) {h : ℝ} (hh : 0 < h)
    (ht : Third a b τ h) (i : I)
    (hi : ∀ j, highMean a b τ h j ≤ highMean a b τ h i) :
    2*lmin * (highMean a b τ h i)^3 ≤ h := by
  let m := highMean a b τ h
  let H := Field.field a.ref.w h
  let r := highMass a b τ
  let T := Motion.third a.J r a.l H i
  have hm : 0 ≤ m i := Tilt.mean_nonneg a.J r a.l H a.ferro a.model.quartic
    (fun k => mul_nonneg (a.volume k).le hh.le) i
  have hf : H i = r i * m i + 4*a.l i * T - ∑ j, a.J i j * m j :=
    Motion.motion a.J r a.l H a.sym a.model.quartic i
  have hrow : (∑ j, a.J i j * m j) ≤ (∑ j, a.J i j) * m i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j) (a.ferro i j)
  have hE : mass a.ref (b.C τ) τ i * m i + 4*a.ref.lam i*T ≤ h := by
    apply le_of_mul_le_mul_left _ (a.volume i)
    change a.ref.w i * h = ((∑ j, a.J i j) + a.ref.w i * mass a.ref (b.C τ) τ i) * m i +
      4*a.l i*T - ∑ j, a.J i j * m j at hf
    rw [a.quartic] at hf
    linarith only [hf,hrow]
  have hd := a.heat.sizes.nonneg
  have hsm := (mul_le_mul_of_nonneg_left (x.square i)
    (by positivity : 0 ≤ 36*d)).trans x.small
  have hc : 1/2 ≤ 1-36*d*TruePair.square a.ref.w (gamma a b τ i) := by linarith
  have hlam := (mul_le_mul (x.coupling i) hc (by norm_num) (a.coupling i).le)
  have heff := mul_nonneg (x.effective i) hm
  have h₁ : 3*gamma a b τ i i * m i - 24*cubeRow a.ref (gamma a b τ) i * m i +
      (1-36*d*TruePair.square a.ref.w (gamma a b τ i)) * (m i)^3 ≤ T := ht i hi
  have hq := mul_le_mul_of_nonneg_right hlam (pow_nonneg hm 3)
  have hh' := mul_le_mul_of_nonneg_left h₁ (a.coupling i).le
  change 2*lmin * (m i)^3 ≤ h
  linarith only [hE,heff,hq,hh']

theorem High.criterion (x : High a b τ lmin) (ht : Third a b τ (fieldSize lmin (span d τ))) :
    Criterion a b τ (fieldSize lmin (span d τ)) (2 * starting lmin (span d τ)) := by
  let A := span d τ
  let h := fieldSize lmin A
  have ha : 0 < A := x.positive_span
  have hh : 0 < h := fieldSize_pos _ _
  have hp : 0 < starting lmin A := div_pos hh (by positivity)
  refine ⟨x.shift,x.large,hh,(mul_pos (by norm_num) hp).le,x.reference,?_⟩
  have hs : A*starting lmin A/h ≤ 1/2 := by
    change A*(h/(2*A))/h ≤ 1/2
    field_simp
    linarith
  refine a.model.magnetization (highMass a b τ) ha.le hh hp hs ?_
  intro i
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (highMean a b τ h) ⟨i,Finset.mem_univ _⟩
  have he : a.model.mean (highMass a b τ) 0 h i = highMean a b τ h i := by
    unfold Model.mean Model.lowLaw
    simp only [zero_mul,sub_zero]
    rfl
  rw [he]
  exact (hj i (Finset.mem_univ i)).trans (start_bound x.lower ha
    (x.bound_at_max hh ht j (fun k => hj k (Finset.mem_univ _))))


end Reference
end Ordered.TruePair
end
