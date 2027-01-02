-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonBase
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Schwinger-Dyson equation with the weighted diagonal source

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

open LatticeGibbs

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {L : ι → ι → ℝ} {r k : ι → ℝ}

/-- The only integrability hypotheses of the calculation. We prove
these both for positive quartics and at the Gaussian endpoint. -/
structure Regular (w : ι → ℝ) (L : ι → ι → ℝ) (r k : ι → ℝ) : Prop where
  base : Integrable (weight w L r k)
  one : ∀ i, Integrable (fun X => weight w L r k X * X i)
  two : ∀ i j, Integrable (fun X => weight w L r k X * (X i * X j))
  mixed : ∀ i j, Integrable (fun X => weight w L r k X * (X i^3 * X j))

theorem Regular.pos (h : Regular w L r k) : 0 < Z w L r k :=
  integral_exp_pos (f := exponent w L r k) h.base

theorem regular_quartic (hw : ∀ i, 0 < w i) (hk : ∀ i, 0 < k i) (L : ι → ι → ℝ)
    (r : ι → ℝ) : Regular w L r k := by
  classical
  have hq := Quartic.integrable_weight_mul_eval (edges w L) 0 (mass w L r)
    (coupling w k) (fun i => mul_pos (hw i) (hk i))
  rw [← counting_weight] at hq
  refine ⟨?_,fun i => ?_,fun i j => ?_,fun i j => ?_⟩
  · simpa using hq 1
  · simpa using hq (MvPolynomial.X i)
  · exact (hq (MvPolynomial.X i * MvPolynomial.X j)).congr
      (Eventually.of_forall fun X => by dsimp only; erw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_X])
  · exact (hq ((MvPolynomial.X i)^3 * MvPolynomial.X j)).congr
      (Eventually.of_forall fun X => by
        dsimp only
        erw [map_mul,map_pow,MvPolynomial.eval_X,MvPolynomial.eval_X])

variable [DecidableEq ι]

def dir (i j : ι) : ℝ := if i = j then 1 else 0

omit [Fintype ι] in
theorem coordinate (X : ι → ℝ) (i j : ι) :
    HasDerivAt (fun t : ℝ => (X + t • dir i) j) (dir i j) 0 := by
  simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (dir i j)).const_add (X j)

theorem kinetic_deriv (hs : ∀ i j, w i * L i j = w j * L j i) (X : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => kinetic w L (X + t • dir i)) (w i * matAct L X i) 0 := by
  have hd (y z : ι) :
      HasDerivAt (fun t : ℝ => w y * (X + t • dir i) y * (L y z * (X + t • dir i) z))
        (dir i y * (w y * L y z * X z) + dir i z * (w z * L z y * X y)) 0 := by
    convert ((coordinate X i y).const_mul (w y)).mul
      ((coordinate X i z).const_mul (L y z)) using 1
    simp only [zero_smul,add_zero]
    rw [hs z y]
    ring
  have he := (HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun z _ => hd y z).div_const 2
  simp only [kinetic,matAct,Finset.mul_sum]
  convert he using 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [dir,ite_mul,Finset.mul_sum,mul_assoc]

theorem onsite_deriv (w r k X : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => ∑ j, w j * (k j * (X + t • dir i) j ^ 4 +
      r j * (X + t • dir i) j ^ 2 / 2)) (w i * (r i * X i + 4 * k i * X i ^ 3)) 0 := by
  have h (j : ι) :
      HasDerivAt (fun t : ℝ => w j * (k j * (X + t • dir i) j ^ 4 +
        r j * (X + t • dir i) j ^ 2 / 2))
        (dir i j * (w j * (r j * X j + 4 * k j * X j ^ 3))) 0 := by
    have a := coordinate X i j
    convert ((((a.pow 4).const_mul (k j)).add
      (((a.pow 2).const_mul (r j)).div_const 2)).const_mul (w j)) using 1
    simp
    ring
  simpa [dir,ite_mul] using HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h j

def force (w : ι → ℝ) (L : ι → ι → ℝ) (r k : ι → ℝ) (i : ι) (X : ι → ℝ) :=
  w i * (matAct L X i + r i * X i + 4 * k i * X i ^ 3)

theorem weight_deriv (hs : ∀ i j, w i * L i j = w j * L j i) (r k X : ι → ℝ) (i : ι) :
    HasLineDerivAt ℝ (weight w L r k) (-(weight w L r k X * force w L r k i X)) X (dir i) := by
  have hd : HasDerivAt (fun t : ℝ => exponent w L r k (X + t • dir i))
      (-force w L r k i X) 0 := by
    rw [show -force w L r k i X = -(w i * matAct L X i) -
        (w i * (r i * X i + 4 * k i * X i ^ 3)) by unfold force; ring]
    exact (kinetic_deriv hs X i).neg.sub (onsite_deriv w r k X i)
  have he := hd.exp
  rw [zero_smul,add_zero,mul_neg] at he
  exact he

omit [DecidableEq ι] in
theorem force_integral (h : Regular w L r k) (y i : ι) :
    Integrable (fun X => weight w L r k X * force w L r k y X * X i) ∧
    (∫ X, weight w L r k X * force w L r k y X * X i) / Z w L r k =
      w y * (matAct L (fun j => pair w L r k j i) y +
        r y * pair w L r k y i + 4*k y * four w L r k y y y i) := by
  let f := fun j X => weight w L r k X * (X j * X i)
  let g := fun X => weight w L r k X * (X y^3 * X i)
  have hi : ∀ j ∈ (Finset.univ : Finset ι), Integrable (fun X => L y j * f j X) :=
    fun j _ => (h.two j i).const_mul _
  have hi' := integrable_finsetSum _ hi
  have hl := (h.two y i).const_mul (r y)
  have hq := (h.mixed y i).const_mul (4*k y)
  have he : (fun X => weight w L r k X * force w L r k y X * X i) =
      fun X => w y * ((∑ j, L y j * f j X) + r y * f y X + 4*k y*g X) := by
    funext X
    have hs : (∑ j, L y j * f j X) = weight w L r k X * matAct L X y * X i := by
      simp only [matAct,Finset.mul_sum,Finset.sum_mul,f]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs,force]
    unfold f g
    ring
  rw [he]
  refine ⟨((hi'.add hl).add hq).const_mul _,?_⟩
  have hsum : Integrable (fun X => (∑ j, L y j * f j X) + r y*f y X) := hi'.add hl
  rw [integral_const_mul,integral_add hsum hq,integral_add hi' hl,integral_finsetSum _ hi,
    integral_const_mul, integral_const_mul, four_repeat]
  simp only [matAct,pair,mean,integral_const_mul,add_div,Finset.sum_div,mul_div_assoc,f]

/-- Weighted equation of motion from integration by parts on the full
configuration space. No division by the quartic coefficient occurs. -/
theorem equation (hw : ∀ i, 0 < w i) (hs : ∀ i j, w i * L i j = w j * L j i)
    (h : Regular w L r k) (y i : ι) :
    matAct L (fun j => pair w L r k j i) y + r y * pair w L r k y i +
      4*k y * four w L r k y y y i = if y = i then (w y)⁻¹ else 0 := by
  have hf := force_integral h y i
  have hi : Integrable (fun X => -(weight w L r k X * force w L r k y X) * X i) := by
    simpa only [neg_mul] using! hf.1.neg
  have he := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := weight w L r k)
    (f' := fun X => -(weight w L r k X * force w L r k y X))
    (g := fun X => X i) (g' := fun _ => dir y i) (v := dir y)
    hi (h.base.mul_const (dir y i)) (h.one i)
    (fun X _ => weight_deriv hs r k X y) (fun X _ => coordinate X y i)
  change (∫ X, weight w L r k X * dir y i) =
    - ∫ X, -(weight w L r k X * force w L r k y X) * X i at he
  simp only [neg_mul,integral_neg,neg_neg,integral_mul_const] at he
  apply mul_left_cancel₀ (hw y).ne'
  rw [← hf.2,← he]
  change Z w L r k * dir y i / Z w L r k = _
  rw [mul_div_cancel_left₀ _ h.pos.ne']
  by_cases h' : y = i
  · simp [dir,h',(hw i).ne']
  · simp [dir,h']

end Ordered.Skeleton
