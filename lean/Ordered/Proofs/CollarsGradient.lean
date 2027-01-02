-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScalePolynomials
public import Ordered.Proofs.CollarsWeight

/-!
# The polynomial gradients before singular kernel estimates

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Scale

namespace Polynomial

variable {ι : Type*} [Fintype ι] (g : Graph ι)

def line (x h : ι → ℝ) (t : ℝ) (i : ι) := x i + t*h i

omit [Fintype ι] in
theorem line_deriv (x h : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => line x h s i) (h i) t := by
  simpa only [one_mul, line] using (((hasDerivAt_id' t).mul_const (h i)).const_add (x i))

def third (i : ι) (x : ℝ) := 24*g.lam i*x

omit [Fintype ι] in
theorem deriv₂_deriv (i : ι) (x : ℝ) : HasDerivAt (g.deriv₂ i) (third g i x) x := by
  unfold Graph.deriv₂ third
  convert (((((hasDerivAt_id' x).pow 2).sub_const (g.D i)).const_mul
    (12*g.lam i)).add_const (2*g.b i)) using 1
  ring

def p (x : ι → ℝ) (i : ι) := g.deriv₁ i (x i)

theorem first_deriv (x h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => g.Pfield (line x h s))
      (single g.w (fun i => p g (line x h t) i * h i)) t := by
  unfold Graph.Pfield single
  exact HasDerivAt.fun_sum fun i _ =>
    ((g.localP_deriv i _).comp t (line_deriv x h t i)).const_mul _

/-- The one-sided derivative of the unsymmetrized row. -/
def dRow (i j : ι) (x y u v : ℝ) :=
  48*g.lam i*g.lam j*(g.C i j^3*(2*x*u) - g.K i j^3*(u*y + x*v)) -
    (g.K i j*(g.deriv₂ i x*u*g.deriv₁ j y + g.deriv₁ i x*(g.deriv₂ j y*v)) +
     g.K i j^2/2*(third g i x*u*g.deriv₂ j y + g.deriv₂ i x*(third g j y*v)))/2

omit [Fintype ι] in
theorem row_deriv (x h : ι → ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s => g.localR i j (line x h s i) (line x h s j))
      (dRow g i j (line x h t i) (line x h t j) (h i) (h j)) t := by
  have a := line_deriv x h t i
  have b := line_deriv x h t j
  have a₁ := (g.deriv₁_deriv i _).comp t a
  have b₁ := (g.deriv₁_deriv j _).comp t b
  have a₂ := (deriv₂_deriv g i _).comp t a
  have b₂ := (deriv₂_deriv g j _).comp t b
  have hc := (((((a.pow 2).sub_const (g.D i)).const_mul (g.C i j^3)).sub
    ((a.const_mul (g.K i j^3)).mul b)).const_mul (48*g.lam i*g.lam j))
  have hs := ((((a₁.const_mul (g.K i j)).mul b₁).add
    ((a₂.const_mul (g.K i j^2/2)).mul b₂)).div_const 2)
  unfold Graph.localR dRow
  convert ((hc.sub hs).sub_const (12*g.lam i*g.lam j*g.K i j^4)) using 1
  · rfl
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The singular cube multiplies an increment in the gradient, and again
an increment in the Hessian, including when the two vertices coincide. -/
def cube (i j : ι) (x y : ℝ) :=
  (g.C i j^3 - g.K i j^3)*x + g.K i j^3*(x-y)

def row (i j : ι) (x y : ℝ) :=
  96*g.lam i*g.lam j*cube g i j x y -
    g.K i j*g.deriv₂ i x*g.deriv₁ j y - g.K i j^2/2*third g i x*g.deriv₂ j y

def r (x : ι → ℝ) (i : ι) :=
  single g.w fun j => row g i j (x i) (x j)

theorem sum_rows (w : ι → ℝ) (a : ι → ι → ℝ) (h : ι → ℝ) :
    pair w (fun i j => a i j * h i) =
      single w (fun i => single w (a i) * h i) := by
  unfold pair single
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem second_deriv (x h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => g.Rfield (line x h s))
      (single g.w (fun i => r g (line x h t) i * h i)) t := by
  let z := line x h t
  have he : single g.w (fun i => r g z i * h i) =
      pair g.w (fun i j => dRow g i j (z i) (z j) (h i) (h j)) := by
    unfold r
    rw [← sum_rows g.w (fun i j => row g i j (z i) (z j)) h]
    conv_lhs => rw [← pair_symm]
    conv_rhs => rw [← pair_symm]
    apply pair_congr
    intro i j
    unfold row cube dRow
    rw [g.symC i j,g.symK i j]
    ring
  change HasDerivAt _ (single g.w (fun i => r g z i * h i)) t
  rw [he]
  unfold Graph.Rfield pair
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (row_deriv g x h t i j).const_mul _

def hessianRow (i j : ι) (x y u v : ℝ) :=
  96*g.lam i*g.lam j*cube g i j u v -
    g.K i j*(third g i x*u*g.deriv₁ j y + g.deriv₂ i x*g.deriv₂ j y*v) -
    g.K i j^2/2*(24*g.lam i*u*g.deriv₂ j y + third g i x*third g j y*v)

def hessian (x h : ι → ℝ) (i : ι) :=
  single g.w fun j => hessianRow g i j (x i) (x j) (h i) (h j)

theorem hessian_deriv (x h : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => r g (line x h s) i) (hessian g (line x h t) h i) t := by
  unfold r hessian single
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.const_mul
  have a := line_deriv x h t i
  have b := line_deriv x h t j
  have a₂ := (deriv₂_deriv g i _).comp t a
  have b₁ := (g.deriv₁_deriv j _).comp t b
  have b₂ := (deriv₂_deriv g j _).comp t b
  have hc := ((a.const_mul (g.C i j^3 - g.K i j^3)).add
    ((a.sub b).const_mul (g.K i j^3))).const_mul (96*g.lam i*g.lam j)
  have h₁ := (a₂.const_mul (g.K i j)).mul b₁
  have h₂ := ((a.const_mul (24*g.lam i)).const_mul (g.K i j^2/2)).mul b₂
  unfold row hessianRow cube
  convert (hc.sub h₁).sub h₂ using 1
  · rfl
  simp only [Function.comp_apply,third]
  ring

end Polynomial
namespace Polynomial

variable {ι : Type*} [Fintype ι] (g : Graph ι)

def vary (a : ι → ℝ) (t : ℝ) : Graph ι :=
  { g with lam := line g.lam a t }

def dotted (a : ι → ℝ) : Graph ι := { g with lam := a, b := fun _ => 0 }

omit [Fintype ι] in
theorem dot_first (a : ι → ℝ) (t : ℝ) (i : ι) (x : ℝ) :
    HasDerivAt (fun u => (vary g a u).deriv₁ i x) ((dotted g a).deriv₁ i x) t := by
  have hd := (((line_deriv g.lam a t i).const_mul 4).mul_const
    (x^3 - 3*g.D i*x)).add_const (2*g.b i*x)
  simpa only [Graph.deriv₁,vary,dotted,Graph.D,Graph.Q,mul_zero,zero_mul,add_zero] using hd

omit [Fintype ι] in
theorem dot_second (a : ι → ℝ) (t : ℝ) (i : ι) (x : ℝ) :
    HasDerivAt (fun u => (vary g a u).deriv₂ i x) ((dotted g a).deriv₂ i x) t := by
  have hd := (((line_deriv g.lam a t i).const_mul 12).mul_const
    (x^2 - g.D i)).add_const (2*g.b i)
  simpa only [Graph.deriv₂,vary,dotted,Graph.D,Graph.Q,mul_zero,add_zero] using hd

/-- Polarization in the coefficients places the dot at one vertex at
a time. In particular the dotted singular term still carries x-y. -/
def polarized (h : Graph ι) (i j : ι) (x y : ℝ) :=
  96*g.lam i*h.lam j*cube g i j x y -
    g.K i j*g.deriv₂ i x*h.deriv₁ j y - g.K i j^2/2*third g i x*h.deriv₂ j y

def dotR (a x : ι → ℝ) (i : ι) :=
  single g.w fun j => polarized (dotted g a) g i j (x i) (x j) +
    polarized g (dotted g a) i j (x i) (x j)

theorem dot_r (a x : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun u => r (vary g a u) x i) (dotR (vary g a t) a x i) t := by
  unfold r dotR single
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.const_mul
  have hi := line_deriv g.lam a t i
  have hj := line_deriv g.lam a t j
  have hc := (((hi.const_mul 96).mul hj).mul_const (cube g i j (x i) (x j)))
  have h₁ := ((dot_second g a t i (x i)).const_mul (g.K i j)).mul (dot_first g a t j (x j))
  have h₂ := (((hi.const_mul 24).mul_const (x i)).const_mul (g.K i j^2/2)).mul
    (dot_second g a t j (x j))
  convert (hc.sub h₁).sub h₂ using 1
  · rfl
  simp only [polarized,dotted,vary,cube,third,Graph.deriv₁,Graph.deriv₂,Graph.D,Graph.Q]
  ring

def mixed (H : ι → ι → ℝ) (x : ι → ℝ) :=
  pair g.w fun i j => p g x i * H i j * r g x j

def mixedDot (H : ι → ι → ℝ) (a x : ι → ℝ) :=
  pair g.w fun i j => p (dotted g a) x i * H i j * r g x j +
    p g x i * H i j * dotR g a x j

theorem mixed_deriv (H : ι → ι → ℝ) (a x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u => mixed (vary g a u) H x) (mixedDot (vary g a t) H a x) t := by
  unfold mixed mixedDot pair
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (((dot_first g a t i (x i)).mul_const (H i j)).mul
    (dot_r g a x t j)).const_mul (g.w i * g.w j)

/-- Pointwise identity underlying the expected mixed term. After
integrating, the two dotted fields can be divided by the localization
weight and the inner products taken in the weighted probability space. -/
theorem mixed_eq (H : ι → ι → ℝ) (hs : ∀ i j, H j i = H i j) (a x : ι → ℝ) :
    mixedDot g H a x =
      single g.w (fun i => p (dotted g a) x i * Weighted.act g.w H (r g x) i) +
      single g.w (fun i => dotR g a x i * Weighted.act g.w H (p g x) i) := by
  unfold mixedDot
  rw [Scale.pair_add,← pair_swap g.w (fun i j => p g x i * H i j * dotR g a x j)]
  unfold single pair Weighted.act
  simp only [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]; ring

end Polynomial

namespace Polynomial

variable {ι : Type*} [Fintype ι] (g : Graph ι)

/-- Symmetry is with respect to the physical volume. -/
theorem hessian_symm (x h y : ι → ℝ) :
    single g.w (fun i => hessian g x h i * y i) =
      single g.w (fun i => hessian g x y i * h i) := by
  unfold hessian
  rw [← sum_rows g.w (fun i j => hessianRow g i j (x i) (x j) (h i) (h j)) y,
    ← sum_rows g.w (fun i j => hessianRow g i j (x i) (x j) (y i) (y j)) h]
  conv_lhs => rw [← pair_symm]
  conv_rhs => rw [← pair_symm]
  apply pair_congr
  intro i j
  unfold hessianRow cube
  rw [g.symC i j,g.symK i j]
  ring

def gradient (H : ι → ι → ℝ) (x : ι → ℝ) (i : ι) :=
  g.deriv₂ i (x i) * Weighted.act g.w H (r g x) i +
    hessian g x (Weighted.act g.w H (p g x)) i

/-- The field derivative is P'' H r + R'' H p, the formula used before
taking one coefficient derivative in (cr:gradient). -/
theorem gradient_deriv (H : ι → ι → ℝ) (hs : ∀ i j, H j i = H i j)
    (x h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => mixed g H (line x h s))
      (single g.w (fun i => gradient g H (line x h t) i * h i)) t := by
  let z := line x h t
  have he : single g.w (fun i => gradient g H z i * h i) =
      pair g.w (fun i j => g.deriv₂ i (z i) * h i * H i j * r g z j +
        p g z i * H i j * hessian g z h j) := by
    unfold gradient
    simp only [add_mul, single, mul_add, Finset.sum_add_distrib]
    rw [Scale.pair_add,← pair_swap g.w (fun i j => p g z i * H i j * hessian g z h j)]
    have hh := hessian_symm g z (Weighted.act g.w H (p g z)) h
    unfold single at hh
    rw [hh]
    unfold pair Weighted.act
    simp only [Finset.mul_sum,Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]; ring
  change HasDerivAt _ (single g.w (fun i => gradient g H z i * h i)) t
  rw [he]
  unfold mixed pair
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have h₁ := (g.deriv₁_deriv i _).comp t (line_deriv x h t i)
  exact (((h₁.mul_const (H i j)).mul (hessian_deriv g x h t j)).const_mul (g.w i * g.w j))

end Polynomial

end Ordered.Collars
