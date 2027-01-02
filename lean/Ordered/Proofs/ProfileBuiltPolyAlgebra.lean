-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltPolyField

/-! The field derivative of the dotted mixed term, and the exact splitting of the second polynomial and its derivative into regular parts and cubic increments. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built.Poly
open Collars Curvature Pressure QuarticField Annular Thermal Ordered.Scale
open Ordered.Collars.Polynomial (line line_deriv third deriv₂_deriv polarized dotR dotted hessian
  mixedDot hessian_symm hessian_deriv sum_rows)

section Derivative
variable {ι : Type*} [Fintype ι] (g : Graph ι)

/-- The field derivative of one polarized row. -/
def polHess (g h : Graph ι) (i j : ι) (x y u v : ℝ) :=
  96*g.lam i*h.lam j*Polynomial.cube g i j u v -
    g.K i j*(third g i x*u*h.deriv₁ j y + g.deriv₂ i x*h.deriv₂ j y*v) -
    g.K i j^2/2*(24*g.lam i*u*h.deriv₂ j y + third g i x*third h j y*v)

def dotHess (a x u : ι → ℝ) (i : ι) :=
  single g.w fun j => polHess (dotted g a) g i j (x i) (x j) (u i) (u j) +
    polHess g (dotted g a) i j (x i) (x j) (u i) (u j)

omit [Fintype ι] in
theorem polarized_deriv (g h : Graph ι) (x u : ι → ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s => polarized g h i j (line x u s i) (line x u s j))
      (polHess g h i j (line x u t i) (line x u t j) (u i) (u j)) t := by
  have a := line_deriv x u t i
  have b := line_deriv x u t j
  have a₂ := (deriv₂_deriv g i _).comp t a
  have b₁ := (h.deriv₁_deriv j _).comp t b
  have b₂ := (deriv₂_deriv h j _).comp t b
  have hc := ((a.const_mul (g.C i j^3 - g.K i j^3)).add
    ((a.sub b).const_mul (g.K i j^3))).const_mul (96*g.lam i*h.lam j)
  have h₁ := (a₂.const_mul (g.K i j)).mul b₁
  have h₂ := ((a.const_mul (24*g.lam i)).const_mul (g.K i j^2/2)).mul b₂
  unfold polarized polHess Polynomial.cube
  convert (hc.sub h₁).sub h₂ using 1
  · rfl
  simp only [Function.comp_apply,third]
  ring

theorem dotR_deriv (a x u : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => dotR g a (line x u s) i) (dotHess g a (line x u t) u i) t := by
  unfold dotR dotHess single
  exact HasDerivAt.fun_sum fun j _ => ((polarized_deriv (dotted g a) g x u t i j).add
    (polarized_deriv g (dotted g a) x u t i j)).const_mul _

theorem dotHess_symm (a x h y : ι → ℝ) :
    single g.w (fun i => dotHess g a x h i * y i) =
      single g.w (fun i => dotHess g a x y i * h i) := by
  unfold dotHess
  rw [← sum_rows g.w (fun i j => polHess (dotted g a) g i j (x i) (x j) (h i) (h j) +
      polHess g (dotted g a) i j (x i) (x j) (h i) (h j)) y,
    ← sum_rows g.w (fun i j => polHess (dotted g a) g i j (x i) (x j) (y i) (y j) +
      polHess g (dotted g a) i j (x i) (x j) (y i) (y j)) h]
  conv_lhs => rw [← Scale.pair_symm]
  conv_rhs => rw [← Scale.pair_symm]
  apply Scale.pair_congr
  intro i j
  unfold polHess Polynomial.cube
  simp only [dotted]
  rw [g.symC i j,g.symK i j]
  ring

/-- The gradient of the dotted mixed term. -/
def dotGradient (H : ι → ι → ℝ) (a x : ι → ℝ) (i : ι) :=
  (dotted g a).deriv₂ i (x i) * Weighted.act g.w H (Polynomial.r g x) i +
    g.deriv₂ i (x i) * Weighted.act g.w H (dotR g a x) i +
    hessian g x (Weighted.act g.w H (Polynomial.p (dotted g a) x)) i +
    dotHess g a x (Weighted.act g.w H (Polynomial.p g x)) i

theorem dotGradient_deriv (H : ι → ι → ℝ) (hs : ∀ i j, H j i = H i j) (a x h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => mixedDot g H a (line x h s))
      (single g.w (fun i => dotGradient g H a (line x h t) i * h i)) t := by
  let z := line x h t
  have he : single g.w (fun i => dotGradient g H a z i * h i) =
      Scale.pair g.w (fun i j => (dotted g a).deriv₂ i (z i) * h i * H i j * Polynomial.r g z j +
        Polynomial.p (dotted g a) z i * H i j * hessian g z h j +
        (g.deriv₂ i (z i) * h i * H i j * dotR g a z j +
        Polynomial.p g z i * H i j * dotHess g a z h j)) := by
    have h₁ := hessian_symm g z (Weighted.act g.w H (Polynomial.p (dotted g a) z)) h
    have h₂ := dotHess_symm g a z (Weighted.act g.w H (Polynomial.p g z)) h
    have e : single g.w (fun i => dotGradient g H a z i * h i) =
        single g.w (fun i => (dotted g a).deriv₂ i (z i) * h i * Weighted.act g.w H (Polynomial.r g z) i) +
        single g.w (fun i => hessian g z (Weighted.act g.w H (Polynomial.p (dotted g a) z)) i * h i) +
        (single g.w (fun i => g.deriv₂ i (z i) * h i * Weighted.act g.w H (dotR g a z) i) +
        single g.w (fun i => dotHess g a z (Weighted.act g.w H (Polynomial.p g z)) i * h i)) := by
      unfold dotGradient single
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e,h₁,h₂,Scale.pair_add,Scale.pair_add,Scale.pair_add,
      ← Scale.pair_swap g.w (fun i j => Polynomial.p (dotted g a) z i * H i j * hessian g z h j),
      ← Scale.pair_swap g.w (fun i j => Polynomial.p g z i * H i j * dotHess g a z h j)]
    unfold single Scale.pair Weighted.act
    simp only [Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]; ring
    · congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]; ring
  change HasDerivAt _ (single g.w (fun i => dotGradient g H a z i * h i)) t
  rw [he]
  unfold mixedDot Scale.pair
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have h₁ := ((dotted g a).deriv₁_deriv i _).comp t (line_deriv x h t i)
  have h₂ := (g.deriv₁_deriv i _).comp t (line_deriv x h t i)
  exact (((h₁.mul_const (H i j)).mul (hessian_deriv g x h t j)).add
    ((h₂.mul_const (H i j)).mul (dotR_deriv g a x h t j))).const_mul (g.w i * g.w j)

end Derivative

variable {c : ℝ} {c' : ℕ → ℝ}

/-- The cubic increment of a field, with coefficients at the two vertices. -/
def cub (e : Kern c c') (y : Field c c') : Field c c' := fun I z i =>
  ∑ j, I.G.w j * (e I i j * (freeResolvent I.T I.t i j^3 * (y I z i - y I z j)))

/-- The coefficients of the cubic term. -/
def cc (lam mu : Coeff c c') : Kern c c' := fun I i j => 96*lam I i*mu I j

variable (lam b mu d : Coeff c c') (h : Field c c')

theorem polarized_split (I : Input c c') (z : I.Ω) (i : Fin I.k) :
    single I.G.w (fun j => polarized (I.coef (lam I) (b I)) (I.coef (mu I) (d I)) i j (I.x z i) (I.x z j)) =
      reg lam b mu d I z i + cub (cc lam mu) (fun I => I.x) I z i := by
  unfold reg cub cc single Weighted.act
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold polarized Polynomial.cube ker₃ ker₂ ker D₁ D₂ D₃
  change I.G.w j * (96*lam I i*mu I j*((I.G.C i j^3 - freeResolvent I.T I.t i j^3)*I.x z i +
    freeResolvent I.T I.t i j^3*(I.x z i - I.x z j)) - freeResolvent I.T I.t i j * _ * _ -
      freeResolvent I.T I.t i j^2/2*_*_) = _
  ring

theorem polHess_split (I : Input c c') (z : I.Ω) (i : Fin I.k) :
    single I.G.w (fun j => polHess (I.coef (lam I) (b I)) (I.coef (mu I) (d I)) i j
      (I.x z i) (I.x z j) (h I z i) (h I z j)) =
      regH lam b mu d h I z i + cub (cc lam mu) h I z i := by
  unfold regH cub cc single Weighted.act
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold polHess Polynomial.cube ker₃ ker₂ ker D₁ D₂ D₃
  change I.G.w j * (96*lam I i*mu I j*((I.G.C i j^3 - freeResolvent I.T I.t i j^3)*h I z i +
    freeResolvent I.T I.t i j^3*(h I z i - h I z j)) - freeResolvent I.T I.t i j * _ -
      freeResolvent I.T I.t i j^2/2*(24*lam I i*h I z i*_ + _)) = _
  ring

end Ordered.Profile.Built.Poly
end
