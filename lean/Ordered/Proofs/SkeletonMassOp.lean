-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonBounds

/-!
# A first-order equation in the independent counting masses

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

namespace Gas

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Apply the row i to a field depending on the masses. Its differential
term differentiates only in mass i. -/
def Eval (A : Gas ι) (m : ι → ℝ) (i : ι)
    (F : (ι → ℝ) → ι → ℝ) (b : ℝ) : Prop :=
  ∃ d : ℝ, HasDerivAt (fun t : ℝ => F (m + t • dir i) i) d 0 ∧
    (m i + 4*A.l i*A.G m i i)*F m i - (∑ j, A.J i j * F m j) - 8*A.l i*d = b

namespace Eval

variable {A : Gas ι} {m : ι → ℝ} {i : ι} {F P : (ι → ℝ) → ι → ℝ} {a b : ℝ}

theorem add (h : A.Eval m i F a) (k : A.Eval m i P b) :
    A.Eval m i (fun u j => F u j + P u j) (a+b) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  refine ⟨_, hx.add hy,?_⟩
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← ex,← ey]
  ring

theorem sub (h : A.Eval m i F a) (k : A.Eval m i P b) :
    A.Eval m i (fun u j => F u j - P u j) (a-b) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  refine ⟨_,hx.sub hy,?_⟩
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [← ex,← ey]
  ring

theorem mul (h : A.Eval m i F a) {f : (ι → ℝ) → ℝ} {d : ℝ}
    (hf : HasDerivAt (fun t : ℝ => f (m+t • dir i)) d 0) :
    A.Eval m i (fun u j => F u j * f u) (a*f m - 8*A.l i*F m i*d) := by
  obtain ⟨x,hx,ex⟩ := h
  have he := hx.mul hf
  rw [zero_smul,add_zero] at he
  refine ⟨_,he,?_⟩
  simp only [← mul_assoc (A.J i _) (F m _) (f m),← Finset.sum_mul]
  rw [← ex]
  ring

theorem scale (c : ℝ) (h : A.Eval m i F a) :
    A.Eval m i (fun u j => c * F u j) (c*a) := by
  obtain ⟨x,hx,ex⟩ := h
  refine ⟨_,hx.const_mul c,?_⟩
  simp only [mul_left_comm (A.J i _) c,← Finset.mul_sum]
  rw [← ex]
  ring

theorem sum {κ : Type*} [Fintype κ] {U : κ → (ι → ℝ) → ι → ℝ} {b : κ → ℝ}
    (h : ∀ z, A.Eval m i (U z) (b z)) :
    A.Eval m i (fun u j => ∑ z, U z u j) (∑ z, b z) := by
  unfold Eval at h
  choose d hd he using h
  refine ⟨_,HasDerivAt.fun_sum (u := Finset.univ) (fun z _ => hd z),?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j z => A.J i j * U z m j),
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => he z

end Eval

variable (A : Gas ι) (m : ι → ℝ)

theorem eval_G (i y : ι) : A.Eval m i (fun u j => A.G u j y) (dir i y) := by
  refine ⟨_,A.G_deriv m i i y,?_⟩
  unfold cov dir
  linarith only [A.equation m i y]

theorem weight_derivative (X : ι → ℝ) (i : ι) :
    HasLineDerivAt ℝ (A.ρ m)
      (-(A.ρ m X * (m i*X i + 4*A.l i * X i^3 - ∑ j, A.J i j * X j))) X (dir i) := by
  have hd := Skeleton.weight_deriv (w := fun _ => 1) (L := fun x y => -A.J x y)
    (fun x y => by rw [A.sym x y]) m A.l X i
  rw [A.count_eq,force,matAct] at hd
  simp only [neg_mul,Finset.sum_neg_distrib,one_mul] at hd
  rw [show m i*X i + 4*A.l i * X i^3 - (∑ j, A.J i j * X j) =
    -(∑ j, A.J i j * X j) + m i*X i + 4*A.l i * X i^3 by ring]
  exact hd

/-- Integrated test equation. The observable f can be any polynomial
with the indicated coordinate derivative. -/
theorem eval_mark (i : ι) {f g : (ι → ℝ) → ℝ} (hf : Obs f) (hg : Integrable
    (fun X => A.ρ m X * g X))
    (hd : ∀ X, HasDerivAt (fun t : ℝ => f (X+t • dir i)) (g X) 0) :
    A.Eval m i (fun u j => A.E u (fun X => X j * f X)) (A.E m g) := by
  let F := fun j (X : ι → ℝ) => X j * f X
  let Q := fun X => X i^2 * F i X
  have hF (j) : Obs (F j) := (Obs.coord _).mul hf
  have hQ : Obs Q := ((Obs.coord i).pow 2).mul (hF i)
  have hi₁ := (A.integrable_w m (hF i)).const_mul (m i)
  have hi₂ := (A.integrable_w m hQ).const_mul (4*A.l i)
  have hi₃ : ∀ j ∈ (Finset.univ : Finset ι),
      Integrable (fun X => A.J i j * (A.ρ m X * F j X)) :=
    fun j _ => (A.integrable_w m (hF j)).const_mul _
  have hi₄ := integrable_finsetSum _ hi₃
  let R := fun X => A.ρ m X *
    (m i*X i + 4*A.l i * X i^3 - ∑ j, A.J i j * X j) * f X
  have he : R = fun X =>
      (m i * (A.ρ m X * F i X) + 4*A.l i * (A.ρ m X * Q X)) -
        ∑ j, A.J i j * (A.ρ m X * F j X) := by
    funext X
    have hsum : (∑ j, A.J i j * (A.ρ m X * F j X)) =
        A.ρ m X * (∑ j, A.J i j * X j) * f X := by
      simp only [Finset.mul_sum,Finset.sum_mul,F]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    unfold R Q F
    ring
  have hr : Integrable R := by rw [he]; exact (hi₁.add hi₂).sub hi₄
  let V := fun X : ι → ℝ => m i*X i + 4*A.l i * X i^3 - ∑ j, A.J i j * X j
  have hint : Integrable (fun X => -(A.ρ m X * V X) * f X) := by
    simpa only [neg_mul] using! hr.neg
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := A.ρ m)
    (f' := fun X => -(A.ρ m X * V X)) (g := f) (g' := g) (v := dir i)
    hint hg (A.integrable_w m hf) (fun X _ => A.weight_derivative m X i)
    (fun X _ => hd X)
  change (∫ X, A.ρ m X * g X) = - ∫ X, -(A.ρ m X * V X) * f X at h
  simp only [neg_mul,integral_neg,neg_neg] at h
  change A.integral m g = ∫ X, R X at h
  rw [he,integral_sub _ hi₄,integral_add hi₁ hi₂,integral_finsetSum _ hi₃] at h
  · simp only [integral_const_mul] at h
    have h' : A.E m g = m i*A.E m (F i) + 4*A.l i*A.E m Q -
        ∑ j, A.J i j * A.E m (F j) := by
      simp only [E_eq]
      rw [h]
      simp only [integral,sub_div,add_div,Finset.sum_div,mul_div_assoc]
    refine ⟨_,A.E_deriv m (hF i) i,?_⟩
    change (m i+4*A.l i*A.G m i i)*A.E m (F i) - (∑ j, A.J i j * A.E m (F j)) -
      8*A.l i*((A.G m i i * A.E m (F i) - A.E m Q)/2) = _
    rw [h']
    ring
  · exact hi₁.add hi₂

theorem eval_H (i a b c : ι) : A.Eval m i (fun u j => A.H u j a b c)
    (dir i a * A.G m b c + dir i b * A.G m a c + dir i c * A.G m a b) := by
  let f := fun X : ι → ℝ => X a * X b * X c
  let g := fun X : ι → ℝ => dir i a * (X b*X c) + dir i b * (X a*X c) + dir i c * (X a*X b)
  have h (y z : ι) := A.integrable_w m ((Obs.coord y).mul (Obs.coord z))
  have j₁ := (h b c).const_mul (dir i a)
  have j₂ := (h a c).const_mul (dir i b)
  have j₃ := (h a b).const_mul (dir i c)
  have eq : (fun X => A.ρ m X * g X) = fun X =>
      dir i a * (A.ρ m X * (X b*X c)) + dir i b * (A.ρ m X * (X a*X c)) +
        dir i c * (A.ρ m X * (X a*X b)) := by funext; unfold g; ring
  have hg : Integrable (fun X => A.ρ m X * g X) := by rw [eq]; exact (j₁.add j₂).add j₃
  have he : A.E m g = dir i a * A.G m b c + dir i b * A.G m a c + dir i c * A.G m a b := by
    simp only [G,E_eq,integral]
    rw [eq,integral_add _ j₃,integral_add j₁ j₂]
    · simp only [integral_const_mul,add_div,mul_div_assoc]
    · exact j₁.add j₂
  have hd (X) : HasDerivAt (fun t : ℝ => f (X+t • dir i)) (g X) 0 := by
    unfold f g
    convert ((coordinate X i a).mul (coordinate X i b)).mul (coordinate X i c) using 1
    simp only [Pi.mul_apply,zero_smul,add_zero]
    ring
  have hf : Obs f := ((Obs.coord _).mul (Obs.coord _)).mul (Obs.coord _)
  rw [← he]
  convert A.eval_mark m i hf hg hd using 1
  funext u j
  unfold H f
  simp only [mul_assoc]

end Gas
end Ordered.Skeleton
