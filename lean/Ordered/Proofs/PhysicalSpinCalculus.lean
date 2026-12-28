-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinInsertion

/-! Insertion equations and their calculus. Only finite sums are taken.
A comparison column of the zero-field pair contributes a unit source
and a potential equal to the diagonal change. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic
open scoped Classical ENNReal Topology
open Ordered.TruePair
namespace Mass

variable {I : Type} [Fintype I]
open Ordered.TruePair.Field Bulk.Pair

namespace System
variable (g : System I)

lemma inserted (h : I → ℝ) {P : (I → ℝ) → ℝ} {D : I → (I → ℝ) → ℝ}
    (hp : TruePair.Tilt.Poly P) (hd : ∀ i, TruePair.Tilt.Poly (D i))
    (hder : ∀ i x, HasLineDerivAt ℝ P (D i x) x (delta i)) :
    g.Equation (g.diag h) (fun q j => g.avg h q (fun x => x j * P x))
      (fun q j => h j * g.avg h q P + g.avg h q (D j)) := by
  intro q i
  convert! g.differential h q i ((TruePair.Tilt.Poly.x i).mul hp) using 1
  unfold flux
  linarith only [g.ibp h q i hp (hd i) (hder i)]

theorem mean_eq (h : I → ℝ) : g.Equation (g.diag h) (g.mean h) (fun _ => h) := by
  have h₁ := g.inserted h (TruePair.Tilt.Poly.const 1) (D := fun _ _ => 0)
    (fun _ => TruePair.Tilt.Poly.const 0) (fun _ _ => hasDerivAt_const _ _)
  have h0 (q) : g.avg h q (fun _ => 0) = 0 := by simp [avg]
  have hu (q) : g.avg h q (fun _ => 1) = 1 := by simp [avg]
  simp only [mul_one,h0,hu,add_zero] at h₁
  exact h₁

theorem pair_eq (h : I → ℝ) (y : I) :
    g.Equation (g.diag h) (g.pair h y) (fun q i => h i * g.mean h q y + delta i y) := by
  have h₁ := g.inserted h (TruePair.Tilt.Poly.x y) (D := fun i _ => delta i y)
    (fun i => TruePair.Tilt.Poly.const _) (fun i x => coordinate x i y)
  have h₀ (q) (s : ℝ) : g.avg h q (fun _ => s) = s := by simp [avg]
  simp only [h₀] at h₁
  exact h₁

theorem mix_eq (h : I → ℝ) (y : I) :
    g.Equation (g.diag h) (g.mix h y)
      (fun q i => h i * g.diag h q y + 2*delta i y*g.mean h q y) := by
  have hder (i : I) (x : I → ℝ) :
      HasLineDerivAt ℝ (fun u : I → ℝ => u y * u y) (2*delta i y*x y) x (delta i) := by
    unfold HasLineDerivAt
    convert! (coordinate x i y).mul (coordinate x i y) using 1
    simp only [zero_smul,add_zero]
    ring
  have h₁ := g.inserted h ((TruePair.Tilt.Poly.x y).mul (TruePair.Tilt.Poly.x y))
    (D := fun i x => 2*delta i y*x y) (fun i => (TruePair.Tilt.Poly.const _).mul (TruePair.Tilt.Poly.x y)) hder
  have h₀ (q) (s : ℝ) : g.avg h q (fun x => s*x y) = s * g.mean h q y := by
    rw [avg,integral_const_mul]
    rfl
  simp only [h₀] at h₁
  exact h₁

def loss (h q : I → ℝ) (i : I) := 4*g.l i * (g.diag h q i - g.diag 0 q i)

theorem green_eq (h : I → ℝ) (y : I) :
    g.Equation (g.diag h) (g.green y)
      (fun q i => delta i y + g.loss h q i * g.green y q i) := by
  have he : g.Equation (g.diag 0) (g.green y) (fun _ i => delta i y) := by
    simpa only [Pi.zero_apply,zero_mul,zero_add] using! g.pair_eq 0 y
  intro q i
  convert! he q i using 1
  unfold flux loss
  ring

def corr (u q : I → ℝ) (i : I) := ∑ j, u j * g.green j q i

theorem corr_eq (h u : I → ℝ) :
    g.Equation (g.diag h) (g.corr u)
      (fun q i => u i + g.loss h q i * g.corr u q i) := by
  intro q i
  have he (j) := (g.green_eq h j q i).const_mul (u j)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => he j)
  have ht : (∑ j, u j * delta i j) = u i := by simp [delta,mul_ite]
  have hx : (∑ j, u j * (∑ k, g.J i k * g.green j q k)) =
      ∑ k, g.J i k * g.corr u q k := by
    simp only [Finset.mul_sum,corr]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  convert! hs using 1
  unfold flux
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,ht,hx]
  simp_rw [mul_left_comm (u _) ((q i + _)),mul_left_comm (u _) (g.loss h q i),
    ← Finset.mul_sum]
  rfl

variable {g} {d F R G S : (I → ℝ) → I → ℝ}

theorem Equation.add (hf : g.Equation d F R) (hg : g.Equation d G S) :
    g.Equation d (fun q j => F q j + G q j) (fun q j => R q j + S q j) := by
  intro q i
  convert! (hf q i).add (hg q i) using 1
  simp only [flux,mul_add,Finset.sum_add_distrib]
  ring

theorem Equation.sub (hf : g.Equation d F R) (hg : g.Equation d G S) :
    g.Equation d (fun q j => F q j - G q j) (fun q j => R q j - S q j) := by
  intro q i
  convert! (hf q i).sub (hg q i) using 1
  simp only [flux,mul_sub,Finset.sum_sub_distrib]
  ring

theorem Equation.prod (hf : g.Equation d F R) {v : (I → ℝ) → ℝ}
    {u : (I → ℝ) → I → ℝ}
    (hv : ∀ q i, HasDerivAt (fun t => v (g.step q i t)) (u q i) (0:ℝ)) :
    g.Equation d (fun q j => F q j * v q) (fun q j => R q j * v q - F q j * u q j) := by
  intro q i
  convert! (hf q i).mul (hv q i) using 1
  simp only [flux,step_zero,← mul_assoc,← Finset.sum_mul]
  ring

end System
end Mass
end Ordered.PhysicalSpin
end
