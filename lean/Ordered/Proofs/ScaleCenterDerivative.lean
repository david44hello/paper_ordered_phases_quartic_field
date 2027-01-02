-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleGradientUniform

/-! Control the potential on the cutoff by integrating along a straight line. The bound is uniform over all graphs with the given parameters. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

open Real
namespace Volume
variable {w : I → ℝ} {p : ℝ}

theorem square_real (hw : ∀ i, 0 < w i) (x : I → ℝ) :
    lp w 2 x ^ (2:ℕ) = TruePair.square w x := by
  rw [← rpow_natCast, Nat.cast_ofNat,power hw (by norm_num : (0:ℝ) < 2)]
  simp [TruePair.square]

theorem cauchy (hw : ∀ i, 0 < w i) (x y : I → ℝ) :
    |smear w x y| ≤ lp w 2 x * lp w 2 y := by
  have hx := nonneg hw 2 x
  have hy := nonneg hw 2 y
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  rw [sq_abs,mul_pow,square_real hw,square_real hw]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => √(w i)*x i) (fun i => √(w i)*y i)
  have he (i : I) : √(w i)*x i*(√(w i)*y i) = w i*x i*y i := by
    rw [mul_mul_mul_comm,← sq,sq_sqrt (hw i).le,mul_assoc]
  simpa only [smear,TruePair.square,he,mul_pow,sq_sqrt (hw _).le] using h

theorem pair_bound (hw : ∀ i, 0 < w i) (hv : ∑ i, w i ≤ d) (hp : 2 ≤ p)
    {x y : I → ℝ} {L U : ℝ} (hx : lp w p x ≤ L) (hy : lp w 128 y ≤ U) :
    |smear w x y| ≤ (d+1)*L * ((d+1)*U) := by
  have hd := (Finset.sum_nonneg (s := Finset.univ) fun i _ => (hw i).le).trans hv
  have hl := (nonneg hw _ _).trans hx
  exact (cauchy hw x y).trans (mul_le_mul
    ((embedding hw hv (by norm_num) hp x).trans (mul_le_mul_of_nonneg_left hx (by positivity)))
    ((embedding hw hv (by norm_num) (by norm_num : (2:ℝ) ≤ 128) y).trans
      (mul_le_mul_of_nonneg_left hy (by positivity))) (nonneg hw _ _) (by positivity))

end Volume

namespace Concrete
variable (B : Concrete I d q)

def centerCost (d q : ℝ) :=
  let c := polynomialCost d
  let r := fieldSize q (barrier q)
  let a := c * q^((3:ℝ)/4) * r^3
  let b := c * q^((1:ℝ)/4) * Real.log (2*q) * r^5
  let e := c * q^(-(1:ℝ)/4+9/(2*128)) * Real.log (2*q) * r^7
  ((d+1)*a + (d+1)*b + (d+1)*e) * ((d+1)*barrier q)

theorem derivative_bound (he : HeatEquation B.heat) {x y : I → ℝ}
    (h : B.heat.size q y ≤ barrier q) (hx : B.heat.size q x ≤ barrier q) :
    |D x B.potential y| ≤ centerCost d q := by
  have hw := B.a.volume
  have hv := B.a.heat.sizes.volume
  have hp := zero_lt_one.trans_le B.hq
  have hc := (B.polynomial he).cpos
  have hq := B.hq
  have hl := Real.log_nonneg (by linarith : 1 ≤ 2*q)
  have ht := (B.heat.norm_J hp y).symm
  have hu : 0 ≤ fieldSize q (B.heat.size q y) := by rw [fieldSize,ht]; positivity
  have hr : fieldSize q (B.heat.size q y) ≤ fieldSize q (barrier q) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hp.le _))
  have hvx := (ResolventTail.norm128 B.heat hq x).trans hx
  have aux {v : I → ℝ} {p c : ℝ} {n : ℕ} (hc : 0 ≤ c) (hp : 2 ≤ p)
      (hy : Volume.lp B.a.ref.w p v ≤ c * fieldSize q (B.heat.size q y)^n) :
      |smear B.a.ref.w v x| ≤ (d+1)*(c*fieldSize q (barrier q)^n)*((d+1)*barrier q) :=
    Volume.pair_bound hw hv hp
      (hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hr n) hc)) hvx
  let A := Action.sites B.a.ref
  have hP := A.testP B.M (white_standard I)
  have hR := A.testR B.M (white_standard I)
  have hS := A.testS B.M (white_standard I)
  obtain ⟨hp',hr',hs'⟩ := (B.polynomial he).gradients q le_rfl y
  have ho : B.M.Orthonormal B.a.ref.w := B.ortho
  have heq : D x B.potential y =
      smear B.a.ref.w (B.M.siteGrad (Site.P B) q y) x +
      smear B.a.ref.w (B.M.siteGrad (Site.R B) q y) x +
      smear B.a.ref.w (B.M.siteGrad (Site.S B) q y) x := by
    unfold Site.P Site.R Site.S
    rw [← B.M.differential ho hP,← B.M.differential ho hR,← B.M.differential ho hS,
      B.M.spatial hP,B.M.spatial hR,B.M.spatial hS]
    change D x (B.M.atScale (A.V B.M (white I)) q) y = _
    rw [B.M.spatial (A.testV B.M (white_standard I))]
    unfold Action.V
    rw [(hP.add hR).D_add hS,hP.D_add hR]
    rfl
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (aux (by positivity) (by norm_num) hp')
      (aux (by positivity) (by norm_num) hr'))) (aux (by positivity) (by norm_num) hs')).trans_eq ?_)
  unfold centerCost
  ring

end Concrete

end Ordered.ScaleEvolution
end
