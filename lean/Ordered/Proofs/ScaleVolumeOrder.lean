-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionSpatial

/-! Monotonicity, scalar multiplication and the triangle inequality in the graph volume convention. -/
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
variable {w x y z : I → ℝ} {p r A : ℝ}

theorem mono (hw : ∀ i, 0 < w i) (hp : 0 < p) (h : ∀ i, |x i| ≤ |y i|) :
    lp w p x ≤ lp w p y := by
  refine (rpow_le_rpow_iff (nonneg hw _ _) (nonneg hw _ _) hp).mp ?_
  rw [power hw hp,power hw hp]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (rpow_le_rpow (abs_nonneg _) (h i) hp.le) (hw i).le

theorem scale (hw : ∀ i, 0 < w i) (hp : 0 < p) (ha : 0 ≤ A) (x : I → ℝ) :
    lp w p (fun i => A * x i) = A * lp w p x := by
  have hx := nonneg hw p x
  apply (rpow_left_inj (nonneg hw _ _) (mul_nonneg ha hx) hp.ne').mp
  rw [power hw hp, mul_rpow ha hx,power hw hp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_mul,abs_of_nonneg ha,mul_rpow ha (abs_nonneg _),mul_left_comm]

def embed (w : I → ℝ) (p : ℝ) (x : I → ℝ) :
    PiLp (ENNReal.ofReal p) (fun _ : I => ℝ) :=
  WithLp.toLp _ fun i => w i ^ p⁻¹ * x i

theorem norm_embed (hw : ∀ i, 0 < w i) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (x : I → ℝ) :
    ‖embed w p x‖ = lp w p x := by
  have hp0 := zero_lt_one.trans_le hp
  have hp' := ENNReal.toReal_ofReal hp0.le
  rw [PiLp.norm_eq_sum (hp'.symm ▸ hp0 : 0 < (ENNReal.ofReal p).toReal),hp',one_div,lp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖w i ^ p⁻¹ * x i‖ ^ p = _
  rw [norm_mul,Real.norm_of_nonneg (rpow_nonneg (hw i).le _),
    mul_rpow (rpow_nonneg (hw i).le _) (norm_nonneg _),rpow_inv_rpow (hw i).le hp0.ne',
    Real.norm_eq_abs]

theorem add (hw : ∀ i, 0 < w i) (hp : 1 ≤ p) (x y : I → ℝ) :
    lp w p (x+y) ≤ lp w p x + lp w p y := by
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have h : embed w p (x+y) = embed w p x + embed w p y := by ext; simp [embed,mul_add]
  rw [← norm_embed hw hp, ← norm_embed hw hp, ← norm_embed hw hp,h]
  exact norm_add_le _ _

theorem split (hw : ∀ i, 0 < w i) (hp : 1 ≤ p) (h : ∀ i, |z i| ≤ x i + y i) :
    lp w p z ≤ lp w p x + lp w p y :=
  (mono (y := x+y) hw (zero_lt_one.trans_le hp) (fun i => (h i).trans (le_abs_self _))).trans
    (add hw hp x y)

theorem bound (hw : ∀ i, 0 < w i) (hp : 0 < p) (ha : 0 ≤ A)
    (h : ∀ i, |x i| ≤ A * |y i|) :
    lp w p x ≤ A * lp w p y := by
  rw [← scale hw hp ha]
  exact mono hw hp fun i => by rw [abs_mul,abs_of_nonneg ha]; exact h i

end Volume

end Ordered.ScaleEvolution
end
