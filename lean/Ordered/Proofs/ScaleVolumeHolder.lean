-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleVolumeOrder

/-! Weighted Hölder at any three positive exponents satisfying the reciprocal identity. -/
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

theorem holder (hw : ∀ i, 0 < w i) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (he : p⁻¹ + q⁻¹ = r⁻¹) (x y : I → ℝ) :
    lp w r (fun i => x i * y i) ≤ lp w p x * lp w q y := by
  have hh : HolderConjugate (p/r) (q/r) := by
    refine ⟨?_,by positivity,by positivity⟩
    rw [inv_div,inv_div,div_eq_mul_inv,div_eq_mul_inv,← mul_add,he,mul_inv_cancel₀ hr.ne',inv_one]
  let F (p : ℝ) (x : I → ℝ) (i : I) := (w i * |x i|^p)^(r/p)
  have hn (p : ℝ) (x : I → ℝ) (i : I) : 0 ≤ F p x i :=
    rpow_nonneg (mul_nonneg (hw i).le (by positivity)) _
  have heq (i : I) : w i * |x i * y i|^r = F p x i * F q y i := by
    unfold F
    rw [abs_mul,mul_rpow (abs_nonneg _) (abs_nonneg _),
      mul_rpow (hw i).le (by positivity),mul_rpow (hw i).le (by positivity),
      ← rpow_mul (abs_nonneg _),← rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hq.ne',mul_mul_mul_comm (w i ^ _),
      ← rpow_add (hw i),div_eq_mul_inv,div_eq_mul_inv,← mul_add,he,mul_inv_cancel₀ hr.ne',rpow_one]
  have side {a : ℝ} (ha : 0 < a) (z : I → ℝ) :
      (∑ i, F a z i ^ (a/r)) ^ (1/(a/r)) = lp w a z ^ r := by
    have hh' (i : I) : F a z i ^ (a/r) = w i * |z i|^a := by
      unfold F
      rw [← rpow_mul (mul_nonneg (hw i).le (by positivity)),
        show r/a*(a/r) = 1 by field_simp,rpow_one]
    simp_rw [hh']
    rw [lp,← rpow_mul (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le
      (by positivity : 0 ≤ |z i|^a)),one_div,inv_div,div_eq_inv_mul]
  refine (rpow_le_rpow_iff (nonneg hw _ _)
    (mul_nonneg (nonneg hw _ _) (nonneg hw _ _)) hr).mp ?_
  rw [power hw hr,mul_rpow (nonneg hw _ _) (nonneg hw _ _)]
  simp_rw [heq]
  rw [← side hp x,← side hq y]
  exact inner_le_Lp_mul_Lq_of_nonneg _ hh (fun i _ => hn p x i) (fun i _ => hn q y i)

end Volume

end Ordered.ScaleEvolution
end
