-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleEvolutionApplication

/-! Convert the resolvent row displacement to an estimate for the heat increments of a bounded observation. -/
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
namespace Smoothing
variable {s u M p : ℝ} {w f x : I → ℝ} {G : Model I}

variable {H : Heat G} {B : ℝ}

theorem dual {f y : I → ℝ} (hw : ∀ i, 0 < w i)
    (hy : ∀ i, |y i| ≤ B) :
    |smear w f y| ≤ absRow w f * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [absRow,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_mul,abs_of_pos (hw i)]
  exact mul_le_mul_of_nonneg_left (hy i) (mul_nonneg (hw i).le (abs_nonneg _))

theorem compose (G : Model I) (K L : TruePair.Block.Kernel I) (x : I → ℝ) :
    TruePair.Block.act G (comp G.w K L) x = TruePair.Block.act G K (TruePair.Block.act G L x) := by
  ext i
  simp only [TruePair.Block.act,smear,comp,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem displacement (b : Path G) (he : HeatEquation H) (hs : 1 ≤ s) (hu : 0 < u)
    (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) (i : I) :
    let y := TruePair.Block.act G (b.C s) x
    |y i - TruePair.Block.act G (H.H u) y i| ≤ 2*u*B := by
  intro y
  have heq : y i - TruePair.Block.act G (H.H u) y i = smear G.w (diff G.w (H.H u) (b.C s) i) x := by
    unfold y
    rw [← compose]
    simp only [smear,diff,TruePair.Block.act,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [heq]
  exact (dual G.volume hx).trans (mul_le_mul_of_nonneg_right (b.displacement he hs hu i) hB)

theorem uniform (b : Path G) (hs : 1 ≤ s) (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) (i : I) :
    |TruePair.Block.act G (b.C s) x i| ≤ B/s := by
  have he : absRow G.w (b.C s i) = row G.w (b.C s i) := by
    simp only [absRow,row,abs_of_nonneg (b.cpos hs _ _)]
  refine (dual G.volume hx).trans ?_
  rw [he,le_div_iff₀' (zero_lt_one.trans_le hs),← mul_assoc]
  exact mul_le_of_le_one_left hB (b.c_small hs i)

theorem sum_identity (hu : 0 < u) (H : Heat G) (y : I → ℝ) :
    TruePair.Block.avg G.w (H.H u) (fun i j => (y i - y j)^2) =
      2 * ∑ i, G.w i * y i * (y i - TruePair.Block.act G (H.H u) y i) := by
  let f := fun i j => y i * (y i - y j)
  have hh (i j : I) : (y i-y j)^2 = f i j + f j i := by unfold f;ring
  have he : TruePair.Block.avg G.w (H.H u) (fun i j => (y i - y j)^2) =
      TruePair.Block.avg G.w (H.H u) f + TruePair.Block.avg G.w (H.H u) (fun i j => f j i) := by
    simp only [TruePair.Block.avg,hh,mul_add,Finset.sum_add_distrib]
  rw [he,flip_avg (H.sym u hu.le) G.w f,← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := H.stochastic u hu.le i
  have hm : y i = ∑ j, G.w j * H.H u i j * y i := by
    rw [← Finset.sum_mul]
    exact (one_mul _).symm.trans (congrArg (· * y i) hi.symm)
  have hsub : y i - TruePair.Block.act G (H.H u) y i = ∑ j, G.w j * H.H u i j * (y i - y j) := by
    simp only [mul_sub, Finset.sum_sub_distrib,TruePair.Block.act,smear]
    rw [← hm]
  rw [hsub,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by unfold f; ring

end Smoothing

end Ordered.ScaleEvolution
end
