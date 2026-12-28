-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleMeshGraph
public import Ordered.Proofs.ScaleLowMoment

/-! Compare the shifted and unshifted squared row increments spectrally. The covariance increment has the same bound multiplied by the shift. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace Modes
variable {w : I → ℝ} {M : Modes (I → ℝ) I}

def displacement (w : I → ℝ) (K : I → I → ℝ) (j k : I) :=
  ∑ i, w i * (K i j - K i k)^2

theorem displacement_modes (ho : M.Orthonormal w) (s : ℝ) (j k : I) :
    displacement w (M.kernel s) j k = ∑ i, M.r s i ^ 2 * (M.b i j - M.b i k)^2 := by
  let f := fun i => M.kernel s j i - M.kernel s k i
  have he : displacement w (M.kernel s) j k = TruePair.square w f := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [M.symmetric s i j,M.symmetric s i k]
  rw [he,← parseval ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : f = M.synth (M.rowCoord s j - M.rowCoord s k) := by
    rw [map_sub,M.synth_row,M.synth_row]
    rfl
  have hm : smear w f (M.b i) = M.rowCoord s j i - M.rowCoord s k i := by
    rw [hf]
    refine Eq.trans ?_ (M.project ho (M.rowCoord s j - M.rowCoord s k) i)
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hm,rowCoord,rowCoord,← mul_sub,mul_pow]

theorem displacement_le (ho : M.Orthonormal w) (hq : 0 ≤ q) (j k : I) :
    displacement w (M.kernel q) j k ≤ displacement w (M.kernel 0) j k := by
  rw [displacement_modes ho,displacement_modes ho]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (M.r_pos hq _).le (IncGaussian.r_anti M le_rfl hq i) _) (sq_nonneg _)

def variance (M : Modes (I → ℝ) I) (q : ℝ) (j k : I) :=
  M.kernel 0 j j - M.kernel q j j + (M.kernel 0 k k - M.kernel q k k) -
    2 * (M.kernel 0 j k - M.kernel q j k)

theorem variance_bounds (ho : M.Orthonormal w) (hq : 0 ≤ q) (j k : I) :
    variance M q j k ∈ Icc 0 (q * displacement w (M.kernel 0) j k) := by
  have he : variance M q j k =
      ∑ i, (M.r 0 i - M.r q i) * (M.b i j - M.b i k)^2 := by
    simp only [variance,kernel,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,displacement_modes ho,Finset.mul_sum]
  have h (i) := IncGaussian.r_anti M (le_refl (0:ℝ)) hq i
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (h i)) (sq_nonneg _),
    Finset.sum_le_sum fun i _ => ?_⟩
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hi : M.r 0 i - M.r q i = q * (M.r 0 i * M.r q i) := by
    have hp := M.pos i
    have ht := hp.trans_le (le_add_of_nonneg_right hq)
    simp only [r,add_zero]
    field_simp
    ring
  rw [hi,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i)
    (M.r_pos le_rfl i).le) hq

end Modes

end Ordered.ScaleEvolution
end
