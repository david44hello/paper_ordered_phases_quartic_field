-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinRates

/-! Two supersolutions with coefficients frozen at the starting mass.
The correction columns absorb the varying field and derivative losses.
Their additional potential term is nonnegative by Griffiths. -/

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
variable {g} {h q r : I → ℝ}

lemma lower_bound {F : (I → ℝ) → I → ℝ} (r b : I → ℝ)
    (hh : ∀ q ≥ r, ∀ i, -b i ≤ F q i) :
    ∃ B, 0 < B ∧ ∀ q ≥ r, ∀ i, -B ≤ F q i := by
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (b j))
  refine ⟨(∑ j, |b j|) + 1,by linarith,fun q hq i => (neg_le_neg ?_).trans (hh q hq i)⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |b j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))

lemma mean_continuous (g : System I) (h r : I → ℝ) (i : I) :
    ContinuousOn (fun q => g.mean h q i) (Ici r) :=
  mean_cont _ _ _ g.pos (TruePair.Tilt.Poly.x i)

lemma pair_continuous (g : System I) (h r : I → ℝ) (i j : I) :
    ContinuousOn (fun q => g.pair h j q i) (Ici r) :=
  mean_cont _ _ _ g.pos ((TruePair.Tilt.Poly.x i).mul (TruePair.Tilt.Poly.x j))

lemma green_cont (g : System I) (r : I → ℝ) (i j : I) :
    ContinuousOn (fun q => g.green j q i) (Ici r) :=
  g.pair_continuous 0 r i j

lemma mix_cont (g : System I) (h r : I → ℝ) (i j : I) :
    ContinuousOn (fun q => g.mix h j q i) (Ici r) :=
  mean_cont _ _ _ g.pos ((TruePair.Tilt.Poly.x i).mul
    ((TruePair.Tilt.Poly.x j).mul (TruePair.Tilt.Poly.x j)))

lemma corr_cont (g : System I) (u r : I → ℝ) (i : I) :
    ContinuousOn (fun q => g.corr u q i) (Ici r) :=
  continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (g.green_cont r i j)

lemma corr_pos (g : System I) {u : I → ℝ} (hu : ∀ j, 0 ≤ u j) (q : I → ℝ) (i : I) :
    0 ≤ g.corr u q i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hu j) (g.green_pos j q i)

def pc (g : System I) (h r : I → ℝ) (y i : I) :=
  12*g.l i*(g.mean h r i)^2*g.green y r i

def mc (g : System I) (h r : I → ℝ) (y i : I) :=
  24*g.l i*g.mean h r i*(g.green y r i)^2 +
    24*g.l i*(g.mean h r i)^2*g.mean h r y*g.green y r i

lemma pc_pos (g : System I) (h r : I → ℝ) (y i : I) : 0 ≤ g.pc h r y i := by
  have := g.pos i
  have := g.green_pos y r i
  unfold pc
  positivity

lemma mc_pos (hh : ∀ i, 0 ≤ h i) (r : I → ℝ) (y i : I) : 0 ≤ g.mc h r y i := by
  have := g.pos i
  have := g.green_pos y r i
  have := mean_pos (g := g) hh r i
  have := mean_pos (g := g) hh r y
  unfold mc
  positivity

lemma pc_le (hh : ∀ i, 0 ≤ h i) (hr : r ≤ q) (y i : I) :
    g.pc h q y i ≤ g.pc h r y i := by
  have := g.pos i
  have := g.green_pos y q i
  have := mean_pos (g := g) hh q i
  have := mean_pos (g := g) hh r i
  unfold pc
  gcongr
  · exact mean_le hh hr i
  · exact green_mono hr y i

lemma mc_le (hh : ∀ i, 0 ≤ h i) (hr : r ≤ q) (y i : I) :
    g.mc h q y i ≤ g.mc h r y i := by
  have := g.pos i
  have := g.green_pos y q i
  have := g.green_pos y r i
  have := mean_pos (g := g) hh q i
  have := mean_pos (g := g) hh r i
  have := mean_pos (g := g) hh q y
  have := mean_pos (g := g) hh r y
  have hm := mean_le (g := g) hh hr i
  have hn := mean_le (g := g) hh hr y
  have hg := green_mono (g := g) hr y i
  rw [mc,mc]
  refine add_le_add ?_ ?_
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity))
      (pow_le_pow_left₀ (g.green_pos y q i) hg 2) (sq_nonneg _) (by positivity)
  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mean_pos hh q i) hm 2) (by positivity)) hn (by positivity)
      (by positivity)) hg (by positivity) (by positivity)

theorem pair_lower (hh : ∀ i, 0 ≤ h i) (r : I → ℝ) (y i : I) :
    0 ≤ g.pair h y r i + g.corr (g.pc h r y) r i -
      (g.green y r i + g.mean h r i * g.mean h r y) := by
  let u := g.pc h r y
  have hp (q i) := g.corr_pos (g.pc_pos h r y) q i
  have he := ((g.pair_eq h y).add (g.corr_eq h u)).sub
    ((g.green_eq h y).add ((g.mean_eq h).prod (v := fun q => g.mean h q y)
      (u := g.rateM h y) (g.mean_deriv h y)))
  refine g.comparison (g.diag_pos h) he ?_ ?_ ?_ i
  · intro q hq j
    have h₀ := mean_pos (g := g) hh q j
    have hn := mul_nonneg (loss_bounds (g := g) hh q j).1 (hp q j)
    have h₁ := mul_le_mul_of_nonneg_right (loss_bounds (g := g) hh q j).2 (g.green_pos y q j)
    have h₂ := mul_le_mul_of_nonneg_left (mean_loss (g := g) hh y q j) h₀
    have h₃ := pc_le (g := g) hh hq y j
    unfold pc at h₃
    dsimp only [u,pc]
    linarith only [hn,h₁,h₂,h₃]
  · intro j
    exact ((g.pair_continuous h r j y).add (g.corr_cont u r j)).sub
      ((g.green_cont r j y).add ((g.mean_continuous h r j).mul (g.mean_continuous h r y)))
  · refine lower_bound r (fun j => g.green y r j + g.mean h r j*g.mean h r y) ?_
    intro q hq j
    have hx : 0 ≤ g.pair h y q j :=
      (g.green_pos y q j).trans (monotone_pair g.nonneg g.pos (fun _ => le_rfl) hh j y)
    have hy := mul_le_mul (mean_le (g := g) hh hq j) (mean_le (g := g) hh hq y)
      (mean_pos hh q y) (mean_pos hh r j)
    dsimp only [u]
    linarith only [green_mono (g := g) hq y j,hx,hy,hp q j]

theorem mix_lower (hh : ∀ i, 0 ≤ h i) (r : I → ℝ) (y i : I) :
    0 ≤ g.mix h y r i + g.corr (g.mc h r y) r i -
      ((g.green y r i*g.mean h r y + g.green y r i*g.mean h r y) +
        g.mean h r i * g.diag h r y) := by
  let u := g.mc h r y
  have hp (q i) := g.corr_pos (mc_pos (g := g) hh r y) q i
  have hu := (g.green_eq h y).prod (v := fun q => g.mean h q y)
    (u := g.rateM h y) (g.mean_deriv h y)
  have he := ((g.mix_eq h y).add (g.corr_eq h u)).sub
    ((hu.add hu).add ((g.mean_eq h).prod (v := fun q => g.diag h q y)
      (u := g.rateD h y) (g.diag_deriv h y)))
  refine g.comparison (g.diag_pos h) he ?_ ?_ ?_ i
  · intro q hq j
    have hm := mean_pos (g := g) hh q j
    have hm' := mean_pos (g := g) hh q y
    have hg := g.green_pos y q j
    have hn := mul_nonneg (loss_bounds (g := g) hh q j).1 (hp q j)
    have h₁ := mul_le_mul_of_nonneg_right (loss_bounds (g := g) hh q j).2 (mul_nonneg hg hm')
    have h₂ := mul_le_mul_of_nonneg_left (mean_loss (g := g) hh y q j) hg
    have h₃ := mul_le_mul_of_nonneg_left (diag_loss (g := g) hh y q j) hm
    have h₄ := mc_le (g := g) hh hq y j
    dsimp only [u,mc]
    unfold mc at h₄
    linarith only [hn,h₁,h₂,h₃,h₄]
  · intro j
    have hv := (g.green_cont r j y).mul (g.mean_continuous h r y)
    exact ((g.mix_cont h r j y).add (g.corr_cont u r j)).sub
      ((hv.add hv).add ((g.mean_continuous h r j).mul (g.pair_continuous h r y y)))
  · let U := g.green y r y + g.mean h r y^2
    refine lower_bound r (fun j => 2*g.green y r j*g.mean h r y + g.mean h r j * U) ?_
    intro q hq j
    have hx : 0 ≤ g.mix h y q j := mixed_pos g.nonneg g.pos hh q j y
    have hy := mul_le_mul (green_mono (g := g) hq y j) (mean_le (g := g) hh hq y)
      (mean_pos hh q y) (g.green_pos _ _ _)
    have hd : g.diag h q y ≤ U := (diag_hi (g := g) (q := q) hh y).trans
      (add_le_add (green_mono (g := g) hq y y) (pow_le_pow_left₀ (mean_pos hh q y) (mean_le hh hq y) 2))
    have hz := mul_le_mul (mean_le (g := g) hh hq j) hd (g.diag_pos _ _ _) (mean_pos hh r j)
    dsimp only [u]
    linarith only [hx,hy,hz,hp q j]

end System
end Mass
end Ordered.PhysicalSpin
end
