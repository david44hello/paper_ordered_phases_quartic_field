-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinCalculus
public import Ordered.Proofs.PhysicalSpinLebowitz
public import Ordered.Proofs.PhysicalSpinMonotone
public import Ordered.Proofs.TruePairMean

/-! Uniform control of the local mass derivatives. The pair in the
majorants is the zero-field pair at the *starting* mass. -/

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
variable {g : System I} {h q r : I → ℝ}

lemma mean_pos (hh : ∀ i, 0 ≤ h i) (q : I → ℝ) (i : I) : 0 ≤ g.mean h q i :=
  TruePair.Tilt.mean_nonneg _ _ _ _ g.nonneg g.pos hh i

lemma green_pos (g : System I) (y : I) (q : I → ℝ) (i : I) :
    0 ≤ g.green y q i := nonneg_pair g.nonneg g.pos _ i y

lemma green_sym (g : System I) (y : I) (q : I → ℝ) (i : I) :
    g.green y q i = g.green i q y :=
  integral_congr_ae (ae_of_all _ fun x => mul_comm (x i) (x y))

lemma green_mono (hr : r ≤ q) (y i : I) : g.green y q i ≤ g.green y r i :=
  monotone_pair g.nonneg g.pos hr (h := 0) (fun _ => le_rfl) i y

lemma mean_le (hh : ∀ i, 0 ≤ h i) (hr : r ≤ q) (i : I) :
    g.mean h q i ≤ g.mean h r i := mean_mono g.nonneg g.pos hr hh i

lemma diag_pos (g : System I) (h q : I → ℝ) (i : I) : 0 ≤ g.diag h q i :=
  integral_nonneg fun x => mul_self_nonneg (x i)

lemma diag_hi (hh : ∀ i, 0 ≤ h i) (i : I) :
    g.diag h q i ≤ g.diag 0 q i + g.mean h q i ^ 2 := by
  have he := decreasing g.J q g.l g.nonneg g.pos (h := 0) (H := h)
    (fun _ => le_rfl) hh i i
  have hz := m_neg g.J q g.l g.pos 0 i
  rw [neg_zero] at hz
  have hm : m g.J q g.l 0 i = 0 := by linarith
  rw [c,c,hm,zero_mul,sub_zero,sub_le_iff_le_add] at he
  rw [sq]
  exact he

lemma loss_bounds (hh : ∀ i, 0 ≤ h i) (q : I → ℝ) (i : I) :
    0 ≤ g.loss h q i ∧ g.loss h q i ≤ 4*g.l i*g.mean h q i ^ 2 := by
  have hp := g.pos i
  have ht : g.diag 0 q i ≤ g.diag h q i :=
    monotone_pair g.nonneg g.pos (fun _ => le_rfl) hh i i
  have hu : g.diag h q i ≤ g.diag 0 q i + g.mean h q i ^ 2 := diag_hi hh i
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left (by linarith) (by positivity : 0 ≤ 4*g.l i)⟩

lemma cov_le (hh : ∀ i, 0 ≤ h i) (y i : I) :
    0 ≤ c g.J q g.l h i y ∧ c g.J q g.l h i y ≤ g.green y q i := by
  have he := decreasing g.J q g.l g.nonneg g.pos (h := 0) (H := h)
    (fun _ => le_rfl) hh i y
  have hz := m_neg g.J q g.l g.pos 0 i
  rw [neg_zero] at hz
  have hm : m g.J q g.l 0 i = 0 := by linarith
  refine ⟨fkg g.nonneg g.pos hh _ _ _,he.trans ?_⟩
  rw [c,hm,zero_mul,sub_zero]
  exact le_rfl

def rateM (g : System I) (h : I → ℝ) (y : I) (q : I → ℝ) (i : I) :=
  -4*g.l i*(g.avg h q (fun x => x i*x i*x y) - g.diag h q i*g.mean h q y)

def rateD (g : System I) (h : I → ℝ) (y : I) (q : I → ℝ) (i : I) :=
  -4*g.l i*(g.avg h q (fun x => x i*x i*(x y*x y)) - g.diag h q i*g.diag h q y)

lemma mean_deriv (g : System I) (h : I → ℝ) (y : I) (q : I → ℝ) (i : I) :
    HasDerivAt (fun t => g.mean h (g.step q i t) y) (g.rateM h y q i) (0:ℝ) :=
  g.differential h q i (TruePair.Tilt.Poly.x y)

lemma diag_deriv (g : System I) (h : I → ℝ) (y : I) (q : I → ℝ) (i : I) :
    HasDerivAt (fun t => g.diag h (g.step q i t) y) (g.rateD h y q i) (0:ℝ) :=
  g.differential h q i ((TruePair.Tilt.Poly.x y).mul (TruePair.Tilt.Poly.x y))

lemma mean_loss (hh : ∀ i, 0 ≤ h i) (y : I) (q : I → ℝ) (i : I) :
    -g.rateM h y q i ≤ 8*g.l i*g.mean h q i*g.green y q i := by
  have he := TruePair.Tilt.skew g.J q g.l h g.nonneg g.pos hh y i
  have hm : TruePair.Tilt.third g.J q g.l h y i = g.avg h q (fun x => x i*x i*x y) :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hm] at he
  have hc : c g.J q g.l h y i ≤ g.green y q i :=
    (cov_le (g := g) (q := q) hh i y).2.trans_eq (g.green_sym i q y)
  have hb := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc zero_le_two) (mean_pos (g := g) hh q i))
  change g.avg h q (fun x => x i*x i*x y) - g.diag h q i*g.mean h q y ≤
    2 * g.green y q i * g.mean h q i at hb
  unfold rateM
  have := g.pos i
  linear_combination 4 * g.l i * hb

lemma diag_loss (hh : ∀ i, 0 ≤ h i) (y : I) (q : I → ℝ) (i : I) :
    -g.rateD h y q i ≤ 8*g.l i*g.green y q i^2 +
      16*g.l i*g.mean h q i*g.mean h q y*g.green y q i := by
  have he := PhysicalSpin.Lebowitz.bound g.J q g.l g.nonneg g.pos hh i y
  obtain ⟨hc,hc'⟩ := cov_le (g := g) (q := q) hh y i
  have hp := mean_pos (g := g) hh q i
  have hp' := mean_pos (g := g) hh q y
  have hu := he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ hc hc' 2)
      (mul_le_mul_of_nonneg_left hc' (mul_nonneg (mul_nonneg zero_le_two hp) hp'))) zero_le_two)
  change g.avg h q (fun x => x i*x i*(x y*x y)) - g.diag h q i*g.diag h q y ≤
    2 * (g.green y q i ^ 2 + 2*g.mean h q i*g.mean h q y*g.green y q i) at hu
  unfold rateD
  have := g.pos i
  linear_combination 4 * g.l i * hu

end System
end Mass
end Ordered.PhysicalSpin
end
