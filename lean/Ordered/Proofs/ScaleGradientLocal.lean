-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleTailIncrement
public import Ordered.Proofs.ScaleVolumeHolder
public import Ordered.Proofs.ScaleHermiteGradient

/-! Volume estimates for the local derivatives as powers of a single field radius. -/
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
namespace Site
variable {s : ℝ} (B : Concrete I d q)

abbrev current (s : ℝ) := graph B.M B.a.ref s
abbrev size (s : ℝ) (x : I → ℝ) := Polynomial.radius s (B.heat.size s x)

lemma size_facts (hs : 1 ≤ s) (x : I → ℝ) :
    1 ≤ size B s x ∧ B.heat.size s x ≤ size B s x ∧ √s ≤ size B s x ^ 2 :=
  Polynomial.root_bound hs (rpow_nonneg (B.heat.cost_pos (zero_lt_one.trans_le hs) x) _)

lemma linear_estimate (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w 128 x ≤ size B s x :=
  (ResolventTail.norm128 B.heat hs x).trans (size_facts B hs x).2.1

lemma cubic_estimate (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/3) (fun i => (current B s).deriv₁ i (x i)) ≤
      Polynomial.localC d * size B s x ^ 3 := by
  have hp := zero_lt_one.trans_le hs
  rw [size,Polynomial.radius,mul_pow,← rpow_mul_natCast hp.le,
    show (1:ℝ)/4 * ((3:ℕ):ℝ) = 3/4 by norm_num,← mul_assoc]
  exact Polynomial.first_bound B hs x

def secondCost (d : ℝ) := 12*d*freeConst d + 2*(d + 6*d*d)
def secondFactor (d : ℝ) := 12*d+(d+1)*secondCost d

lemma const_norm {w : I → ℝ} (hw : ∀ i, 0 < w i) (hv : ∑ i, w i ≤ d)
    {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) :
    Volume.lp w p (fun _ => a) ≤ (d+1)*a := by
  have hp' := zero_lt_one.trans_le hp
  have hd := (Finset.sum_nonneg (s := Finset.univ) fun i _ => (hw i).le).trans hv
  refine (rpow_le_rpow_iff (Volume.nonneg hw _ _) (by positivity) hp').mp ?_
  rw [Volume.power hw hp',mul_rpow (by positivity) ha]
  simp only [abs_of_nonneg ha,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hv.trans ((le_add_of_nonneg_right zero_le_one).trans
    (self_le_rpow_of_one_le (by linarith) hp))) (by positivity)

lemma second_pt (hs : 1 ≤ s) (x : I → ℝ) (i : I) :
    |(current B s).deriv₂ i (x i)| ≤
      12*d*(x i*x i) + secondCost d * size B s x ^ 2 := by
  have hd := B.a.heat.sizes.nonneg
  have hl := B.a.heat.sizes.lam i
  have hr := regular B.path B.a.heat rfl rfl
  obtain ⟨hn,_,ht⟩ := size_facts B hs x
  have hz : |(current B s).D i| ≤ freeConst d * size B s x ^ 2 := by
    change |B.a.model.C i i - B.path.C s i i| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (B.path.c_le hs i i))]
    exact (hr.change s hs i i).trans (mul_le_mul_of_nonneg_left ht hr.nonneg)
  have hb : |(current B s).b i| ≤ (d+6*d*d)*size B s x ^ 2 :=
    (Polynomial.weight B.a.heat i).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn))
  have he : |x i ^ 2 - (current B s).D i| ≤ x i ^ 2 + freeConst d * size B s x ^ 2 :=
    (abs_sub _ _).trans (add_le_add (abs_of_nonneg (sq_nonneg _)).le hz)
  unfold Scale.Graph.deriv₂
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (12:ℝ),abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<12),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) he
    (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hb (by norm_num))).trans_eq ?_
  unfold secondCost
  ring

lemma second_estimate (hs : 1 ≤ s) (x : I → ℝ) :
    Volume.lp B.a.ref.w (128/2) (fun i => (current B s).deriv₂ i (x i)) ≤
      secondFactor d * size B s x ^ 2 := by
  have hd := B.a.heat.sizes.nonneg
  have hc : 0 ≤ secondCost d := by unfold secondCost freeConst Scale.Graph.sliceBound; positivity
  have hp : (1:ℝ) ≤ 128/2 := by norm_num
  have hx := linear_estimate B hs x
  have hh := (Volume.holder (p := 128) (q := 128) (r := 128/2) B.a.volume
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) x x).trans
      (mul_self_le_mul_self (Volume.nonneg B.a.volume _ _) hx)
  rw [← sq] at hh
  refine (Volume.split B.a.volume hp (x := fun i => 12*d*(x i*x i))
    (y := fun _ => secondCost d*size B s x^2) (second_pt B hs x)).trans ?_
  rw [Volume.scale B.a.volume (zero_lt_one.trans_le hp) (by positivity : 0 ≤ 12*d)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 12*d))
    (const_norm B.a.volume B.a.heat.sizes.volume hp
      (by positivity : 0 ≤ secondCost d*size B s x^2))).trans_eq ?_
  unfold secondFactor
  ring

end Site

end Ordered.ScaleEvolution
end
