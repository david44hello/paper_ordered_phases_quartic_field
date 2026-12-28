-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairDyadic

/-! High-mass choice in (sc:pair). The reference mass, field and
decrements refer to the same finite model as the target smears. The
remaining inputs are compatible with the endpoint bounds in the Thermal
development. Temperature and periodicity play no role. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Reference
open Ordered.TruePair.Block
variable {I : Type} [Fintype I] {d τ : ℝ} {ref : Scale.Graph I}

/-- Reference bare mass in the site-volume convention, d = 0. -/
def mass (ref : Scale.Graph I) (K : Kernel I) (τ : ℝ) (i : I) :=
  1 + τ - 12*ref.lam i * K i i +
    96*ref.lam i * Scale.single ref.w (fun j => ref.lam j * K i j ^ 3)

def quad (J : Kernel I) (ref : Scale.Graph I) (K : Kernel I) (τ : ℝ) (i : I) :=
  (∑ j, J i j) + ref.w i * mass ref K τ i

def sqBound (d : ℝ) := Scale.Graph.sliceBound d * 2
def betaBound (d : ℝ) := d + 6*d^2
def lowCost (d : ℝ) := 288*d^2*freeConst d*sqBound d + 2*betaBound d
def span (d τ : ℝ) := τ + 12*d*freeConst d*Real.sqrt τ + 2*betaBound d

lemma coeff (heat : ref.HeatBlocks d) (i : I) : |ref.b i| ≤ betaBound d := by
  have hD : |ref.D i| ≤ d := by
    have he : 0 ≤ ref.D i := sub_nonneg.mpr
      (hasSum_le (fun k => heat.le k i i) (heat.sumK i i) (heat.sumC i i))
    rw [abs_of_nonneg he]
    exact heat.qBound i i
  have hd := heat.sizes.nonneg
  have he : ref.b i = ref.beta i + 6 * ref.lam i * ref.D i := by rw [Scale.Graph.beta]; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (heat.sizes.beta i) ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (heat.sizes.lam i) (by norm_num)) hD
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma cube {K : Kernel I} (heat : ref.HeatBlocks d)
    (hl : ∀ i, 0 < ref.lam i) (hk : ∀ i j, 0 ≤ K i j ∧ K i j ≤ ref.C i j)
    {F : ℝ} (hf : 0 ≤ F) (he : ∀ i j, ref.C i j - K i j ≤ F) (i : I) :
    let E := Scale.single ref.w (fun j => ref.lam j * ref.C i j ^ 3) -
      Scale.single ref.w (fun j => ref.lam j * K i j ^ 3)
    0 ≤ E ∧ E ≤ 3*d*F*sqBound d := by
  have hd := heat.sizes.nonneg
  dsimp only
  rw [Scale.single,Scale.single,← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_nonneg fun j _ => sub_nonneg.mpr ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hk i j).1 (hk i j).2 _) (hl j).le) (heat.sizes.weight j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (square_rows heat i)
    (by positivity : 0 ≤ 3*d*F))
  rw [square,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨h0,h1⟩ := hk i j
  have hn := h0.trans h1
  have h : ref.C i j ^ 3 - K i j ^ 3 ≤ F * (3*ref.C i j ^ 2) := by
    have hi : ref.C i j ^ 2 + ref.C i j * K i j + K i j ^ 2 ≤ 3*ref.C i j ^ 2 := by
      nlinarith [pow_le_pow_left₀ h0 h1 2,mul_le_mul_of_nonneg_left h1 hn]
    exact (le_of_eq (by ring : ref.C i j ^ 3 - K i j ^ 3 =
      (ref.C i j - K i j)*(ref.C i j ^ 2 + ref.C i j*K i j + K i j ^ 2))).trans
        (mul_le_mul (he i j) hi (by positivity) hf)
  rw [← mul_sub,← mul_sub]
  have he' := mul_le_mul ((abs_le.mp (heat.sizes.lam j)).2) h
    (sub_nonneg.mpr (pow_le_pow_left₀ h0 h1 3)) hd
  exact (mul_le_mul_of_nonneg_left he' (heat.sizes.weight j)).trans_eq (by ring)

lemma span_bound {K : Kernel I} (heat : ref.HeatBlocks d) (ht : 1 ≤ τ)
    (hbig : lowCost d ≤ Real.sqrt τ) (hl : ∀ i, 0 < ref.lam i)
    (hk : ∀ i j, 0 ≤ K i j ∧ K i j ≤ ref.C i j)
    (he : ∀ i j, ref.C i j - K i j ≤ freeConst d * Real.sqrt τ)
    (J : Kernel I) (i : I) :
    bare ref J i ≤ quad J ref K τ i ∧ quad J ref K τ i ≤ bare ref J i + span d τ * ref.w i := by
  have hd := heat.sizes.nonneg
  have hf : 0 ≤ freeConst d := by unfold freeConst Scale.Graph.sliceBound; positivity
  have hB : 0 ≤ betaBound d := by unfold betaBound; positivity
  have ht' := Real.one_le_sqrt.mpr ht
  have hl' := (abs_le.mp (heat.sizes.lam i)).2
  obtain ⟨hp,hq⟩ := cube heat hl hk (by positivity) he i
  have hm := mul_le_mul hl' hq hp hd
  have hn := mul_le_mul hl' (he i i) (sub_nonneg.mpr (hk i i).2) hd
  have hr : lowCost d * Real.sqrt τ ≤ τ := by
    simpa only [Real.mul_self_sqrt (by linarith : 0 ≤ τ)] using
      mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg τ)
  have hb := abs_le.mp (coeff heat i)
  have hu := le_mul_of_one_le_right hB ht'
  have hx := mul_nonneg (hl i).le (sub_nonneg.mpr (hk i i).2)
  have hy := mul_nonneg (hl i).le hp
  unfold lowCost at hr
  unfold bare quad mass span
  constructor
  · apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (heat.sizes.weight i)
    linarith only [hr,hm,hb.2,hu,hx]
  · rw [add_assoc,mul_comm _ (ref.w i),← mul_add]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (heat.sizes.weight i)
    linarith only [hn,hb.1,hy]

end Reference
end Ordered.TruePair
end
