-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairSmear
public import Ordered.Proofs.ScaleHeat
public import Ordered.Proofs.TruePairModel

/-! The bounded change of resolvent at fixed mass. The square-row bound
is deduced from the same free heat blocks used for the vacuum estimates. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk

variable {I : Type} [Fintype I] {d v S : ℝ} {K : I → I → ℝ}

theorem square_rows {ref : Scale.Graph I} (heat : ref.HeatBlocks d) (i : I) :
    square ref.w (ref.C i) ≤ Scale.Graph.sliceBound d * 2 := by
  let b := Scale.Graph.sliceBound d
  have hs : HasSum (fun n => Scale.single ref.w (heat.square.C₂ n i))
      (square ref.w (ref.C i)) :=
    hasSum_sum fun j _ => (heat.square.sumC i j).mul_left (ref.w j)
  have hh : HasSum (fun n => b * Scale.radius n) (b * 2) := by
    simpa only [Scale.radius,show (1 - 1/2 : ℝ)⁻¹ = 2 by norm_num] using
      (hasSum_geometric_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).mul_left b
  apply hasSum_le _ hs hh
  intro n
  refine le_trans ?_ (heat.square.row n i)
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (heat.square.leC n i j) (heat.sizes.weight j)

namespace Model
variable {g : Model I}

/-- Use the two column equations, summing by parts in counting units. -/
theorem resolvent_diff (hK : Pair.Resolvent g.J (fun i => v*g.w i) K) (i j : I) :
    g.C i j - K i j = (v-1) * comp g.w g.C K i j := by
  have he : (∑ k, (g.C k i * Pair.delta k j - Pair.delta k i * K k j)) = g.C i j - K i j := by
    simp [Pair.delta,Finset.sum_sub_distrib,mul_ite,ite_mul,g.symmetric j i]
  have ha (k : I) : g.C k i * Pair.delta k j - Pair.delta k i * K k j =
      (v-1) * (g.w k * g.C i k * K k j) +
      ((∑ u, g.J k u * g.C u i) * K k j - g.C k i * ∑ u, g.J k u * K u j) := by
    rw [← hK k j,← g.free k i,g.symmetric i k]
    ring
  have hsym : (∑ k, (∑ u, g.J k u * g.C u i) * K k j) =
      ∑ k, g.C k i * ∑ u, g.J k u * K u j := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
    rw [g.sym u k]; ring
  rw [← he]
  simp only [ha,Finset.sum_add_distrib,Finset.sum_sub_distrib,hsym,sub_self,add_zero,comp,Finset.mul_sum]

theorem resolvent_order (hv : 1 ≤ v) (hK : Pair.Resolvent g.J (fun i => v*g.w i) K)
    (i j : I) : 0 ≤ K i j ∧ K i j ≤ g.C i j := by
  have h := hK.nonneg g.bonds (fun k => mul_pos (by linarith) (g.volume k))
  refine ⟨h i j,sub_nonneg.mp ?_⟩
  rw [resolvent_diff hK]
  exact mul_nonneg (sub_nonneg.mpr hv) (Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (g.volume k).le (g.free_nonneg i k)) (h k j))

theorem resolvent_bound (hv : 1 ≤ v) (hK : Pair.Resolvent g.J (fun i => v*g.w i) K)
    (hs : ∀ i, square g.w (g.C i) ≤ S) (i j : I) :
    |g.C i j - K i j| ≤ (v-1)*S := by
  rw [abs_of_nonneg (sub_nonneg.mpr (resolvent_order hv hK i j).2),resolvent_diff hK]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (comp_le (fun k => (g.volume k).le) g.symmetric hs i j)) (sub_nonneg.mpr hv)
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (resolvent_order hv hK k j).2 (mul_nonneg (g.volume k).le (g.free_nonneg i k))

/-- Section 13, (sc:pair). The last hypothesis is the sup conclusion of
the high-mass reference bootstrap against its own free pair. -/
theorem Endpoint.true_pair {r₀ : I → ℝ} {A h B M R : ℝ} (e : g.Endpoint r₀ A h B M R)
    (hv : 1 ≤ v) (hK : Pair.Resolvent g.J (fun i => v*g.w i) K)
    (hs : ∀ i, square g.w (g.C i) ≤ S)
    (high : ∀ i j, |g.refPair r₀ i j - K i j| ≤ 1) :
    g.Close (M^2 + A * (B + A * (B * R)) + (1 + (v-1)*S)) := by
  refine e.close fun i j => ?_
  rw [← sub_add_sub_cancel _ (K i j) _]
  exact (abs_add_le _ _).trans (add_le_add (high i j)
    ((abs_sub_comm _ _).le.trans (resolvent_bound hv hK hs i j)))

end Model

end Ordered.TruePair
end
