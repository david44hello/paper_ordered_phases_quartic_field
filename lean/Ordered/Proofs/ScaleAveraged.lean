-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleRegular

/-! Section 15. The omitted part of the cubic increment, averaged over both vertices. The heat-weighted quartic energy and the row masses suffice. -/
@[expose] public section
noncomputable section
namespace Ordered.Scale.Graph.HeatBlocks

variable {I : Type} [Fintype I] {g : Graph I} {d : ℝ}

theorem averaged_increment (B : HeatBlocks g d) (n : ℕ) :
    pair g.w (fun i j => |B.Cpow 3 n i j| * |g.lam i - g.lam j|) ≤
      sliceBound d * (d + d*d) * radius n := by
  let r := radius n
  have hr : 0 < r := radius_pos n
  have hd := B.sizes.nonneg
  have hs : 0 ≤ sliceBound d := by unfold sliceBound; positivity
  have hh (x : ℝ) : |x| ≤ x^2/r + r := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hr]
    nlinarith [sq_nonneg (|x|-r), sq_abs x, mul_nonneg (abs_nonneg x) hr.le]
  have hm := pair_row_bound B.sizes.weight (B.row n)
  have hu : pair g.w (B.C₁ n) ≤ d * (d*r^2) :=
    hm.trans (mul_le_mul_of_nonneg_right B.sizes.volume (by positivity))
  let E := fun i j => B.C₁ n i j * (g.lam i - g.lam j)^2
  calc
    _ ≤ pair g.w (fun i j => sliceBound d / r^2 * (r⁻¹ * E i j + r * B.C₁ n i j)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (B.sizes.weight _) (B.sizes.weight _))
      have hc : |B.Cpow 3 n i j| ≤ sliceBound d / r^2 * B.C₁ n i j := B.high.cube n i j
      refine (mul_le_mul hc (hh _) (abs_nonneg _) ((abs_nonneg _).trans hc)).trans_eq ?_
      unfold E
      ring
    _ = sliceBound d / r^2 * (r⁻¹ * pair g.w E + r * pair g.w (B.C₁ n)) := by
      rw [pair_mul,pair_add,pair_mul,pair_mul]
    _ ≤ sliceBound d / r^2 * (r⁻¹ * (d*r^4) + r * (d * (d*r^2))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (B.diff n) (by positivity))
        (mul_le_mul_of_nonneg_left hu hr.le)) (by positivity)
    _ = _ := by change _ = _ * r; field_simp

theorem averaged_tail (B : HeatBlocks g d) (n : ℕ) :
    let cost := fun j => pair g.w (fun i k => |B.Cpow 3 (n+j) i k| * |g.lam i - g.lam k|)
    Summable cost ∧ (∑' j, cost j) ≤ sliceBound d * (d+d*d) * (2*radius n) := by
  intro cost
  have ha : HasSum (fun j => radius (n+j)) (2*radius n) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left (radius n)
    simpa only [radius,pow_add,show (1-(1:ℝ)/2)⁻¹ = 2 by norm_num,
      mul_comm (2:ℝ)] using h
  have hb := ha.mul_left (sliceBound d * (d+d*d))
  have hn (j : ℕ) : 0 ≤ cost j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (B.sizes.weight i) (B.sizes.weight k))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hu := fun j => B.averaged_increment (n+j)
  have hs : Summable cost := Summable.of_nonneg_of_le hn hu hb.summable
  exact ⟨hs,(hs.tsum_le_tsum hu hb.summable).trans_eq hb.tsum_eq⟩

/-- The finite part of the third power is the cube of a finite heat window. -/
theorem cube_split (B : HeatBlocks g d) (n : ℕ) (i j : I) :
    HasSum (fun k => B.Cpow 3 (n+k) i j)
      (g.C i j ^ 3 - prefixSum (fun l => B.C₁ l i j) n ^ 3) := by
  have h := powerSlice_sum (fun l => B.nonneg l i j) (B.sumC i j) (show 0 < 3 by decide)
  have hs (m : ℕ) : ∑ k ∈ Finset.range m, powerSlice 3 (fun l => B.C₁ l i j) k =
      prefixSum (fun l => B.C₁ l i j) m ^ 3 := by
    induction m with
    | zero => simp [prefixSum]
    | succ m ih => rw [Finset.sum_range_succ,ih,powerSlice]; ring
  have ht := (hasSum_nat_add_iff' (f := powerSlice 3 (fun l => B.C₁ l i j)) n).mpr h
  rw [hs] at ht
  simpa only [Cpow,add_comm n] using ht

/-- The error of the cut at a dyadic heat time in the mean absolute row. -/
theorem averaged_error (B : HeatBlocks g d) (n : ℕ) :
    pair g.w (fun i j => |(g.lam i - g.lam j) *
      (g.C i j ^ 3 - prefixSum (fun l => B.C₁ l i j) n ^ 3)|) ≤
      sliceBound d * (d+d*d) * (2*radius n) := by
  obtain ⟨hs,ht⟩ := B.averaged_tail n
  refine le_trans (le_of_eq ?_) ht
  have hp (i j : I) (k : ℕ) : 0 ≤ B.Cpow 3 (n+k) i j :=
    powerSlice_nonneg (fun l => B.nonneg l i j) 3 _
  have hsum : HasSum (fun k => pair g.w (fun i j => |B.Cpow 3 (n+k) i j| * |g.lam i - g.lam j|))
      (pair g.w (fun i j => |(g.lam i - g.lam j) *
        (g.C i j ^ 3 - prefixSum (fun l => B.C₁ l i j) n ^ 3)|)) := by
    apply hasSum_pair
    intro i j
    have h := B.cube_split n i j
    rw [abs_mul,abs_of_nonneg (h.nonneg (hp i j)),mul_comm]
    exact (h.mul_right _).congr_fun fun k => by rw [abs_of_nonneg (hp i j k)]
  exact hsum.tsum_eq.symm

end Ordered.Scale.Graph.HeatBlocks
end
