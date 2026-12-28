-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Pressure
public import Ordered.Proofs.WeakSlabs

/-! The retained slabs, including the unused parts of the two outer
intervals, in the time coordinate of the paired transfer. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Ordered.SlabTimes
open Pressure WeakSlabs

variable {R : ℝ} {n : ℕ}

def start (R : ℝ) {n : ℕ} (i : Fin (n+1)) :=
  cylinderTime R (sphereRadius R n i * Real.exp (-(angle n / 32)))

def stop (R : ℝ) {n : ℕ} (i : Fin (n+1)) :=
  cylinderTime R (sphereRadius R n i * Real.exp (angle n / 32))

theorem inside (hR : 0 < R) (hn : 0 < n) (i : Fin (n+1)) :
    leftCut R < start R i ∧ start R i < stop R i ∧ stop R i < rightCut R := by
  have ha := angle_bounds hn
  have hl : 63/64 ≤ Real.exp (-(angle n/32)) := by
    linarith [ha.2,Real.add_one_le_exp (-(angle n/32))]
  have hu : Real.exp (angle n/32) ≤ 64/63 := by
    rw [Real.exp_neg] at hl
    exact ((le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp hl).trans (by norm_num)
  obtain ⟨lo,hi⟩ := sphere_bounds hR hn (Nat.le_of_lt_succ i.isLt)
  have hp : 0 < sphereRadius R n i := by linarith
  have h₁ : 19/10 < sphereRadius R n i * Real.exp (-(angle n/32)) / R := by
    rw [lt_div_iff₀ hR]
    nlinarith [mul_le_mul lo hl (by norm_num) hp.le]
  have h₂ : sphereRadius R n i * Real.exp (angle n/32) / R < 31/10 := by
    rw [div_lt_iff₀ hR]
    nlinarith [mul_le_mul hi hu (Real.exp_pos _).le (by positivity)]
  have h₃ : sphereRadius R n i * Real.exp (-(angle n/32)) / R <
      sphereRadius R n i * Real.exp (angle n/32) / R :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (by linarith [ha.1])) hp) hR
  exact ⟨mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) h₁) hR,
    mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) h₃) hR,
    mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) h₂) hR⟩

theorem cuts (hR : 0 < R) : 0 < leftCut R ∧ rightCut R < halfTime R := by
  obtain ⟨h₁,_,h₂⟩ := collar_lengths hR
  constructor <;> linarith [halfTime_pos hR]

theorem retained (hR : 0 < R) (hn : 0 < n) (i : Fin (n+1)) :
    0 ≤ start R i ∧ start R i < stop R i ∧ stop R i ≤ halfTime R :=
  let h := inside hR hn i
  ⟨(cuts hR).1.le.trans h.1.le,h.2.1,h.2.2.le.trans (cuts hR).2.le⟩

theorem gap_size (hR : 0 < R) (i : Fin n) :
    R * angle n / 2 ≤ start R i.succ - stop R i.castSucc := by
  unfold start stop cylinderTime
  rw [← mul_sub, Real.log_div (by unfold sphereRadius; positivity) hR.ne',
    Real.log_div (by unfold sphereRadius; positivity) hR.ne', sub_sub_sub_cancel_right]
  exact physical_gap hR n i.val

theorem gap (hR : 0 < R) (hn : 0 < n) (i : Fin n) :
    0 ≤ stop R i.castSucc ∧ stop R i.castSucc < start R i.succ ∧
      start R i.succ ≤ halfTime R := by
  have hl := retained hR hn i.castSucc
  have hr := retained hR hn i.succ
  exact ⟨hl.1.trans hl.2.1.le, sub_pos.mp
    ((half_pos (mul_pos hR (angle_bounds hn).1)).trans_le (gap_size hR i)),
    hr.2.1.le.trans hr.2.2⟩

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {D : Traces} (P : Annulus G R D)

def before (n : ℕ) :=
  (P.pair (leftCut R) (start R (0 : Fin (n+1)))).adjoint P.initial
def after (n : ℕ) := P.pair (stop R (Fin.last n)) (rightCut R) P.terminal

theorem outer (hR : 0 < R) (hn : 0 < n) :
    ‖before P n‖ ≤ 1 ∧ ‖after P n‖ ≤ 1 := by
  have l := inside hR hn (0 : Fin (n+1))
  have r := inside hR hn (Fin.last n)
  have hl := P.pair_bound hR (cuts hR).1.le l.1.le
    (l.2.1.le.trans (l.2.2.le.trans (cuts hR).2.le))
  have hr := P.pair_bound hR ((cuts hR).1.le.trans (r.1.le.trans r.2.1.le))
    r.2.2.le (cuts hR).2.le
  obtain ⟨hf,hg⟩ := P.endpoint_bounds hR
  constructor
  · unfold before
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans hf
  · unfold after
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hg)

/-- The collar adjustment leaves the full paired mass unchanged. -/
theorem outer_sew (hR : 0 < R) (hn : 0 < n) :
    ⟪before P n, P.pair (start R (0 : Fin (n+1))) (stop R (Fin.last n)) (after P n)⟫_ℂ =
      (D.mass R : ℂ) := by
  have l := inside hR hn (0 : Fin (n+1))
  have r := inside hR hn (Fin.last n)
  have hm : start R (0 : Fin (n+1)) ≤ stop R (Fin.last n) := by
    refine le_trans l.2.1.le ?_
    apply mul_le_mul_of_nonneg_left _ hR.le
    exact Real.log_le_log (by unfold sphereRadius; positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (radius_mono hR n (Nat.zero_le n)) (Real.exp_pos _).le) hR.le)
  rw [before,after,ContinuousLinearMap.adjoint_inner_left]
  change ⟪P.initial, (P.pair (leftCut R) (start R (0 : Fin (n+1))) *
    P.pair (start R (0 : Fin (n+1))) (stop R (Fin.last n)) *
    P.pair (stop R (Fin.last n)) (rightCut R)) P.terminal⟫_ℂ = _
  rw [P.pair_split (cuts hR).1.le l.1.le hm (r.2.2.le.trans (cuts hR).2.le),
    P.pair_split (cuts hR).1.le (l.1.le.trans hm) r.2.2.le (cuts hR).2.le,
    P.sewn_mass]

end Ordered.SlabTimes
end
