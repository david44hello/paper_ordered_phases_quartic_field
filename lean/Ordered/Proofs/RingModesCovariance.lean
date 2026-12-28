-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.RingModesRealization
public import Ordered.Proofs.RingModesPeriodic

/-!
# Periodic cutoff covariances
The inverse multipliers
of the Gaussian probability law give exactly Longitude.Meridian.gridCov.
-/

@[expose] public section
noncomputable section
namespace Ordered.RingModes

open Charts Charts.Latitude Longitude Real Finset Thermal MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

variable {m : ℕ} [NeZero m]

theorem phase_diff (k i j : ZMod m) :
    (phase k (i-j)).re = cos (k.valMinAbs * (i.val * (2*π/m) - j.val * (2*π/m))) := by
  have he : ((k.valMinAbs * ((i.val:ℤ) - j.val) : ℤ) : ZMod m) = k*(i-j) := by simp
  rw [phase,← he,ZMod.stdAddChar_coe,← Complex.exp_ofReal_mul_I_re]
  push_cast
  congr 2
  ring

omit [NeZero m] in
theorem low_neg (l : ℕ) (k : ZMod m) :
    (-k).valMinAbs ∈ low l ↔ k.valMinAbs ∈ low l := by
  rw [mem_low,mem_low,ZMod.abs_valMinAbs_eq_abs_valMinAbs.mpr (Or.inr rfl : -k = k ∨ -k = -k)]

theorem low_filter (a : ℝ → ℝ) (l : ℕ) (i j : ZMod m) :
    (∑ k : ZMod m, (if k.valMinAbs ∈ low l then a (q k) else 0) * (cas k i * cas k j)) =
      ∑ k ∈ low l, if k ∈ basic m then
        cos (k * (i.val * (2*π/m) - j.val * (2*π/m))) * a (wave m k) else 0 := by
  let u := fun k : ZMod m => if k.valMinAbs ∈ low l then a (q k) else 0
  have he (k : ZMod m) : u (-k) = u k := by
    unfold u
    simp only [q_neg]
    by_cases h : k.valMinAbs ∈ low l
    · rw [ite_eq_left h, ite_eq_left ((low_neg l k).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt (low_neg l k).mp h)]
  rw [cas_filter u he]
  let f := fun k : ℤ =>
    cos (k * (i.val * (2*π/m) - j.val * (2*π/m))) * a (wave m k)
  calc
    _ = ∑ k : ZMod m, if k.valMinAbs ∈ low l then f k.valMinAbs else 0 := by
      refine sum_congr rfl fun k _ => ?_
      rw [phase_diff]
      simp [u, q, f, mul_comm]
    _ = ∑ k ∈ basic m, if k ∈ low l then f k else 0 :=
      basic_sum (m := m) (fun k => if k ∈ low l then f k else 0)
    _ = _ := by rw [← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,inter_comm]

namespace Model

variable {n N : ℕ} {R b : ℝ} (P : Model n R b) (g : Grid b R)
  [NeZero N]

def masked (l : ℕ) (z : Point g n N) (p : Index n g.m × ZMod N) :=
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  if p.1.1.valMinAbs ∈ low l then (P.modes g N).v p z else 0

def jointValue (p : Index n g.m × ZMod N) :=
  P.freq g p.1 ^ 2 + Time.rate g.e p.2

def cov (l : ℕ) (x y : Point g n N) :=
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  ∑ p, P.masked g l x p * P.masked g l y p / P.jointValue g p

theorem projections (l : ℕ) {J : Type} [Fintype J] (z : J → Point g n N) (a : J → ℝ) :
    ∃ v : ℝ≥0, (v : ℝ) = ∑ i, ∑ j, a i * a j * P.cov g l (z i) (z j) ∧
      HasLaw (fun X => ∑ j, a j * P.truncated g l (z j) X) (gaussianReal 0 v) (P.law g N) := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  exact (P.modes g N).linear_forms (fun j => P.masked g l (z j)) a

def loopCoeff (N : ℕ) (t ω : ℝ) :=
  loop (eta g.e ω) (amplitude g.e ω) (N * g.e) |t|

theorem time_sum (hN : 2 ≤ N) (l : ℕ) (x y : Point g n N) (α : Index n g.m) :
    ∑ r : ZMod N, P.masked g l x (α,r) * P.masked g l y (α,r) / P.jointValue g (α,r) =
      if α.1.valMinAbs ∈ low l then
        loopCoeff g N (x.1.val * g.e - y.1.val * g.e) (P.freq g α) *
          P.mode g α x.2 * P.mode g α y.2 else 0 := by
  by_cases h : α.1.valMinAbs ∈ low l
  · rw [ite_eq_left h, loopCoeff, abs_sub_comm, ← Time.loop_sum g.he (P.freq_pos g α) hN x.1 y.1,
      Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun r _ => ?_
    simp only [masked,ite_eq_left h,jointValue]
    change (Time.v g.e r x.1 * P.mode g α x.2) *
      (Time.v g.e r y.1 * P.mode g α y.2) / _ = _
    ring
  · simp [masked,h]

theorem cov_grid (hN : 2 ≤ N) (l : ℕ) (x y : Point g n N) :
    P.cov g l x y =
      P.M.gridCov g (N*g.e) l (x.1.val*g.e-y.1.val*g.e)
        (x.2.2.val * (2*π/g.m) - y.2.2.val * (2*π/g.m))
        (P.data.x x.2.1) (P.data.x y.2.1) := by
  let _ : NeZero g.m := ⟨g.hm.ne'⟩
  let i := x.2.1
  let j := y.2.1
  let s := ZMod.finEquiv g.m x.2.2
  let t := ZMod.finEquiv g.m y.2.2
  let a := loopCoeff g N (x.1.val * g.e - y.1.val * g.e)
  change (∑ p : Index n g.m × ZMod N, P.masked g l x p * P.masked g l y p / P.jointValue g p) = _
  rw [Fintype.sum_prod_type]
  simp_rw [P.time_sum g hN l x y]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k : ZMod g.m, (if k.valMinAbs ∈ low l then
        entry P.pos P.rings a i j (q k) else 0) * (cas k s * cas k t) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k.valMinAbs ∈ low l
      · simp only [h,ite_true,entry,Meridian.entry,Finset.sum_mul]
        refine sum_congr rfl fun r _ => ?_
        rw [real_inner_comm (probe R j)]
        change a (P.freq g (k,r)) *
          (⟪probe R i,P.M.vec (q k) r⟫ * cas k s) *
          (⟪probe R j,P.M.vec (q k) r⟫ * cas k t) =
          a (P.freq g (k,r)) * ⟪probe R i,P.M.vec (q k) r⟫ *
            ⟪probe R j,P.M.vec (q k) r⟫ * _
        ring
      · simp [h]
    _ = _ := by
      rw [low_filter]
      dsimp only [s,t]
      rw [fin_val,fin_val]
      rfl

end Model

end Ordered.RingModes
