-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileRingFrozen
public import Ordered.Proofs.ThermalProfile

/-! The local prescription only samples the closed period. A continuous
extension with the same bounds suffices. We match the physical residual
mass at every site and take the joint time and longitude limit. -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace Ordered.Profile.Annular
open Pressure Thermal RingModes
open Longitude hiding profile

variable {R lam mu : ℝ} {B : Budget} {n : ℕ} {D : Traces}

/-- The half period has m steps, the full period has 2m. -/
def half (hr : 0 < R) (i : ℕ) : Grid (halfTime R) R where
  m := i+2
  N := i+2
  e := halfTime R / ((i:ℝ)+2)
  hm := by omega
  hN := by omega
  he := by have := halfTime_pos hr; positivity
  period := by push_cast; field_simp
  aspect := by
    have h : log 5 ≤ 2*π := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),Real.pi_gt_three]
    unfold halfTime
    push_cast
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hr.le) (by positivity)

def full (hr : 0 < R) (i : ℕ) := Model.twice (half hr i)

theorem fine (hr : 0 < R) : Tendsto (fun i => (half hr i).m) atTop atTop :=
  tendsto_atTop_mono (fun i => show i ≤ i+2 by omega) tendsto_id

theorem fine_full (hr : 0 < R) : Tendsto (fun i => (full hr i).m) atTop atTop := fine hr

theorem steps (hr : 0 < R) (i : ℕ) : 2 ≤ (half hr i).N := by change 2 ≤ i+2; omega
theorem steps_full (hr : 0 < R) (i : ℕ) : 2 ≤ (full hr i).N :=
  (steps hr i).trans (Nat.le_mul_of_pos_left _ two_pos)

def clipped (R t : ℝ) := max 1 (min 5 (profile R t))
theorem clipped_range (R t : ℝ) : clipped R t ∈ Icc (1:ℝ) 5 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clipped_eq (hr : 0 < R) (t : ℝ) (ht : t ∈ Icc 0 (Collars.period R)) :
    clipped R t = profile R t := by
  have h := profile_mem hr ht
  rw [clipped,min_eq_right h.2,max_eq_right h.1]

variable (K : Kernel R B) (hn : 2 ≤ n) (hl : 0 < lam) (mu : ℝ)

def d (lam mu : ℝ) := Profile.mass R lam mu K.K.BR1 K.K.JR1

theorem continuous_d {p : ℝ → ℝ} (hp : Continuous p) (h : ∀ t, 0 < p t) :
    Continuous (fun t => d K lam mu (p t)) := by
  have hh := hp.log (fun t => (h t).ne')
  unfold d Profile.mass Curvature.cylinderResidualMass
  fun_prop

def variableMass : Temporal where
  a := {
    k t := lam*clipped R t
    cont := continuous_const.mul (continuous_const.max (continuous_const.min (continuous_profile R)))
    nonneg t := mul_nonneg hl.le (zero_le_one.trans (clipped_range R t).1)
    cap := lam*5
    upper t := mul_le_mul_of_nonneg_left (clipped_range R t).2 hl.le }
  lo := lam
  positive := hl
  lower t := le_mul_of_one_le_right hl.le (clipped_range R t).1
  d t := d K lam mu (clipped R t)
  cont := continuous_d K mu (continuous_const.max (continuous_const.min (continuous_profile R)))
    (fun t => zero_lt_one.trans_le (clipped_range R t).1)
  D := residualBound lam mu B.fp
  residual t := residual K (clipped_range R t)

def model : Model n R (Collars.period R) :=
  (profileModel K hn hl mu (x := 1) (by norm_num)).subperiod
    (Collars.period_pos (zero_lt_one.trans_le K.K.hR))

def graph (i : ℕ) :=
  let P := model K hn hl mu
  P.physical (full P.pos i) hl (d K lam mu)

def varying :=
  let P := model K hn hl mu
  (P.changing (variableMass K hl mu) false (fine_full P.pos) (steps_full P.pos)).law

def trace :=
  let P := model K hn hl mu
  circleZ P.M.band (Collars.period R) (varying K hn hl mu)

theorem reflected_limit (hc : GaussianSites.DegreeFour) :
    Tendsto (fun i => (model K hn hl mu).freePart +
      (graph K hn hl mu i).logIntegral (profile R)) atTop (𝓝 (log (trace K hn hl mu))) := by
  let P := model K hn hl mu
  let V := variableMass K hl mu
  have hv := P.varying_loop V false (fine_full P.pos) (steps_full P.pos) hc
  have hw : 0 < (varying K hn hl mu).weight := hv.positive.2
  rw [trace,circleZ,log_mul (freeProduct_pos _ P.period).ne' hw.ne']
  refine (hv.tendsto_log.const_add P.freePart).congr fun i => congrArg (P.freePart + ·) ?_
  exact (P.log_grid hl (d K lam mu) (profile R) (fine_full P.pos) (steps_full P.pos) V
    (fun t ht => congrArg (lam * ·) (clipped_eq P.pos t ht))
    (fun t ht => congrArg (d K lam mu) (clipped_eq P.pos t ht)) i).symm

end Ordered.Profile.Annular
end
