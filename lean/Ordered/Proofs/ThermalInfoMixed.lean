-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalInfoStrip
public import Ordered.Proofs.ThermalInfoComparison

/-! The two directional derivatives of the log strip integral.
The mixed derivative is a covariance at the facing rows. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

namespace Strip
open Real ProbabilityTheory

variable {I : Type} [Fintype I] (D : Action I) (m : ℕ)
  (x y dx dy : Slice I)

omit [Fintype I] in
theorem move_zero (x dx : Slice I) : move x dx 0 = x := by ext; simp [move]

theorem moment_left :
    Integrable (fun u : Path I m => tilt D x y u * left D dx u) volume := by
  have h := ((vary_left (m := m) D x y dx).derivative (left_meas _ _)
    (fun t => tilt_int D (move x dx t) y) 0).1
  rwa [move_zero] at h

theorem mem_of_int {f : Path I m → ℝ} (hf : Measurable f)
    (hi : Integrable (fun u => tilt D x y u * f u ^ 2) volume) :
    MemLp f 2 (D.bridge (m+1) (x,y)) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable,D.bridge_apply,
    integrable_withDensity_iff_integrable_smul' (D.fiber_meas _ _)
      (ae_of_all _ fun u => by rw [conditional]; exact ENNReal.ofReal_lt_top)]
  refine (hi.div_const (mass D m x y)).congr (ae_of_all _ fun u => ?_)
  simp only [conditional,ENNReal.toReal_ofReal (div_pos (tilt_pos _ _ _ _) (mass_pos _ _ _ _)).le,
    smul_eq_mul,div_mul_eq_mul_div]

theorem mem_left : MemLp (left D dx) 2 (D.bridge (m+1) (x,y)) := by
  apply mem_of_int D m x y (left_meas _ _)
  have h := (vary_left (m := m) D x y dx).second (left_meas _ _)
    (fun t => tilt_int D (move x dx t) y) 0
  rwa [move_zero] at h

theorem mem_right : MemLp (right D dy) 2 (D.bridge (m+1) (x,y)) := by
  apply mem_of_int D m x y (right_meas _ _)
  have h := (vary_right (m := m) D x y dy).second (right_meas _ _)
    (fun t => tilt_int D x (move y dy t)) 0
  rwa [move_zero] at h

theorem first_deriv (s : ℝ) :
    HasDerivAt (fun t => log (mass D m (move x dx t) y))
      (∫ u, left D dx u ∂D.bridge (m+1) (move x dx s,y)) s := by
  rw [mean]
  exact ((vary_left (m := m) D x y dx).derivative (left_meas _ _)
    (fun t => tilt_int D (move x dx t) y) s).2.log (mass_pos D m _ _).ne'

theorem mixed_deriv (s : ℝ) :
    HasDerivAt (fun t => ∫ u, left D dx u ∂D.bridge (m+1) (x,move y dy t))
      (covariance (left D dx) (right D dy) (D.bridge (m+1) (x,move y dy s))) s := by
  have h := vary_right (m := m) D x y dy
  have hd := (h.derivative (right_meas D dy) (fun t => tilt_int D x (move y dy t)) s).2
  have hn := ((h.mul (left D dx)).derivative (right_meas D dy)
    (fun t => moment_left D m x (move y dy t) dx) s).2
  have hz : (∫ u : Path I m, tilt D x (move y dy s) u) ≠ 0 := (mass_pos D m _ _).ne'
  rw [covariance_eq_sub (mem_left D m x _ dx) (mem_right D m x _ dy)]
  simp_rw [mean,mass,Pi.mul_apply]
  convert hn.div hd hz using 1
  simp only [← mul_assoc]
  field_simp

def firstRow (i : I) (u : Path I m) := u 0 i
def lastRow (j : I) (u : Path I m) := u (Fin.last m) j

theorem first_mem (i : I) : MemLp (firstRow m i) 2 (D.bridge (m+1) (x,y)) := by
  classical
  let d : Slice I := fun k => if k=i then D.ε / D.w i else 0
  have he : left (m := m) D d = firstRow m i := by
    funext u
    simp only [left,field,d,firstRow,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    field_simp [D.step.ne',(D.vol i).ne']
  rw [← he]
  exact mem_left D m x y d

theorem last_mem (i : I) : MemLp (lastRow m i) 2 (D.bridge (m+1) (x,y)) := by
  classical
  let d : Slice I := fun k => if k=i then D.ε / D.w i else 0
  have he : right (m := m) D d = lastRow m i := by
    funext u
    simp only [right,field,d,lastRow,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    field_simp [D.step.ne',(D.vol i).ne']
  rw [← he]
  exact mem_right D m x y d

def connected (i j : I) :=
  covariance (firstRow m i) (lastRow m j) (D.bridge (m+1) (x,y))

def zeroPair (i j : I) :=
  ∫ u, firstRow m i u * lastRow m j u ∂D.bridge (m+1) (0,0)

/-- The DSS covariance domination input for arbitrary real boundary
fields. The zero-field measure still contains both boundary bond squares. -/
def DSS : Prop := ∀ x y i j, connected D m x y i j ≤ zeroPair D m i j

theorem expansion :
    covariance (left D dx) (right D dy) (D.bridge (m+1) (x,y)) =
      ∑ i, ∑ j, (D.w i / D.ε * dx i) * ((D.w j / D.ε * dy j) * connected D m x y i j) := by
  let f := fun i => (D.w i / D.ε * dx i) • firstRow m i
  let g := fun j => (D.w j / D.ε * dy j) • lastRow m j
  have he : left (m := m) D dx = ∑ i, f i := by
    ext u
    simp [left,field,firstRow,f,Finset.sum_apply]
  have he' : right (m := m) D dy = ∑ j, g j := by
    ext u
    simp [right,field,lastRow,g,Finset.sum_apply]
  have hf (i) : MemLp (f i) 2 (D.bridge (m+1) (x,y)) := (first_mem D m x y i).const_smul _
  have hg (j) : MemLp (g j) 2 (D.bridge (m+1) (x,y)) := (last_mem D m x y j).const_smul _
  rw [he,he',covariance_sum_sum hf hg]
  simp only [f,g,covariance_smul_left,covariance_smul_right,connected]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end Strip
end Ordered.ThermalInfo
end
