-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileRing
public import Ordered.Proofs.CollarsChart
public import Ordered.Proofs.CollarsDilation
public import Ordered.Proofs.ProfileLaw

/-!
# A common masked test and the fixed bare exterior

Sections 18 to 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

variable {R w lam mu x : ℝ}

/-- Change of parameter in the Cartesian chart, including points in
the unchanged buffers. -/
def ratio (U : Mask R w) (x t : ℝ) := U.patch x t / profile R t

theorem ratio_mem (U : Mask R w) (hR : 0 < R) (hx : x ∈ Icc (1:ℝ) 5)
    {t : ℝ} (ht : t ∈ Icc 0 (period R)) : ratio U x t ∈ ratios :=
  div_ratios (U.patch_mem hR hx ht) (profile_mem hR ht)

theorem buffered_ratio {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : gap R t ≤ b) :
    ratio (ramp R hb) x t = 1 := by
  rw [ratio,ramp_buffer R t hb ht,div_self (show 0 < profile R t from Real.exp_pos _).ne']

theorem ratio_cont (U : Mask R w) (x : ℝ) : Continuous (ratio U x) :=
  (U.continuous_patch x).div (continuous_profile R) (fun _ => (Real.exp_pos _).ne')

theorem ratio_parameter (U : Mask R w) (x y t : ℝ) :
    |ratio U x t - ratio U y t| ≤ |x-y| / profile R t := by
  have hp : 0 < profile R t := Real.exp_pos _
  rw [ratio,ratio,← sub_div,abs_div,abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [Mask.patch,Mask.patch,show profile R t + U.χ t * (x - profile R t) -
      (profile R t + U.χ t * (y - profile R t)) = U.χ t * (x-y) by ring,
    abs_mul, abs_of_nonneg (U.range t).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (U.range t).2

/-- The two exact annuli and their unchanged buffer sites form zone.
Other sites retain their bare interaction even though the common
two-vertex residual can change there. -/
structure Cartesian (R lam mu : ℝ) where
  n : ℕ
  G : Grid (Fin n)
  prob : IsProbabilityMeasure G.μ
  E : LocalRows
  zone : Finset (Fin n)
  time : Fin n → ℝ
  exterior : Fin n → ℝ
  beta : Fin n → ℝ
  ext_pos : ∀ i, 0 < exterior i
  ht : ∀ i ∈ zone, time i ∈ Icc 0 (period R)
  hR : 0 < R
  coupling : 0 < lam

namespace Cartesian

variable (C : Cartesian R lam mu) (U : Mask R w)

def parameter (x : ℝ) (v : Bool) (i : Fin C.n) :=
  if v then ratio U x (C.time i) else 1

def k (x : ℝ) (v : Bool) (i : Fin C.n) :=
  if i ∈ C.zone then lam*C.parameter U x v i else C.exterior i

def b (x : ℝ) (v : Bool) (i : Fin C.n) := dFlat lam mu (C.parameter U x v i)/2

def law (hx : x ∈ Icc (1:ℝ) 5) (v : Bool) : Law where
  n := C.n
  G := C.G
  probability := C.prob
  rows := regionalRows C.zone C.G.w C.G.C (fun _ => C.E)
  k := C.k U x v
  b := regionalBareParam C.zone C.G.w C.G.C (C.k U x v) (C.b U x v) C.beta
  pos := by
    intro i
    unfold k
    split
    next hi =>
      apply mul_pos C.coupling
      cases v
      · exact one_pos
      · exact (show (0:ℝ) < 1/5 by norm_num).trans_le
          (ratio_mem U C.hR hx (C.ht i hi)).1
    exact C.ext_pos i

def core : Finset (Fin C.n) := C.zone.filter (fun i => U.χ (C.time i) ≠ 0)

theorem off {i : Fin C.n} (hi : i ∉ C.core U) (x : ℝ) :
    C.k U x true i = C.k U x false i ∧
      (i ∈ C.zone → C.b U x true i = C.b U x false i) := by
  by_cases h : i ∈ C.zone
  · have hz : U.χ (C.time i) = 0 := by simpa [core,h] using hi
    have he : ratio U x (C.time i) = 1 := by
      rw [ratio,Mask.patch,hz,zero_mul,add_zero,
        div_self (show 0 < profile R (C.time i) from Real.exp_pos _).ne']
    simp [k,b,parameter,he]
  · simp [k,h]

theorem residual (hx : x ∈ Icc (1:ℝ) 5) (v : Bool) :
    (C.law U hx v).res = regionalResidual C.zone C.G.w C.G.C
      (fun _ => C.E) (C.k U x v) (C.b U x v) C.beta := by
  rw [Law.residual_eq]
  funext i
  exact graphResidual_regional_eq _ _ _ _ _ _ _ _

theorem exterior_shift (hx : x ∈ Icc (1:ℝ) 5) {i : Fin C.n} (hi : i ∉ C.zone) :
    (C.law U hx true).res i - (C.law U hx false).res i =
      -48 * C.k U x false i * ∑ j ∈ C.core U,
        C.G.w j * (C.k U x true j - C.k U x false j) * C.G.C i j^3 := by
  rw [C.residual U hx true, C.residual U hx false]
  exact regionalResidual_exterior_diff _ _ (Finset.filter_subset _ _) _ _ _ _ _ _ _ _
    (fun _ hj => (C.off U hj x).1) hi

/-- A site insertion includes the signed vacuum terms. -/
def site (D : Law) (i : Fin D.n) (z : ℝ) :=
  localVacuumDensity (D.rows i) (D.k i) -
    localInteractionDensity (D.rows i) (D.k i) (D.b i) z

theorem bare (hx : x ∈ Icc (1:ℝ) 5) {i : Fin C.n} (hi : i ∉ C.core U) (z : ℝ) :
    site (C.law U hx true) i z = site (C.law U hx false) i z := by
  have hc := C.off U hi x
  simp only [site,law,regionalBareParam,hc.1]
  by_cases h : i ∈ C.zone
  · simp [h,hc.2 h]
  · simp [h]

theorem inside (hx : x ∈ Icc (1:ℝ) 5) {i : Fin C.n} (hi : i ∈ C.zone) (v : Bool) (z : ℝ) :
    site (C.law U hx v) i z =
      let q := C.parameter U x v i
      localVacuumDensity C.E (lam*q) - localInteractionDensity C.E (lam*q) (dFlat lam mu q/2) z := by
  simp [law,site,regionalRows,regionalBareParam,k,b,hi]

/-- Subtracted log ratio used as chart in Collars.Comparison. -/
def change (hx : x ∈ Icc (1:ℝ) 5) :=
  (C.law U hx true).localLog - (C.law U hx false).localLog

theorem scalar_local (hx : x ∈ Icc (1:ℝ) 5) :
    (C.law U hx true).shift - (C.law U hx false).shift =
      ∑ i ∈ C.core U, C.G.w i *
        (scalarTransport C.E (graphRows C.G.w C.G.C i) (C.k U x true i) (C.b U x true i) -
         scalarTransport C.E (graphRows C.G.w C.G.C i) (C.k U x false i) (C.b U x false i)) := by
  unfold Law.shift Law.scalar law
  dsimp only
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ (C.core U)) (by
    intro i _ hi
    have he := C.off U hi x
    by_cases hz : i ∈ C.zone
    · simp [he.1,he.2 hz,regionalBareParam,hz]
    · simp [regionalRows,hz])]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hz := (Finset.mem_filter.mp hi).1
  simp [regionalRows,regionalBareParam,hz,mul_sub]

end Cartesian
end Ordered.Profile
