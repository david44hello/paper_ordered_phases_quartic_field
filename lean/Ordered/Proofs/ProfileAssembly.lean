-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileTorus
public import Ordered.Proofs.ProfileCut
public import Ordered.Proofs.ProfileDiagonal

/-!
# Physical data for the two chart comparisons

Keep the physical mesh data and use stochastic comparison to transport pressure.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

variable {R H lam mu b x : ℝ} {L : Lattices lam mu} {hH : 0 < H}

/-- All constants here are chosen before the radius and the ring count.
The bounds on the cut moment and number of sites are allowed to depend
on the fixed radius and are specified separately below. -/
structure Budget where
  grid : ℝ
  fp : ℝ
  fourth : ℝ
  triangle : ℝ
  perBox : ℝ
  boxes : ℝ
  nonneg : 0 ≤ perBox

namespace Budget

variable (B : Budget)

def coef (lam mu : ℝ) :=
  max (max (32:ℝ) (32*B.grid)) (max (curvatureBudget lam mu B.fp B.fourth B.triangle)
    (B.perBox * B.boxes))

theorem large : 32 ≤ B.coef lam mu := (le_max_left _ _).trans (le_max_left _ _)
theorem pos : 0 ≤ B.coef lam mu := le_trans (by norm_num : (0:ℝ) ≤ 32) B.large
theorem grid_le : 32*B.grid ≤ B.coef lam mu := (le_max_right _ _).trans (le_max_left _ _)
theorem scalar_le :
    curvatureBudget lam mu B.fp B.fourth B.triangle ≤ B.coef lam mu :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem buffer_le : B.perBox * B.boxes ≤ B.coef lam mu :=
  (le_max_right _ _).trans (le_max_right _ _)

end Budget

/-- The physical curvature data at one radius. -/
structure Kernel (R : ℝ) (B : Budget) where
  F : LocalRows
  G : LocalRows
  K : CylinderCurvatureKernelBounds F G R
  fp : K.cfp ≤ B.fp
  fourth : K.cFourth ≤ B.fourth
  triangle : K.cTri ≤ B.triangle

variable {B : Budget} {a : ℕ → ℝ}

theorem Kernel.control (J : Kernel R B) (L : Lattices lam mu) :
    Collars.Curvature L.flat R (B.coef lam mu) (chartShift L J.K) :=
  curvature L J.K J.fp J.fourth J.triangle B.scalar_le

namespace Torus

attribute [local instance] nz

variable {D : Dilation H 1} (T : Torus D)

/-- The auxiliary tori use precisely the same local lattice convention
as used by Lattices.flat, on the same mesh. -/
def auxiliary (hr : 0 < R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5)
    (hl : 0 < lam) (mu : ℝ) (v test : Bool) : Law :=
  let q := fun i => if test then T.profile R hb x v (T.label i) else 1
  { n := D.n
    G := D.big
    probability := T.prob
    rows := fun _ => Torus.ref D
    k := fun i => lam * q i
    b := fun i => dFlat lam mu (q i)/2
    pos := by
      intro i
      apply mul_pos hl
      cases test
      · exact one_pos
      · exact (show (0:ℝ) < 1/5 by norm_num).trans_le (radial_mem hr hb hx v _).1 }

theorem auxiliary_log (hr : 0 < R) (hb : 0 < b) (hx : x ∈ Icc (1:ℝ) 5)
    (hl : 0 < lam) (cut : T.Cuts lam mu) (v : Bool) :
    (T.auxiliary hr hb hx hl mu v true).localLog - (T.auxiliary hr hb hx hl mu v false).localLog =
    (T.makeTest hr hb hx cut v).logRatio := rfl

end Torus

/-- At a fixed mesh index, the patch and both auxiliary configurations
are generated from a single x and a single ramp. -/
def BufferInput (B : Budget) (P : Cubes L hH) (hr : 0 < R) (hb : 0 < b)
    (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) (C : ℕ → Cartesian R lam mu) (V M D : ℝ) :=
  ∀ᶠ i in atTop, Nonempty (Separation ((C i).law (ramp R hb) (ha i))
    ((P.T i).auxiliary hr hb (ha i) P.hl mu false) ((P.T i).auxiliary hr hb (ha i) P.hl mu true)
    (P.T i).ε V M D R B.perBox B.boxes)

theorem buffers {V M D : ℝ} {P : Cubes L hH} {hr : 0 < R} {hb : 0 < b}
    {ha : ∀ i, a i ∈ Icc (1:ℝ) 5} {C : ℕ → Cartesian R lam mu} (hm : 0 ≤ M)
    (hg : BufferInput B P hr hb ha C V M D) :
    ∀ᶠ i in atTop, (P.W hr hb ha i).Buffers V (eighth M D) (B.coef lam mu * R^2)
      ((C i).change (ramp R hb) (ha i)) := by
  have hs : Tendsto (fun i => 1 - V*eighth M D*(P.T i).ε) atTop (𝓝 1) := by
    simpa using (P.step.const_mul (V*eighth M D)).const_sub 1
  filter_upwards [P.step.eventually (gt_mem_nhds zero_lt_one),
    hs.eventually (lt_mem_nhds zero_lt_one),hg] with i hi hj hg'
  obtain ⟨Z⟩ := hg'
  have h := Z.glue (c := B.coef lam mu) ⟨(P.T i).positive,hi.le,hm,hj⟩ B.nonneg B.buffer_le
  rw [(P.T i).auxiliary_log hr hb (ha i) P.hl (P.cuts i) false,
    (P.T i).auxiliary_log hr hb (ha i) P.hl (P.cuts i) true] at h
  exact ⟨h⟩

/-- Selected cylinder grids and physical coordinate changes. -/
structure Grids (B : Budget) (R lam : ℝ) {b : ℝ} (hb : 0 < b) (a : ℕ → ℝ) where
  P : ℕ → Ring R lam
  Q : ∀ i, (P i).Conformal
  d : ℕ → ℝ
  c : ℕ → ℝ
  bound : ∀ i, c i ≤ B.grid
  inputs : ∀ i, (P i).Data (ramp R hb) (a i) (d i) (c i)

namespace Grids

variable {hb : 0 < b} (Z : Grids B R lam hb a)

def sample (mu : ℝ) (i : ℕ) : Sample R (B.coef lam mu) :=
  Ring.sample (Z.inputs i)
    ((mul_le_mul_of_nonneg_left (Z.bound i) (by norm_num : (0:ℝ) ≤ 32)).trans B.grid_le)

def KLaw (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) (i : ℕ) (v : Bool) :=
  (Z.Q i).physical (valid_test (ramp R hb) (Z.P i).hR (ha i) v)

theorem contrast_eq (mu : ℝ) (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) (i : ℕ) :
    (Z.sample mu i).masked - (Z.sample mu i).physical =
      (Z.KLaw ha i true).localLog - (Z.KLaw ha i false).localLog := by
  have h₁ := (Z.Q i).total_eq (valid_test (ramp R hb) (Z.P i).hR (ha i) true)
  have h₀ := (Z.Q i).total_eq (valid_test (ramp R hb) (Z.P i).hR (ha i) false)
  change (Z.P i).total (test (ramp R hb) (a i) true) -
    (Z.P i).total (test (ramp R hb) (a i) false) = _
  rw [h₁,h₀,add_sub_add_left_eq_sub]
  rfl

end Grids

/-- Cartesian family and limits required for the chosen ring diagonal.
The physical meshes must include the two-vertex exterior residual of
Cartesian.exterior_shift. The scalar convergence tests each of the four
stable row combinations with one symmetric cutoff. -/
structure Matching (J : Kernel R B) (L : Lattices lam mu)
    {hb : 0 < b} (Z : Grids B R lam hb a) (ha : ∀ i, a i ∈ Icc (1:ℝ) 5)
    (x : ℝ) (P : Cubes L hH) where
  C : ℕ → Cartesian R lam mu
  scale : ∀ v, Law.Matched (fun i => Z.KLaw ha i v)
    (fun i => (C i).law (ramp R hb) (ha i) v)
  rows : Tendsto (fun i => ((Z.KLaw ha i true).shift - (Z.KLaw ha i false).shift) -
      (((C i).law (ramp R hb) (ha i) true).shift - ((C i).law (ramp R hb) (ha i) false).shift))
    atTop (𝓝 (∫ t in Ioc 0 (period R), (ramp R hb).curved (chartShift L J.K) x t))
  V : ℝ
  M : ℝ
  D : ℝ
  moment : 0 ≤ M
  separation : BufferInput B P (zero_lt_one.trans_le J.K.hR) hb ha C V M D

namespace Matching

variable {J : Kernel R B} {hb : 0 < b} {Z : Grids B R lam hb a}
  {ha : ∀ i, a i ∈ Icc (1:ℝ) 5} {P : Cubes L hH} (Y : Matching J L Z ha x P)

theorem transport (T₀ : ScaleEvolution.Calculus) (hx : x ∈ Icc (1:ℝ) 5) :
    Tendsto (fun i => (Z.sample mu i).masked - (Z.sample mu i).physical -
      (Y.C i).change (ramp R hb) (ha i)) atTop
      (𝓝 (∫ t in Ioc 0 (period R), (ramp R hb).curved (chartShift L J.K) x t)) := by
  refine (Law.transport T₀ Y.scale Y.rows).congr fun i => ?_
  rw [Z.contrast_eq mu ha i]
  rfl

end Matching
end Ordered.Profile
