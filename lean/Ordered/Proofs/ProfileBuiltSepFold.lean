-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepModel
public import Ordered.Proofs.ProfileBuiltSepChange
public import Ordered.Proofs.ProfileBuiltSepTwo
public import Ordered.Proofs.ProfileBuiltSepTorus
public import Ordered.Proofs.LatitudeGeoZoneGrid

/-! The two copies of the annulus in the folded graph as two disjoint cubic charts, and the change of the profile as a product of one insertion on each copy. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Ordered.Surface Ordered.Surface.Split Curvature
open Collars (dFlat ratios)

section Time
variable (P : Charts.Physical)

/-- The time of a point on either copy is the time of the radial profile. -/
theorem sep_time (v : Bool) {r : ℝ} (hr : r ∈ Icc P.R (5*P.R)) :
    P.heightTime v r = arc P.R v (clock P.R r) := by
  have hR := P.radius_pos
  have h1 : 1 ≤ r/P.R := (one_le_div hR).mpr hr.1
  have h2 : r/P.R ≤ 5 := (div_le_iff₀ hR).mpr hr.2
  have hc : clock P.R r = P.R*Real.log (r/P.R) := by
    rw [clock,min_eq_right h2,max_eq_right h1]
  rw [hc]
  rfl

end Time

variable {P : Charts.Physical} {v : E} {a : Motion.Axes v} {n : ℕ} {c : ℝ}
  (Y : P.Folded a (factor P) n c) {D : Finset QuarticField.Site}

/-- The inner ends of both copies are not coupled across. -/
theorem sep_cross (hD : P.ZoneWindow n (1/4) D) (hn : QuarticField.mesh n ≤ 1/8) {i j : Y.I}
    (hi : Y.site i ∈ D) (h : Y.copy i ≠ Y.copy j) : Y.G.c i j = 0 := by
  rw [Y.cross i j h]
  refine ite_eq_right ?_
  rintro ⟨-,z,hz,hs⟩
  obtain ⟨h1,h2⟩ := (hD _).mp hi
  have h3 : |‖Charts.Physical.lattice n z‖ - ‖Charts.Physical.lattice n (Y.site i)‖| ≤
      2*QuarticField.mesh n := Bulk.radial_step hz n
  obtain ⟨h4,h5⟩ := abs_le.mp h3
  exact hs ⟨by linarith,by linarith⟩

theorem sep_bond {i j : Y.I} (h : i ≠ j) :
    PhysicalSpin.bond Y.G.w Y.G.matrix i j = Y.G.c i j := by
  have hw := Y.valid.pos i
  rw [PhysicalSpin.bond,ite_eq_right h,Charts.Mesh.matrix,ite_eq_right h,zero_sub,neg_div,mul_neg,
    neg_neg]
  exact mul_div_cancel₀ _ hw.ne'

section Charts
variable {k : ℕ} (e : Fin k ≃ Y.I)

/-- The conductances on the labels of the Cartesian law. -/
def sepJ : Fin k → Fin k → ℝ := sepBond fun i j => Y.G.c (e i) (e j)

theorem sepJ_eq (i j : Fin k) :
    sepJ Y e i j = PhysicalSpin.bond Y.G.w Y.G.matrix (e i) (e j) := by
  unfold sepJ sepBond
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl,PhysicalSpin.bond,ite_eq_left rfl]
  · rw [ite_eq_right h,sep_bond Y (e.injective.ne h)]

def sepGrid (t : Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix)) : Bulk.Grid n D (sepJ Y e) where
  node z := e.symm (t.node z)
  inj := fun x hx y hy h => t.inj hx hy (e.symm.injective h)
  edge i hi j h := by
    rw [sepJ_eq,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact t.edge i hi j h
  support i hi u h := by
    rw [sepJ_eq,Equiv.apply_symm_apply] at h
    obtain ⟨j,hj,he⟩ := t.support i hi _ h
    exact ⟨j,hj,by rw [he,Equiv.symm_apply_apply]⟩

/-- Labels of one copy over the points of the zone. -/
structure SepNodes (s : Bool) (t : Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix)) : Prop where
  spec : ∀ z ∈ D, Y.site (t.node z) = z ∧ Y.copy (t.node z) = s
  volume : ∀ z ∈ D, Y.G.w (t.node z) = QuarticField.mesh n^3

variable {t t' : Bulk.Grid n D (PhysicalSpin.bond Y.G.w Y.G.matrix)}

/-- A label of the chart or its layer is not a label of the other chart. -/
theorem sep_apart (hD : P.ZoneWindow n (1/4) D) (hn : QuarticField.mesh n ≤ 1/8)
    {s s' : Bool} (hs : s ≠ s') (h : SepNodes Y s t) (h' : SepNodes Y s' t')
    {i : QuarticField.Site} (hi : i ∈ D ∪ QuarticField.exteriorSites D) {j : QuarticField.Site}
    (hj : j ∈ D) : t.node i ≠ t'.node j := by
  intro he
  rcases Finset.mem_union.mp hi with hi | hi
  · exact hs (((h.spec i hi).2.symm.trans (congrArg Y.copy he)).trans (h'.spec j hj).2)
  · obtain ⟨u,hu,ha⟩ := exterior_neighbor hi
    have h1 := t.edge u hu i ha
    have h2 : t.node u ≠ t'.node j := fun e =>
      hs (((h.spec u hu).2.symm.trans (congrArg Y.copy e)).trans (h'.spec j hj).2)
    rw [he,sep_bond Y h2,sep_cross Y hD hn (by rw [(h.spec u hu).1]; exact hu)
      (by rw [(h.spec u hu).2,(h'.spec j hj).2]; exact hs)] at h1
    exact (QuarticField.mesh_pos n).ne h1

end Charts

end Ordered.Profile.Built
end
