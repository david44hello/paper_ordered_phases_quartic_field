-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeRead
public import Ordered.Proofs.ScaleObserved
public import Ordered.Proofs.Collars
public import Ordered.Proofs.CollarsVolume
public import Ordered.Proofs.Profile
public import Ordered.Proofs.SpecChange
public import Ordered.Proofs.ThermalLoop
public import Ordered.Proofs.ThermalProfile
public import Ordered.Proofs.ProfileRingAssembly
public import Ordered.Proofs.LatitudeRefinement
public import Ordered.Proofs.MeridianLoop
public import Ordered.Proofs.MeridianProcessLoop
public import Ordered.Proofs.SlabRectangles

/-! The two graph approximations and the data on the continuous
cylinder. At fixed radius the same traces enter the pressure comparison,
the thermal ratio, the collar normalization and the inserted loop law. -/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology
namespace Ordered
open SlabTransfer Pressure SlabTimes Angular WeakSlabs SlabPieces

namespace CylinderData

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {R : ℝ} {n : ℕ} {D : Traces} {P : Annulus G R D} {ρ : ℝ → G →L[ℂ] G}
    {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : SlabRotation μ} {J : Slice r ρ}
    {L : RingLaw} {v c : E} {a : Motion.Axes v}

/-- The finite paths before tilt. It suffices to read truncated
longitude functions before and after ordinary translation of longitude. -/
structure Insertions (p : Pieces S P J n) (L : RingLaw) (c : E) (a : Motion.Axes v) where
  x : L.Ω → Fin (n+1) → S
  measurable : Measurable x
  posA : SewnPath.Positive p.A
  posB : SewnPath.Positive p.B
  prob : SewnPath.RectangleLaw (Y := fun _ => S) L.law.toMeasure x p.A p.B p.events
    (fun i => (p.gaps i).op) (D.mass R)
  k : ℕ
  cells : Latitude.Cells k
  reads : ∀ j, Latitude.Coordinates cells a c R L j (p.σ j)
    (fun ω => x ω j) ((p.paths j).action.act (angle n))

def Insertions.rectangles {p : Pieces S P J n} (h : Insertions p L c a)
    (hR : 0 < R) (hn : 0 < n) : p.Rectangles L c (a.rotation (angle n)) where
  x := h.x
  measurable := h.measurable
  posA := h.posA
  posB := h.posB
  prob := h.prob
  read j := (h.reads j).localRead hR hn

def PathsAt (L : RingLaw) (c : E) (a : Motion.Axes v) (P : Annulus G R D)
    (ρ : ℝ → G →L[ℂ] G) (n : ℕ) : Prop :=
  ∃ (X S : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace S)
    (μ : ProbabilityMeasure X) (r : SlabRotation μ.toMeasure)
    (J : Slice r ρ) (p : Pieces S P J n), Nonempty (Insertions p L c a)

theorem PathsAt.events (h : PathsAt L c a P ρ n) (hR : 0 < R) (hn : 0 < n) :
    Matched.LoopEvents L c (a.rotation (angle n)) P ρ n := by
  obtain ⟨X,S,mX,mS,μ,r,J,p,⟨h⟩⟩ := h
  exact ⟨X,S,mX,mS,μ,r,J,p,⟨h.rectangles hR hn⟩⟩

variable {p : Parameters}

structure Placement (p : Parameters) (hR : 0 < R) (c : E) (a : Motion.Axes v)
    (L : Collars.Lattices p.coupling p.mass) (J : Profile.Budget) (b : ℝ)
    (hc : Longitude.GaussianSites.DegreeFour) where
  cubic : Bulk.CubicFamily p R
  free : cubic.FreeData
  D : ℕ → Traces
  loop : ∀ m, MeridianApprox.ProcessLoop R (D m)
  charts : Profile.Annular.Data J L p.positive R b D
  cells : ∀ i, Latitude.Regular (charts.count i)
  diagonal : charts.Diagonals a c cells hc (cubic.sequence.placed c)
  paths : ∀ n, 0 < n → ∀ᶠ m in atTop,
    PathsAt (charts.law a c cells hc m) c a ((loop m).input.annulus hR) (loop m).rotation n

def Built (p : Parameters) (laws : Thermal.Laws) : Prop :=
  ∃ (Q : Collars.CubeLimits p.coupling p.mass) (J₀ : Profile.Budget) (b : ℝ),
    let J := Profile.withConstants J₀
    let L := Q.lattices laws.prediction laws.signed
    ∀ᶠ R : ℝ in atTop, ∀ hR : 0 < R, ∀ v : E, ∀ a : Motion.Axes v, ∀ c : E,
      ‖c‖ ≤ R → Nonempty (Placement p hR c a L J b laws.gaussian)

theorem Built.matched {laws : Thermal.Laws} (h : Built p laws) :
    ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧ MatchedLimits p A B := by
  obtain ⟨Q,J₀,b,h⟩ := h
  let J := Profile.withConstants J₀
  let L := Q.lattices laws.prediction laws.signed
  let A := Thermal.areaBound p.coupling p.mass J.fp
  have hA : 0 ≤ A := le_max_left _ _
  let Φ := L.flat
  let C := J.coef p.coupling p.mass
  let w := 2*b
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Φ.cont.mono (show Icc (1:ℝ) 5 ⊆ Collars.ratios from fun _ => Collars.in_ratios))
  have hb (a : ℝ) (ha : a ∈ Icc (1:ℝ) 5) : |Φ.bulk a| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB a ha
  refine ⟨A,max 0 (Collars.comparisonCost Φ w C B),hA,le_max_left _ _,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with R h hR
  intro hr v a c hc
  obtain ⟨P⟩ := h hr v a c hc
  refine ⟨P.charts.law a c P.cells laws.gaussian,P.cubic.sequence,P.cubic.diagonal P.free,
    (P.charts.refined a c P.cells laws.gaussian P.diagonal).limits,
    P.D,(fun m => (P.loop m).space),(fun _ => inferInstance),(fun _ => inferInstance),
    (fun _ => inferInstance),(fun m => (P.loop m).rotation),(fun m => (P.loop m).input),
    Eventually.of_forall (P.charts.constant laws),?_,?_⟩
  · intro ε hε
    exact (P.charts.pr_change laws.gaussian hb ε hε).mono fun i hi =>
      hi.trans (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R)) _)
  · intro n hn
    exact (P.paths n hn).mono fun i hi => (hi.events hr hn).disintegrates

end CylinderData
end Ordered
end
