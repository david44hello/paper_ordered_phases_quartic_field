-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SlabTimes
public import Ordered.Proofs.SlabJoint
public import Ordered.Proofs.SlabTransfer
public import Ordered.Proofs.SlabTransferContinuity

/-! The positive path representation of Section 23 on a fixed collection
of disjoint intervals. Only the endpoint law and path symmetries enter
for individual retained intervals. The common loop law is used before
the tilt and before any test is selected. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter QuarticField InformationTheory
open scoped ENNReal
namespace Ordered.SlabPieces
open SlabTransfer Pressure Angular SlabTimes WeakSlabs

variable {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {ρ : ℝ → G →L[ℂ] G} {R C a b : ℝ} {D : Traces}
  {P : Annulus G R D} {r : SlabRotation μ} {J : Slice r ρ}

/-- The kernel of a gap or a full retained interval. Before compression
it acts on two copies of the time slice. -/
structure Interval (P : Annulus G R D) (J : Slice r ρ) (a b : ℝ) where
  K : X × X → ℝ
  op : H μ →L[ℂ] H μ
  matrix : Represents K op
  identify : ∀ v, J.J (op v) = P.pair a b (J.J v)

theorem Interval.contract (I : Interval P J a b) (hR : 0 < R)
    (h : 0 ≤ a ∧ a < b ∧ b ≤ halfTime R) (v) : ‖I.op v‖ ≤ ‖v‖ := by
  rw [← J.J.norm_map (I.op v), I.identify, ← J.J.norm_map v]
  exact ((P.pair _ _).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (P.pair_bound hR h.1 h.2.1.le h.2.2))

structure Paths (S : Type) [MeasurableSpace S] (P : Annulus G R D)
    (J : Slice r ρ) (a b : ℝ) extends Interval P J a b where
  σ : Measure S
  nonzero : σ ≠ 0
  endpoints : EndpointLaw σ μ μ K
  action : Symmetry endpoints r r
  measurable : Measurable (Function.uncurry action.act)

instance Paths.finite (p : Paths S P J a b) : IsFiniteMeasure p.σ :=
  p.endpoints.finite p.matrix

/-- The base weights are solved on the two endpoint slices. -/
def Paths.site (p : Paths S P J a b) (n : ℕ) (hR : 0 < R)
    (h : 0 ≤ a ∧ a < b ∧ b ≤ halfTime R) : Site n p.σ μ μ :=
  p.action.site n p.measurable p.nonzero p.matrix (p.toInterval.contract hR h)

variable {n : ℕ} {L : RingLaw} {c : E} {g : O}

/-- The two exterior vectors are identified using their orientations.
Neither vector is assumed invariant. -/
structure Pieces (S : Type) [MeasurableSpace S] (P : Annulus G R D)
    (J : Slice r ρ) (n : ℕ) where
  paths : ∀ i : Fin (n+1), Paths S P J (start R i) (stop R i)
  gaps : ∀ i : Fin n, Interval P J (stop R i.castSucc) (start R i.succ)
  A : H μ
  B : H μ
  left : J.J A = before P n
  right : J.J B = after P n

namespace Pieces

variable (p : Pieces S P J n)

def σ (i) := (p.paths i).σ
instance finite (i) : IsFiniteMeasure (p.σ i) := Paths.finite (p.paths i)

def joint (y : Fin (n+1) → S) :=
  ‖p.A ((p.paths 0).endpoints.i (y 0))‖ *
    (∏ i : Fin n, (p.gaps i).K ((p.paths i.castSucc).endpoints.j (y i.castSucc),
      (p.paths i.succ).endpoints.i (y i.succ))) *
    ‖p.B ((p.paths (Fin.last n)).endpoints.j (y (Fin.last n)))‖

def network (hR : 0 < R) (hn : 0 < n) (hp : P.Paired ρ C) :
    Network (angle n) (fun _ => μ) (fun _ => μ) p.σ where
  site i := (p.paths i).site n hR (retained hR hn i)
  first := p.A
  last := p.B
  hfirst := by rw [← J.J.norm_map p.A,p.left]; exact (outer P hR hn).1
  hlast := by rw [← J.J.norm_map p.B,p.right]; exact (outer P hR hn).2
  gap i :=
    let h := gap hR hn i
    ⟨(p.gaps i).K,(p.gaps i).op,(p.gaps i).matrix,
      Bounds.ofPaired hp hR h.1 h.2.1 h.2.2 (gap_size hR i) J J (p.gaps i).identify⟩

/-- Law of the restrictions before changing any of the bases to
probabilities, with the original paired normalization. -/
structure Restriction (L : RingLaw) (c : E) (g : O) where
  x : L.Ω → Fin (n+1) → S
  measurable : Measurable x
  jointLaw : L.law.toMeasure.map x =
    SlabTransfer.density (Measure.pi p.σ) (fun y => p.joint y / D.mass R)
  read : ∀ i : Fin (n+1), SlabReadings.Local L c g R n i.val (p.σ i)
    (fun ω => x ω i) ((p.paths i).action.act (angle n))

variable {t b' H₀ : ℝ} {F : ℕ → Field → ℝ} {w : Field → ℝ}

theorem transfer (hR : 0 < R) (hn : 0 < n) (hp : P.Paired ρ C)
    (hb : C + 1 ≤ b' * R^2) (d : p.Restriction L c g)
    (hF : CylinderSlabs c R n F) (hw : Weight (annulus c R) H₀ w) (hw' : 0 < L.eval w) :
    let T := (L.tilt hw hw').toMeasure
    ∃ (z : ℝ) (D : Chain.Data T n (angle n) t z),
      -Real.log z ≤ b' * R^2 ∧
      D.entropy = (klDiv T L.law.toMeasure).toReal ∧
      (∀ i : Fin n, D.s i = ∫ ω, sineTest c g t F i.val (L.lift ω) ∂T) ∧
      ∀ j : Fin (n+1), D.F j =ᵐ[T] F j.val ∘ L.lift :=
  (p.network hR hn hp).transfer (L := L) hp.mass hb d.measurable d.jointLaw d.read hF hw hw'

end Pieces

end Ordered.SlabPieces
end
