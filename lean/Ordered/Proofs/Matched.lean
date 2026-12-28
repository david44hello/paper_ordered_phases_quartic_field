-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Annular
public import Ordered.Proofs.SlabPieces
public import Ordered.Proofs.Bulk

/-! Comparison and transfer for one common annular limit.

The finite chart and paired paths may use different probability spaces.
What matters for the argument is the same limiting law on every finite
family of observations. The time subdivision is chosen before the tilt.
-/
@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Topology
namespace Ordered
open WeakSlabs Pressure SlabTransfer Angular SlabPieces

namespace Matched

variable {R A B : ℝ} {c : E} {g : ℝ → O} {L : ℕ → RingLaw}
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {D : Traces}

/-- Positive path representation before changing the bases. The angular
action is on the first copy. No inequalities on any kernels or endpoint
vectors are part of this condition. -/
def Disintegrates (Q : RingLaw) (c : E) (g : O)
    (P : Annulus G R D) (ρ : ℝ → G →L[ℂ] G) (n : ℕ) : Prop :=
  ∃ (X S : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace S)
    (μ : ProbabilityMeasure X) (r : SlabRotation μ.toMeasure)
    (J : Slice r ρ) (p : Pieces S P J n), Nonempty (p.Restriction Q c g)

/-- Fixed-placement implication from the paired result of Section 23.
For each fixed subdivision the path variables can depend on the number
of rings. No threshold uniform in the number of slabs is needed. -/
theorem transfer (hR : 1 ≤ R)
    {V : ℕ → Type} [∀ m, NormedAddCommGroup (V m)] [∀ m, InnerProductSpace ℂ (V m)]
    {D : ℕ → Traces} {P : ∀ m, Annulus (V m) R (D m)} {ρ : ∀ m, ℝ → V m →L[ℂ] V m}
    (h : ∀ᶠ m in atTop, (P m).Paired (ρ m) (A * R^2))
    (hpath : ∀ n, 0 < n → ∀ᶠ m in atTop,
      Disintegrates (L m) c (g (angle n)) (P m) (ρ m) n) :
    Transfer L c g R (A+1) := by
  intro n hn t _ F hF M w hw
  filter_upwards [h,hpath n hn] with m hm hm'
  intro hw'
  obtain ⟨X,S,mX,mS,μ,r,J,p,⟨d⟩⟩ := hm'
  exact p.transfer (by linarith) hn hm (by nlinarith) d hF hw hw'

/-- The geometric comparison along converging tests before averaging.
The functions row contain the mass-one line scalar additions. -/
def Comparison (R B : ℝ) (D : ℕ → Traces) : Prop :=
  ∃ (row : ℕ → ℝ → ℝ) (bulk : ℝ → ℝ),
    (∀ m, ContinuousOn (row m) (Icc 1 5)) ∧ ContinuousOn bulk (Icc 1 5) ∧
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : ℕ → ℝ,
      (∀ i, a i ∈ Icc (1 : ℝ) 5) → ∀ x ∈ Icc (1 : ℝ) 5, Tendsto a atTop (𝓝 x) →
        UpperLimit (fun i => Pressure.error R (D (φ i)) (row (φ i)) bulk (a i)) (B * R^2)

/-- When the stationary scalar terms have limits one may first take
those limits. The finite-grid proof takes the upper bound directly. -/
theorem Comparison.upper {D : ℕ → Traces} (h : Comparison R B D) (hr : 0 < R) :
    UpperLimit (fun n => (D n).change R) (B * R^2) := by
  obtain ⟨row,bulk,hrow,hbulk,hgeom⟩ := h
  exact Pressure.pr_change hr D hrow hbulk hgeom

/-- The data before applying the varying-interval bounds, normalizing
the endpoint vectors, or forming the chain on tilted slabs. -/
def Construction (hR : 0 < R) (L : ℕ → RingLaw) (c : E) (g : ℝ → O) (A B : ℝ) : Prop :=
  ∃ (D : ℕ → Traces) (V : ℕ → Type)
    (_ : ∀ m, NormedAddCommGroup (V m)) (_ : ∀ m, InnerProductSpace ℂ (V m))
    (_ : ∀ m, CompleteSpace (V m)) (ρ : ∀ m, ℝ → V m →L[ℂ] V m)
    (P : ∀ m, LoopInput (V m) R (D m) (ρ m)),
    (∀ᶠ m in atTop, (D m).ThermalBound (A * R^2)) ∧
    UpperLimit (fun m => (D m).change R) (B * R^2) ∧
    ∀ n, 0 < n → ∀ᶠ m in atTop,
      Disintegrates (L m) c (g (angle n)) ((P m).annulus hR) (ρ m) n

theorem Construction.transfer {hR : 0 < R} (h : Construction hR L c g A B) (hr : 1 ≤ R) :
    Transfer L c g R (A+B+1+1) := by
  obtain ⟨D,V,hV1,hV2,hV3,ρ,P,ht,hg,hp⟩ := h
  exact Matched.transfer hr (pr_paired hR zero_lt_one D ht hg (fun i => (P i).annulus hR)
    ρ (Eventually.of_forall fun i => (P i).shifts hR)) hp

end Matched

/-- Remaining physical inputs. Both approximating families have the same
limiting annular observations, fixed before selecting any slab tests. -/
def MatchedLimits (p : Parameters) (A B : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ hR : 0 < R, ∀ v : E, ∀ a : Motion.Axes v, ∀ x : E, ‖x‖ ≤ R →
    ∃ (L : ℕ → RingLaw) (u : Bulk.Sequence p R),
      u.Diagonal ∧ Bulk.CommonLimits (u.placed x) L (annulus x R) ∧
      Matched.Construction hR L x a.rotation A B

variable {p : Parameters} {K : Specification} {lo hi : State} {A B : ℝ}

theorem MatchedLimits.rings (h : MatchedLimits p A B)
    (pub : Goel p K lo hi) (surface : Surface.Inputs p) :
    ∃ C : ℝ, 0 ≤ C ∧ Rings hi C (A+B+1+1) := by
  obtain ⟨C,hC,hQ⟩ := Bulk.of_common_limits pub surface
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hQ,eventually_ge_atTop (1:ℝ)] with R h₁ h₂ hR
  intro v a x hx
  obtain ⟨L,u,hg,hw,ht⟩ := h₁ (by linarith) v a x hx
  obtain ⟨Q,_,_,hL,hd⟩ := h₂ x u L hg hw
  exact ⟨L,Q,hd,hL,ht.transfer hR⟩

theorem finite_ball_from_matched (pub : Goel p K lo hi) (surface : Surface.Inputs p)
    (tori : TorusInputs p) (pw : PeroniWeber p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : MatchedLimits p A B) : Quantitative p K := by
  obtain ⟨C,hC,hr⟩ := h.rings pub surface
  exact finite_ball_from_rings pub surface tori pw hC (by positivity) hr

theorem classification_from_matched (pub : Goel p K lo hi) (surface : Surface.Inputs p)
    (tori : TorusInputs p) (pw : PeroniWeber p)
    (hsub : p.mass < criticalMass p) (z : PeriodicInputs p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : MatchedLimits p A B) : Classification p K lo hi := by
  obtain ⟨C,hC,hr⟩ := h.rings pub surface
  exact classification_from_rings pub surface tori pw hsub z hC (by positivity) hr

end Ordered
end
