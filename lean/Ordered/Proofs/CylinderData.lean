-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderPaths
public import Ordered.Proofs.RingLoopAssembly
public import Ordered.Proofs.LatitudeGeoAssembly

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

variable {R : ℝ} {v : E}
variable {p : Parameters}

structure Placement (p : Parameters) (hR : 0 < R) (c : E) (a : Motion.Axes v)
    (L : Collars.Lattices p.coupling p.mass) (J : Profile.Budget) (b : ℝ)
    (hc : Longitude.GaussianSites.DegreeFour) (cylinder : Profile.Cylinder R) where
  D : ℕ → Traces
  charts : Profile.Annular.Data J L p.positive R b D cylinder
  many : Tendsto charts.count atTop atTop

def Built (p : Parameters) (laws : Thermal.Laws) (E₀ : Elliptic) : Prop :=
  ∃ (Q : Collars.CubeLimits p.coupling p.mass) (J₀ : Profile.Budget) (b : ℝ),
    let J := Profile.withConstants J₀
    let L := Q.lattices laws.prediction laws.signed
    ∀ᶠ R : ℝ in atTop, ∀ hR : 1 ≤ R, ∀ v : E, ∀ a : Motion.Axes v, ∀ c : E,
      ‖c‖ ≤ R → Nonempty (Placement p (zero_lt_one.trans_le hR) c a L J b laws.gaussian ⟨E₀ R hR⟩)

theorem Built.matched {laws : Thermal.Laws} {E₀ : Elliptic} (h : Built p laws E₀)
    (hz : p.field = 0) (T : ScaleEvolution.Calculus) :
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
  obtain ⟨P⟩ := h hR v a c hc
  obtain ⟨G⟩ := P.charts.exists_geometry a c P.many rfl rfl hz
  choose M hM using fun m => RingLoop.exists_loop P.charts a c (P.charts.regular a) laws.gaussian m hr
  refine ⟨P.charts.law a c (P.charts.regular a) laws.gaussian,G.cartesian.family.sequence,
    G.cartesian.family.diagonal G.cartesian.free,
    G.observations laws.gaussian rfl rfl (P.charts.bands a P.many) T,
    P.D,(fun m => (M m).space),(fun _ => inferInstance),(fun _ => inferInstance),
    (fun _ => inferInstance),(fun m => (M m).rotation),(fun m => (M m).input),
    Eventually.of_forall (P.charts.constant laws),?_,?_⟩
  · intro ε hε
    exact (P.charts.pr_change T laws.gaussian hb ε hε).mono fun i hi =>
      hi.trans (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R)) _)
  · intro n hn
    exact Eventually.of_forall fun i => ((hM i n hn).events hr hn).disintegrates

end CylinderData

variable {p : Parameters} {K : Specification} {lo hi : State}

theorem finite_ball_of_cylinder (pub : Goel p K lo hi) (surface : Surface.Inputs p)
    (tori : TorusInputs p) (pw : PeroniWeber p) (laws : Thermal.Laws)
    (E₀ : CylinderData.Elliptic) (T : ScaleEvolution.Calculus) (h : CylinderData.Built p laws E₀) :
    UniformQuantitative p := by
  obtain ⟨_,_,hA,hB,hm⟩ := h.matched pub.zeroField T
  exact (finite_ball_from_matched pub surface tori pw hA hB hm).uniform pub

theorem classification_of_cylinder (pub : Goel p K lo hi) (surface : Surface.Inputs p)
    (tori : TorusInputs p) (pw : PeroniWeber p)
    (hsub : p.mass < criticalMass p) (z : PeriodicInputs p) (laws : Thermal.Laws)
    (E₀ : CylinderData.Elliptic) (T : ScaleEvolution.Calculus) (h : CylinderData.Built p laws E₀) :
    Classification p K lo hi := by
  obtain ⟨_,_,hA,hB,hm⟩ := h.matched pub.zeroField T
  exact classification_from_matched pub surface tori pw hsub z hA hB hm

end Ordered
end
