-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Model
public import Ordered.Proofs.SurfaceFixed

/-! A measure-order formulation of [G] Proposition 2.2.
The only values being compared are marginals on the covered free
coordinates, under two admissible fixed exterior configurations.
No inequality for general test functions is required in this formulation. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Surface

open Ordered.Comparison Split

variable {n s : ℕ} {p : Parameters} {b : ℝ}

def readSites (A : Torus n s → Prop) (U : Set (Torus n s))
    (y : Out A → ℝ) (x : In A → ℝ) (i : U) := Split.join A x y i.val

theorem measurable_readSites (A : Torus n s → Prop) (U : Set (Torus n s))
    (y : Out A → ℝ) : Measurable (readSites A U y) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i.val).comp ((Split.split A).symm.measurable.comp
    (measurable_id.prodMk measurable_const))

/-- The cut torus with the exterior fixed. Even at a cut endpoint the
conditional density is normalized on the very same free-spin cube. -/
def pinnedTorus (p : Parameters) (A : Torus n s → Prop) (y : Out A → ℝ) :=
  normalized (Split.law A (interaction n adj) (bulk p n _) (quad p n _) (quart p n _) y)
    (clip n (In A))

theorem pinnedTorus_prob (p : Parameters) (A : Torus n s → Prop) (y : Out A → ℝ) :
    IsProbabilityMeasure (pinnedTorus p A y) := by
  have := law_prob A (interaction n adj) (bulk p n _) (quad p n _) (quart p n _) (qp p n) y
  exact normalized_prob _ (clip_pos p n (Jl A (interaction n adj))
    (source A (interaction n adj) (bulk p n _) y))

/-- Conditional density-ratio conclusion of [G] Proposition 2.2 at width
1/4, in measure order. V consists of all sites outside A. -/
def RatioAtQuarter (p : Parameters) (n s : ℕ) (b : ℝ) : Prop :=
  ∀ (A : Torus n s → Prop) (U : Set (Torus n s)) (C : Finset Space),
    (∀ i ∈ U, A i) →
    (∀ i ∈ U, ∃ z, residue n s z = i ∧ ∃ c ∈ C, dist (point n z) c ≤ 1/8) →
    (∀ c ∈ C, ∀ x ∈ Metric.closedBall c (1/8), ∀ z, ¬ A (residue n s z) →
      1/4 ≤ dist (point n z) x) →
    ∀ y ∈ clip n (Out A), ∀ y' ∈ clip n (Out A),
      (pinnedTorus p A y).map (readSites A U y) ≤
        ENNReal.ofReal (Real.exp (b*C.card)) •
          (pinnedTorus p A y').map (readSites A U y')

theorem RatioAtQuarter.tests (h : RatioAtQuarter p n s b) : AtQuarter p n s b := by
  intro A C hsep G hg hb hlocal y hy y' hy'
  let U := {i | ∃ z, residue n s z = i ∧ ∃ c ∈ C, dist (point n z) c ≤ 1/8}
  have ha : ∀ i ∈ U, A i := by
    rintro _ ⟨z,rfl,c,hc,hz⟩
    by_contra hnot
    have hh := hsep c hc (point n z) (Metric.mem_closedBall.mpr hz) z hnot
    rw [dist_self] at hh
    norm_num at hh
  let extend (x : ↥U → ℝ) : Spins n s := fun i => if hi : i ∈ U then x ⟨i,hi⟩ else 0
  have hm : Measurable extend := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ U
    · simp only [extend,dite_eq_left hi]
      exact measurable_pi_apply _
    · simp only [extend,dite_eq_right hi]
      exact measurable_const
  let H := G ∘ extend
  have hH : Measurable H := hg.comp hm
  let ν (v : Out A → ℝ) := (pinnedTorus p A v).map (readSites A U v)
  have he (v : Out A → ℝ) : (∫ u, H u ∂ν v) =
      conditional A (interaction n adj) (bulk p n _)
        (quad p n _) (quart p n _) (clip n (In A)) G v := by
    unfold ν
    rw [integral_map (measurable_readSites _ _ _).aemeasurable
      hH.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x => hlocal _ _ ?_)
    intro z hz
    have hu : residue n s z ∈ U := ⟨z,rfl,hz⟩
    simp only [extend,hu,dite_true,readSites]
  have hp := pinnedTorus_prob p A y'
  have hν : IsProbabilityMeasure (ν y') := by
    constructor
    unfold ν
    rw [Measure.map_apply (measurable_readSites _ _ _) MeasurableSet.univ,
      preimage_univ,measure_univ]
  have hi : Integrable H (ν y') := Integrable.of_bound hH.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      change ‖G (extend x)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (hb (extend x)).1]
      exact (hb _).2)
  have hle := integral_mono_measure (h A U C ha (fun _ hi => hi) hsep y hy y' hy')
    (ae_of_all _ fun x => (hb (extend x)).1) (hi.smul_measure ENNReal.ofReal_ne_top)
  dsimp only
  rw [← he y,← he y']
  rw [integral_smul_measure,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul] at hle
  exact hle

end Ordered.Surface
end
