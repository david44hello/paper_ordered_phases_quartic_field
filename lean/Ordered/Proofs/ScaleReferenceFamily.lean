-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleReferenceGamma
public import Ordered.Proofs.ScaleReferenceMarkov

/-! Choose the reference shift once, uniformly in the graph. Then apply the physical pair bootstrap and the positive field estimate. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace Ordered.ScaleEvolution
open Scale TruePair TruePair.Block

variable {I : Type} [Fintype I] {Ω V : Type} [MeasurableSpace Ω] {γ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l j : ℕ}
  {d q c k τ h m : ℝ}

namespace ReferenceFamily
variable {a b : ℝ}

def threshold (d a : ℝ) := Thermal.hmThreshold a d 0 (Skeleton.cost d)

theorem exists_shift (d a : ℝ) :
    ∃ t, Reference.Large d t ∧ threshold d a ≤ 1+t := by
  obtain ⟨t,ht,hv⟩ := ((Reference.eventually_large d).and
    (eventually_ge_atTop (threshold d a))).exists
  exact ⟨t,ht,by linarith⟩

def shift (d a : ℝ) := Classical.choose (exists_shift d a)

theorem large (d a : ℝ) : Reference.Large d (shift d a) :=
  (Classical.choose_spec (exists_shift d a)).1

theorem mass (d a : ℝ) : threshold d a ≤ 1+shift d a :=
  (Classical.choose_spec (exists_shift d a)).2

structure Geometry (B : Concrete I d q) (a b : ℝ) where
  L : I → I → ℝ
  bond : B.a.J = PhysicalSpin.bond B.a.ref.w L
  heat : Thermal.MarkovHeatSemigroup B.a.ref.w L B.heat.H a
  lower : 0 < b
  lam : ∀ i, b ≤ B.a.ref.lam i

namespace Geometry
variable {B : Concrete I d q} (H : Geometry B a b)

theorem bonds : Laplacian.Bonds B.a.J H.L B.a.ref.w := by
  refine ⟨B.a.volume,H.heat.hL.row_sum_zero,?_⟩
  intro i j hij
  simp [H.bond,PhysicalSpin.bond,hij]

include H
theorem equation : HeatEquation B.heat := ReferenceMarkov.heat_equation B H.bonds H.heat

theorem high : Reference.HighInput B.a B.path (shift d a) b := by
  let t := shift d a
  have hs := (large d a).shift
  have hv : 0 < 1 + t := by unfold t; linarith
  have hd := B.a.heat.sizes.nonneg
  have hu (i : I) := (abs_le.mp (B.a.heat.sizes.lam i)).2
  have hj := H.heat
  have hc := ReferenceMarkov.resolvent B H.bonds hj hs
  have hg := ReferenceGamma.gamma_eq B H.bond hj hs hc
  obtain ⟨h0,h1,h2⟩ := Skeleton.inputs hj hv B.a.coupling hu hd (fun _ => 0)
    (le_refl (Skeleton.cost d))
  have hx := Skeleton.segment_bounds B.a.coupling hu
    (B := 0) (d := fun _ => 0) (fun _ => by simp)
  have hy := Thermal.hm_pair_bootstrap hj (fun r hr i => (hx r hr i).1) hd
    (d_fam := fun _ _ => 0) (fun _ _ _ => by simp) le_rfl (Skeleton.cost_nonneg hd)
    (mass d a) h0 h1 (fun r hr => by simpa only [mul_zero] using h2 r hr)
  refine PhysicalSpin.ScaleGraph.highInput _ _ H.lower H.lam ?_ ?_
  · rw [hg,hc]
    exact hy.2.1
  · rw [hg]
    exact hy.2.2.1

theorem criterion :
    Reference.Criterion B.a B.path (shift d a)
      (Reference.fieldLevel d (shift d a) b) (Reference.meanBound d (shift d a) b) :=
  H.high.criterion (large d a)

end Geometry
end ReferenceFamily

end Ordered.ScaleEvolution
end
