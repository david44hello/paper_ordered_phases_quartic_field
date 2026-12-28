-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalGas
public import Ordered.Proofs.PhysicalSpinCommon

/-! Section 8. One signed-field inequality for the periodic graph and
the pinned strip. In the counting convention the coefficient r in a
Gibbs measure is twice the quadratic coefficient of the site potential. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory LatticeGibbs.Quartic
namespace Ordered.ThermalInfo

variable {I : Type} [Fintype I]

def Model.counting (G : Model I) (h : Spin I) :=
  gibbsMeasure G.W h (fun i => 2*G.r i) G.k

theorem Model.counting_law (G : Model I) (h : Spin I) : G.law h (G.counting h) := by
  refine ⟨isProbabilityMeasure_gibbsMeasure _ _ _ _ G.pos,
    _,inv_pos.mpr (partitionFn_pos G.W h (fun i => 2*G.r i) G.k G.pos),?_⟩
  unfold counting gibbsMeasure density
  congr 1
  funext x
  unfold weight logWeight base force
  rw [← Real.exp_add,Fintype.sum_prod_type]
  simp only [show ∀ i, 2*G.r i / 2 = G.r i by intro i; ring,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring_nf

theorem Model.cov_counting (G : Model I) (h : Spin I) (i j : I) :
    covariance (fun x => x i) (fun x => x j) (G.counting h) =
      TruePair.Field.c G.W (fun i => 2*G.r i) G.k h i j := by
  have := (G.counting_law h).1
  have h2 (a : I) : MemLp (fun x => x a) 2 (G.counting h) :=
    PhysicalSpin.Channel.coordinate_lp G.pos a
  rw [covariance_eq_sub (h2 i) (h2 j)]
  rfl

/-- The same instance of [DSS] in both conventions. -/
def Signed : Prop := ∀ (I : Type) [Fintype I], DSSZeroDiagonal I

theorem Signed.fields (h : Signed) : PhysicalSpin.SignedFields := by
  intro S inst J r l hs hd hj hl t i j
  let G : Model S := ⟨J,l,fun x => r x / 2,hj,hs,hl⟩
  have hn (x y) : 0 ≤ J x y := by
    by_cases e : x = y
    · subst y; exact (hd x).ge
    exact hj x y e
  have e := h S G hd hn t _ _ (G.counting_law t) (G.counting_law 0) i j
  rw [G.cov_counting,G.cov_counting] at e
  have he : (fun i => 2*G.r i) = r := by funext x; dsimp [G]; ring
  have hm : TruePair.Field.m J r l 0 i = 0 := by
    have hh := G.mean_zero (G.counting_law 0) i
    unfold Model.counting at hh
    rw [he] at hh
    exact hh
  rw [he] at e
  change TruePair.Field.c J r l t i j ≤ TruePair.Field.e J r l 0 i j -
    TruePair.Field.m J r l 0 i * TruePair.Field.m J r l 0 j at e
  rwa [hm,zero_mul,sub_zero] at e

end Ordered.ThermalInfo

namespace Ordered.Thermal.Geometry
open ThermalInfo

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
    {ε b : ℝ} {w : I → ℝ} {c : Uniform} (g : Geometry N ε b w c)

/-- [Z] equation (A.4) applied only to the meshes used for the thermal bound. -/
def Prediction : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
    {ε b : ℝ} {w : I → ℝ} {c : Uniform} (g : Geometry N ε b w c), g.zhao

theorem spin (d : Signed) (z : g.zhao) : g.SpinData z where
  dss := d _
  short := d.fields.product (g.dataOfPlanes z).first _
  long := d.fields.product (g.dataOfPlanes z).second _

end Ordered.Thermal.Geometry
end
