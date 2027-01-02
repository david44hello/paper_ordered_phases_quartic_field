-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltDyadicScale

/-! The four integrated rows of a cubic torus against the lattice rows. By translation invariance each is the volume times one vertex, and the vertex converges. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Thermal

/-- One channel of the change from the lattice rows to the rows of a grid. -/
def cubicRow {k : ℕ} (G : Collars.Grid (Fin k)) (E : Reference) (j : Fin 4) : ℝ :=
  ∑ i, G.w i * channel ⟨E.γ,E.j,E.h,E.tri⟩ (graphRows G.w G.C i) 1 1 j

namespace Dyadic
variable {k m : ℕ} {G : Collars.Grid (Fin k)} {E : Reference} {label : Fin k ≃ Collars.Site (2*m)}
  {ε : ℝ} [NeZero (2*m)]

theorem triangle_vertex (T : CubicTorus G E m label ε) (hp : 1 ≤ ((2*m:ℕ):ℝ)*ε) (i : Fin k) :
    ∑ j, ∑ l, G.w j*G.w l*G.C i j^2*G.C j l^2*G.C l i^2 =
      ε^6 * ∑ x : Rectangular.Cell (2*m) (2*m) (2*m), ∑ y : Rectangular.Cell (2*m) (2*m) (2*m),
        Rectangular.periodic ε x^2*Rectangular.periodic ε (y-x)^2*Rectangular.periodic ε y^2 := by
  let e := (place label).trans (Equiv.subLeft (place label i))
  have he (j) : e j = place label i - place label j := rfl
  have h1 (j) : G.C i j = Rectangular.periodic ε (e j) := covariance T hp i j
  have h2 (j l) : G.C j l = Rectangular.periodic ε (e l - e j) := by
    rw [covariance T hp,he,he]; congr 1; abel
  rw [← e.sum_comp (fun x => ∑ y : Rectangular.Cell (2*m) (2*m) (2*m),
    Rectangular.periodic ε x^2*Rectangular.periodic ε (y-x)^2*Rectangular.periodic ε y^2),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e.sum_comp (fun y => Rectangular.periodic ε (e j)^2*Rectangular.periodic ε (y-e j)^2*
    Rectangular.periodic ε y^2),Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [G.sym i l,h1,h1,h2,T.volume,T.volume]
  ring

/-- The rows of any vertex. -/
theorem vertex (T : CubicTorus G E m label ε) (hp : 1 ≤ ((2*m:ℕ):ℝ)*ε) (i : Fin k) :
    graphRows G.w G.C i = ⟨Rectangular.periodic (N := 2*m) (M := 2*m) (L := 2*m) ε 0,
      ε^3 * ∑ x : Rectangular.Cell (2*m) (2*m) (2*m), Rectangular.periodic ε x^3,
      ε^3 * ∑ x : Rectangular.Cell (2*m) (2*m) (2*m), Rectangular.periodic ε x^4,
      ε^6 * ∑ x : Rectangular.Cell (2*m) (2*m) (2*m), ∑ y : Rectangular.Cell (2*m) (2*m) (2*m),
        Rectangular.periodic ε x^2*Rectangular.periodic ε (y-x)^2*Rectangular.periodic ε y^2⟩ := by
  unfold graphRows
  rw [triangle_vertex T hp,row_sum T hp (fun x => x^3),row_sum T hp (fun x => x^4),covariance T hp,sub_self]

end Dyadic

namespace CubicRun
open Dyadic
attribute [local instance] CubicRun.nonzero

/-- Every channel converges, with a limit which depends on the side only. -/
theorem rows {H : ℝ} (hH : 1 ≤ H) : ∃ s : Fin 4 → ℝ, ∀ {κ β : ℝ} (R : CubicRun H κ β) (j : Fin 4),
    Tendsto (fun i => cubicRow (R.G i) (R.E i) j) atTop (𝓝 (s j)) := by
  obtain ⟨c₃,c₄,h⟩ := rows_limit hH
  obtain ⟨t,ht⟩ := triangle_limit hH
  let δ := gapLimit H 0
  refine ⟨![H^3*(-3*δ^2),H^3*(-δ),H^3*(12*c₄),H^3*(288*t)],fun {κ β} R j => ?_⟩
  have h₁ := corner_point hH R.refining
  obtain ⟨h₃,h₄⟩ := h R.refining
  have h₅ := ht R.refining
  have hp (i) : 1 ≤ ((2*R.m i:ℕ):ℝ)*R.ε i := by rw [R.side i]; exact hH
  have he (i) : cubicRow (R.G i) (R.E i) j = H^3 * channel ⟨(R.E i).γ,(R.E i).j,(R.E i).h,(R.E i).tri⟩
      ⟨Rectangular.periodic (N := 2*R.m i) (M := 2*R.m i) (L := 2*R.m i) (R.ε i) 0,
        R.ε i^3 * ∑ x : Rectangular.Cell (2*R.m i) (2*R.m i) (2*R.m i), Rectangular.periodic (R.ε i) x^3,
        R.ε i^3 * ∑ x : Rectangular.Cell (2*R.m i) (2*R.m i) (2*R.m i), Rectangular.periodic (R.ε i) x^4,
        R.ε i^6 * ∑ x : Rectangular.Cell (2*R.m i) (2*R.m i) (2*R.m i),
          ∑ y : Rectangular.Cell (2*R.m i) (2*R.m i) (2*R.m i), Rectangular.periodic (R.ε i) x^2*
            Rectangular.periodic (R.ε i) (y-x)^2*Rectangular.periodic (R.ε i) y^2⟩ 1 1 j := by
    unfold cubicRow
    simp only [vertex (R.T i) (hp i)]
    rw [← Finset.sum_mul,total (R.T i),R.side i]
  simp_rw [he]
  have hg (i) := gap_origin (R.T i)
  have hr (i) := lat_rows (R.T i)
  fin_cases j
  · refine ((h₁.pow 2).const_mul (-3)).const_mul (H^3) |>.congr fun i => ?_
    simp only [channel,Fin.zero_eta,Matrix.cons_val_zero,hg i]
    ring
  · refine (h₁.neg.const_mul (H^3)).congr fun i => ?_
    simp only [channel,Fin.mk_one,Matrix.cons_val_one,Matrix.cons_val_zero,hg i]
    ring
  · refine ((h₄.const_mul 12).const_mul (H^3)).congr fun i => ?_
    change _ = H^3*(12*1^2*(_ - (R.E i).h - 4*(_ - (R.E i).γ)*(R.E i).j))
    rw [hg i,(hr i).2.1,(hr i).2.2.1]
    ring
  · refine ((h₅.const_mul 288).const_mul (H^3)).congr fun i => ?_
    change _ = H^3*(288*1^3*((R.E i).tri - _))
    rw [(hr i).2.2.2]
    ring

end CubicRun
end Ordered.Profile.Built
end
