-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltTorusMatched
public import Ordered.Proofs.ProfileBuiltTorusSums

/-! The four numbers which compare a cubic torus of any side with the infinite lattice converge. The limits of the row sums are read on the sites of the torus. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Thermal

variable {H : ℝ}

/-- The four numbers in terms of the periodic and the lattice Green function. -/
def torusRow (N : ℕ) [NeZero N] (ε : ℝ) : Fin 4 → ℝ :=
  let P := fun x : Rectangular.Cell N N N => Rectangular.periodic ε x
  let g := Dyadic.lat ε
  let δ := Dyadic.gap ε (0 : Rectangular.Cell N N N)
  ![δ, ε^3 * ∑ x, P x^3 - ε^3 * ∑' z, g z^3,
    ε^3 * ∑ x, P x^4 - ε^3 * ∑' z, g z^4 - 4*δ*(ε^3 * ∑' z, g z^3),
    ε^6 * (∑' z, ∑' y, g z^2*g (y-z)^2*g y^2) - ε^6 * ∑ x, ∑ y, P x^2*P (y-x)^2*P y^2]

theorem torus_lattice (ε : ℝ) (F : ℝ → ℝ) :
    ∑' v, F (Rectangular.green ε v) = ∑' z, F (Dyadic.lat ε z) := by
  rw [← cubesTriple.tsum_eq (fun v => F (Rectangular.green ε v))]
  exact tsum_congr fun z => congrArg F (Dyadic.lat_eq ε z)

theorem torus_lattice_triangle (ε : ℝ) :
    ∑' v, ∑' w, Rectangular.green ε v^2 * Rectangular.green ε (w-v)^2 * Rectangular.green ε w^2 =
      ∑' z, ∑' y, Dyadic.lat ε z^2 * Dyadic.lat ε (y-z)^2 * Dyadic.lat ε y^2 := by
  rw [← cubesTriple.tsum_eq (fun v => ∑' w, Rectangular.green ε v^2 *
    Rectangular.green ε (w-v)^2 * Rectangular.green ε w^2)]
  refine tsum_congr fun z => ?_
  rw [← cubesTriple.tsum_eq (fun w => Rectangular.green ε (cubesTriple z)^2 *
    Rectangular.green ε (w-cubesTriple z)^2 * Rectangular.green ε w^2)]
  refine tsum_congr fun y => ?_
  have h (z) : Rectangular.green ε (cubesTriple z) = Dyadic.lat ε z := Dyadic.lat_eq ε z
  have hs : cubesTriple y - cubesTriple z = cubesTriple (y-z) := rfl
  rw [hs,h,h,h]

/-- The numbers do not depend on the site. -/
theorem TorusAt.number_eq (X : TorusAt H) (hH : 0 < H) [NeZero (2*X.m)] (i : Fin X.k) :
    X.number i = torusRow (2*X.m) X.ε := by
  have hC := Short.covariance X.cubic hH X.side
  let P := fun x : Rectangular.Cell (2*X.m) (2*X.m) (2*X.m) => Rectangular.periodic X.ε x
  obtain ⟨h1,h2,h3,h4⟩ := Dyadic.reference X.cubic
  let e := (Dyadic.place X.label).trans (Equiv.subLeft (Dyadic.place X.label i))
  have he (j) : e j = Dyadic.place X.label i - Dyadic.place X.label j := rfl
  have hs (F : ℝ → ℝ) : ∑ j, X.G.w j * F (X.G.C i j) = X.ε^3 * ∑ x, F (P x) := by
    rw [← e.sum_comp (fun x => F (P x)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [X.cubic.volume,hC,he]
  have ht : ∑ j, ∑ l, X.G.w j * X.G.w l * X.G.C i j^2 * X.G.C j l^2 * X.G.C l i^2 =
      X.ε^6 * ∑ x, ∑ y, P x^2*P (y-x)^2*P y^2 := by
    rw [← e.sum_comp (fun x => ∑ y, P x^2*P (y-x)^2*P y^2),Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e.sum_comp (fun y => P (e j)^2*P (y-e j)^2*P y^2),Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h5 : e l - e j = Dyadic.place X.label j - Dyadic.place X.label l := by
      rw [he,he]; abel
    rw [X.cubic.volume,X.cubic.volume,h5,← X.G.sym l i,hC i j,hC j l,hC i l,he,he]
    ring
  have hg : Dyadic.gap X.ε (0 : Rectangular.Cell (2*X.m) (2*X.m) (2*X.m)) =
      X.G.C i i - X.E.γ := by
    rw [hC,sub_self,h1]
    unfold Dyadic.gap
    congr 2
    simp only [Rectangular.lift,Rectangular.axis]
    simp
  have e3 : ∑' v, Rectangular.green X.ε v^3 = ∑' z, Dyadic.lat X.ε z^3 := torus_lattice X.ε (·^3)
  have e4 : ∑' v, Rectangular.green X.ε v^4 = ∑' z, Dyadic.lat X.ε z^4 := torus_lattice X.ε (·^4)
  funext j
  unfold number torusRow
  rw [hg]
  fin_cases j
  · rfl
  · change ∑ j, X.G.w j * X.G.C i j^3 - X.E.j = _
    rw [hs (·^3),h2,e3]
    rfl
  · change ∑ j, X.G.w j * X.G.C i j^4 - X.E.h - 4*(X.G.C i i - X.E.γ)*X.E.j = _
    rw [hs (·^4),h2,h3,e3,e4]
    rfl
  · change X.E.tri - ∑ j, ∑ l, X.G.w j * X.G.w l * X.G.C i j^2 * X.G.C j l^2 * X.G.C l i^2 = _
    rw [ht,h4,torus_lattice_triangle]
    rfl

theorem torus_refining {X : ℕ → TorusAt H} (hX : Tendsto (fun n => (X n).ε) atTop (𝓝 0)) :
    Dyadic.Refining H (fun n => 2*(X n).m) fun n => (X n).ε :=
  ⟨fun n => ⟨by have := (X n).cubic.two; omega,(X n).cubic.step,(X n).side⟩,hX⟩

/-- The four numbers converge for every side. -/
theorem torus_numbers (hH : 0 < H) : ∃ s : Fin 4 → ℝ, TorusNumbers H s := by
  obtain ⟨c₃,c₄,h34⟩ := Short.rows_limit hH
  obtain ⟨t,ht⟩ := Short.triangle_limit hH
  refine ⟨![Dyadic.gapLimit H 0,c₃,c₄,t],fun X hX => ?_⟩
  have hN (n : ℕ) : NeZero (2*(X n).m) := Dyadic.nonzero (X n).cubic
  have hr := torus_refining hX
  refine ⟨fun n => torusRow (2*(X n).m) (X n).ε,fun n i => (X n).number_eq hH i,fun j => ?_⟩
  have h1 := h34 hr
  fin_cases j
  · exact Short.corner_point hH hr
  · exact h1.1
  · exact h1.2
  · exact ht hr

end Ordered.Profile.Built
end
