-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.BulkGrid
public import Ordered.Proofs.BulkDiagonal

/-! The graph at the physical profile. The coefficients below specialize
(match:cubic) to a = p, with k = λ and d∞(1) = μ. They determine an
actual finite Gibbs law, its physical smears, and the local diagonal
bound from free data alone. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.Bulk

variable {I : Type} [Fintype I] {p : Parameters} {n : ℕ} {D : Finset Site}
  {J : I → I → ℝ} {ref : Scale.Graph I} {v z d : ℝ}

/-- Twice b in the notation of (sc:action). The reference infinite
cubic row uses mesh-volume weights, not graph-volume weights. -/
def remainder (p : Parameters) (n : ℕ) (ref : Scale.Graph I) (i : I) :=
  p.mass + 12 * p.coupling * (ref.C i i - green n 0) +
    96 * (p.coupling ^ 2 * mesh n ^ 3 * (∑' x : Site, green n x ^ 3) -
      p.coupling * Scale.single ref.w (fun j => ref.lam j * ref.C i j ^ 3))

/-- The finite graph data to be supplied by the exact-chart construction.
There is no restriction on the exterior remainders. -/
structure Cubic (p : Parameters) (n : ℕ) (D : Finset Site) (J : I → I → ℝ)
    (ref : Scale.Graph I) where
  grid : Grid n D J
  sym : ∀ i j, J i j = J j i
  nonneg : ∀ i j, 0 ≤ J i j
  positive : ∀ i, 0 < ref.w i * ref.lam i
  zero : p.field = 0
  volume : ∀ i : ↥D, ref.w (grid.node i.val) = mesh n ^ 3
  physical : ∀ i : ↥D, ref.lam (grid.node i.val) = p.coupling
  match_mass : ∀ i : ↥D, 2 * ref.b (grid.node i.val) = remainder p n ref (grid.node i.val)

namespace Cubic
variable (a : Cubic p n D J ref)

theorem quadratic (i : ↥D) : bare ref J (a.grid.node i.val) = diagonal p n := by
  rw [bare,a.grid.row_sum i,a.volume i,a.physical i,a.match_mass i]
  unfold remainder QuarticField.diagonal Parameters.bare counterterm
  ring

theorem quartic (i : ↥D) :
    ref.w (a.grid.node i.val) * ref.lam (a.grid.node i.val) = p.coupling * mesh n ^ 3 := by
  rw [a.volume i,a.physical i,mul_comm]

/-- The source is zero and the quadratic and quartic coefficients may
vary across the ambient graph. -/
def graph : Graph p n D where
  I := I
  J := J
  h := 0
  r := bare ref J
  l := fun i => ref.w i * ref.lam i
  sym := a.sym
  pos := a.positive
  d := a.grid.chart a.zero
  quadratic j := by
    obtain ⟨i,rfl⟩ := a.grid.sites.surjective j
    exact a.quadratic i
  quartic j := by
    obtain ⟨i,rfl⟩ := a.grid.sites.surjective j
    exact a.quartic i

theorem ferro : a.graph.Ferromagnetic := ⟨rfl,a.nonneg⟩

def data (heat : ref.HeatBlocks d) (free : Pair.Resolvent J ref.w ref.C)
    (cells : ∀ i, mesh n ^ 3 ≤ v * ref.w i) (lower : ∀ i, 1 ≤ z * ref.lam i) :
    ScaleData a.graph d v z where
  ref := ref
  heat := heat
  ferro := a.ferro
  resolvent := free
  cells := cells
  lower := lower
  quartic _ := rfl
  quadratic _ := rfl

theorem diagonal_bound (hv : 1 ≤ v) (hz : 0 < z)
    (heat : ref.HeatBlocks d) (free : Pair.Resolvent J ref.w ref.C)
    (cells : ∀ i, mesh n ^ 3 ≤ v * ref.w i) (lower : ∀ i, 1 ≤ z * ref.lam i) :
    a.graph.Diagonal (2 * (7/3*(v*d)) + (7*(v*d)+d*z/2)) :=
  (a.data heat free cells lower).diagonal hv hz

/-- Exact uncentered observation in the placed chart. For a test on
the observation annulus this sum already contains the entire support. -/
theorem field_eval (c : E) (φ : I → ℝ) (f : Test) :
    act (LinearIsometryEquiv.refl ℝ E) c (a.graph.smears.lift φ) f =
      mesh n ^ 3 * ∑ i : ↥D, f (point n i.val + coord c) * φ (a.grid.node i.val) := by
  change mesh n ^ 3 * (∑ i : ↥D,
    f (coord (coord.symm (point n i.val) + c)) * φ (a.grid.node i.val)) = _
  simp only [map_add,ContinuousLinearEquiv.apply_symm_apply]

/-- Equivalently integrate against graph volume in the window. -/
theorem volume_eval (c : E) (φ : I → ℝ) (f : Test) :
    act (LinearIsometryEquiv.refl ℝ E) c (a.graph.smears.lift φ) f =
      ∑ i : ↥D, ref.w (a.grid.node i.val) * f (point n i.val + coord c) *
        φ (a.grid.node i.val) := by
  rw [a.field_eval,Finset.mul_sum]
  simp only [a.volume,mul_assoc]

end Cubic

end Ordered.Bulk
end
