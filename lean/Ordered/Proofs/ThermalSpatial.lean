-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeHeatSpatial
public import Ordered.Proofs.LongitudeModes

/-! The latitude computation and the Gaussian slice use different
enumerations of the same spatial sites. Both normalizations are density
normalizations with respect to cell volume. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Real
namespace Ordered.Thermal

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {w : I → ℝ} {w' : J → ℝ} {A B : ℝ} {L : J → J → ℝ} {p : ℝ → J → J → ℝ}

theorem SpatialGraphHeat.transport (h : SpatialGraphHeat w' L p A) (e : I ≃ J)
    (hw : ∀ i, w i = w' (e i)) (hc : A ≤ B) :
    SpatialGraphHeat w (fun i j => L (e i) (e j)) (fun t i j => p t (e i) (e j)) B where
  hw i := (hw i).symm ▸ h.hw (e i)
  hLx := {
    symm := fun i j => by rw [hw,hw,h.hLx.symm]
    off_diag_nonpos := fun i j hij => h.hLx.off_diag_nonpos _ _ (e.injective.ne hij)
    row_sum_zero := fun i => (e.sum_comp (L (e i))).trans (h.hLx.row_sum_zero _)
  }
  hC₀ := h.hC₀.trans_le hc
  p_zero i j := by simp only [h.p_zero,e.injective.eq_iff,hw]
  nonneg t ht i j := h.nonneg t ht _ _
  symm t ht i j := h.symm t ht _ _
  markov t ht i := by
    simp only [hw]
    exact (e.sum_comp (fun j => w' j * p t (e i) j)).trans (h.markov t ht _)
  semi t ht u hu i j := by
    simp only [hw]
    exact (e.sum_comp (fun k => w' k * p t (e i) k * p u k (e j))).trans (h.semi t ht u hu _ _)
  hasDeriv i j t := by
    have he := e.sum_comp (fun k => L (e i) k * p t k (e j))
    unfold matAct
    rw [he]
    exact h.hasDeriv (e i) (e j) t
  heat_bound t ht i j := (h.heat_bound t ht _ _).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

open Ordered.Charts

/-- A spatial graph with its heat semigroup. The two concrete shapes
used below are the latitude graph and the rectangular torus. -/
structure Spatial (w : I → ℝ) (B : ℝ) where
  lap : I → I → ℝ
  kernel : ℝ → I → I → ℝ
  heat : SpatialGraphHeat w lap kernel B

namespace Spatial

open Ordered.Longitude

variable {T E : Type} [MeasurableSpace T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {R b : ℝ} (G : Rings T (Fin n) E) (M : Meridian E)

def of_grid (g : Grid b R) (hR : 1 ≤ R) (hn : 2 ≤ n)
    (hw : ∀ i, G.w i = latitudeCellWeight R n i) (hB : Latitude.spatialConstant ≤ B) :
    Spatial (G.slice M g).weight B :=
  letI : NeZero g.m := ⟨g.hm.ne'⟩
  let e := Equiv.prodCongr (Equiv.refl (Fin n)) (ZMod.finEquiv g.m).toEquiv
  { lap := fun i j => (Latitude.sphere R n g.m).matrix (e i) (e j)
    kernel := fun t i j => (Latitude.sphere R n g.m).kernel t (e i) (e j)
    heat := (Latitude.thermal_spatial hR hn g.m).transport e
      (fun i => by simp [Rings.slice,hw,mul_comm,e]) hB }

end Spatial
end Ordered.Thermal
end
