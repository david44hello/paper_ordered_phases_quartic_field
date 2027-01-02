-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchFree

/-! A finite law whose labels are those of a physical graph is a law on the mesh of this graph, and it inherits the free limits. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open ScaleEvolution Charts

section Relabel
variable {I J : Type} [Fintype I] [Fintype J] {G : Mesh I} {H : Mesh J} {e : I ≃ J}

theorem match_energy_relabel (r : Relabel G H e) (k : J → ℝ) : G.energy (k ∘ e) = H.energy k := by
  unfold Mesh.energy Mesh.form
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · rw [r.off i j h]
    rfl

theorem match_heat_relabel (r : Relabel G H e) (hG : G.Valid) {a : ℝ}
    (h : Thermal.MarkovHeatSemigroup H.w H.matrix H.kernel a) :
    Thermal.MarkovHeatSemigroup G.w G.matrix G.kernel a where
  hω := hG.pos
  hL := hG.graph
  hA₀ := h.hA₀
  p_zero := G.kernel_zero
  nonneg _ ht := hG.kernel_nn ht
  symm t _ := hG.kernel_symm t
  markov t _ := hG.kernel_mass t
  semi s _ t _ := hG.kernel_semi s t
  hasDeriv := hG.kernel_deriv
  heat_bound s hs x y := by
    rw [r.kernel hG]
    exact h.heat_bound s hs (e x) (e y)

end Relabel

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {d a b : ℝ}

/-- The labels of the law D are the vertices of the physical graph H. -/
structure MatchAttached (D : Law) (H : ScaleEvolution.Grid ν d a b) where
  J : Fin D.n → Fin D.n → ℝ
  free : Free D.G J
  e : Fin D.n ≃ H.I
  w : ∀ i, D.G.w i = H.mesh.G.w (e i)
  c : ∀ i j, i ≠ j → J i j = H.mesh.G.c (e i) (e j)
  k : ∀ i, D.k i = H.mesh.k (e i)
  res : ∀ i, 2 * D.res i = H.mesh.residual (e i)

namespace MatchAttached
variable {D : Law} {H : ScaleEvolution.Grid ν d a b} (A : MatchAttached D H)

def mesh : Mesh (Fin D.n) := ⟨D.G.w,A.J⟩

theorem relabel : Relabel A.mesh H.mesh.G A.e := ⟨A.w,A.c⟩

theorem valid : A.mesh.Valid := ⟨A.free.positive,A.free.symm,A.free.nonneg⟩

def data : Physical.Data (Fin D.n) d a b where
  G := A.mesh
  valid := A.valid
  heat := match_heat_relabel A.relabel A.valid H.mesh.heat
  k := H.mesh.k ∘ A.e
  residual := H.mesh.residual ∘ A.e
  lower := H.mesh.lower
  lam i := H.mesh.lam (A.e i)
  upper i := H.mesh.upper (A.e i)
  mass i := H.mesh.mass (A.e i)
  vol := by
    refine le_trans (le_of_eq ?_) H.mesh.vol
    rw [← A.e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => A.w i
  energy := (match_energy_relabel A.relabel H.mesh.k).trans_le H.mesh.energy

def onMesh : D.OnMesh ν d a b where
  data := A.data
  cells := A.relabel.cells H.cells
  reference := by
    have hC := (match_free A.free A.data rfl fun _ _ _ => rfl).2
    have hk : D.k = A.data.k := funext A.k
    have hr : D.res = fun i => A.data.residual i / 2 := funext fun i => by
      change _ = H.mesh.residual (A.e i) / 2
      rw [← A.res i]
      ring
    unfold Law.graph Collars.Grid.graph Physical.Data.graph Mesh.scale
    congr 1
  gaussian := (match_free A.free A.data rfl fun _ _ _ => rfl).1

end MatchAttached

/-- Free limits pass to laws on the same labels. -/
def matchAttached_free {D : ℕ → Law} {H : ℕ → ScaleEvolution.Grid ν d a b}
    (A : ∀ i, MatchAttached (D i) (H i)) {P : ℝ → X × X → ℝ} {lam m : X → ℝ}
    (h : ScaleEvolution.Grid.Free H P lam m) :
    ScaleEvolution.Grid.Free (fun i => (A i).onMesh.grid) P lam m where
  heat := {
    D := h.heat.D
    pos := h.heat.pos
    lower i y := h.heat.lower i ((A i).e y)
    upper i y := h.heat.upper i ((A i).e y)
    densities x := (h.heat.densities x).congr fun i =>
      congrArg (H i).cells.density ((A i).e.apply_symm_apply _).symm
    meas := h.heat.meas
    heat t ht := by
      have he : (fun i => (((A i).onMesh.grid).cells.embedded t).val) =
          fun i => ((H i).cells.embedded t).val :=
        funext fun i => (A i).relabel.embedded (A i).valid (H i).cells t
      rw [he]
      exact h.heat.heat t ht }
  coupling := h.coupling.congr (fun i x => congrArg (H i).mesh.k
    ((A i).e.apply_symm_apply _).symm) (fun _ => rfl)
  residual := h.residual.congr (fun i x => congrArg (fun y => (H i).mesh.residual y / 2)
    ((A i).e.apply_symm_apply _).symm) (fun _ => rfl)

/-- Two sequences attached to graphs with the same free limits are matched. -/
theorem matchAttached_law [IsFiniteMeasure ν] {D D' : ℕ → Law} {H H' : ℕ → ScaleEvolution.Grid ν d a b}
    (A : ∀ i, MatchAttached (D i) (H i)) (A' : ∀ i, MatchAttached (D' i) (H' i))
    {P : ℝ → X × X → ℝ} {lam m : X → ℝ} (hl : Measurable lam) (hm : Measurable m)
    (h : ScaleEvolution.Grid.Free H P lam m) (h' : ScaleEvolution.Grid.Free H' P lam m) :
    Law.Matched D D' :=
  ⟨⟨X,ν,d,a,b,fun i => (A i).onMesh,fun i => (A' i).onMesh,P,lam,m,hl,hm,
    matchAttached_free A h,matchAttached_free A' h'⟩⟩

end Ordered.Profile.Built
end
