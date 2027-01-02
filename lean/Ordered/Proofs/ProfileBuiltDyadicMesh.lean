-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltMatchFree
public import Ordered.Proofs.ProfileBuiltCubes
public import Ordered.Proofs.ProfileBuiltCubesGreen

/-! The cubic torus as a graph of the scale process. Its heat kernel is the product of three circles, its covariance is the periodic Green function of the box, and a constant prescription has a constant residual. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Thermal ScaleEvolution Charts

/-- Relabel a heat semigroup. -/
theorem dyadic_transport {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : J ≃ I) {G : Mesh J} (hG : G.Valid)
    {ω : I → ℝ} {L : I → I → ℝ} {p : ℝ → I → I → ℝ} {A : ℝ} (h : MarkovHeatSemigroup ω L p A)
    (hw : ∀ i, G.w i = ω (e i)) (hL : ∀ (f : I → ℝ) i, G.lap (f ∘ e) i = matAct L f (e i)) :
    (∀ s i j, G.kernel s i j = p s (e j) (e i)) ∧ MarkovHeatSemigroup G.w G.matrix G.kernel A := by
  have hk (s i j) : G.kernel s i j = p s (e j) (e i) := by
    let u (r : ℝ) (z : J) := p r (e z) (e i)
    have hu : ∀ r z, HasDerivAt (fun a => u a z) (-G.lap (u r) z) r := by
      intro r z
      have hd := h.hasDeriv (e z) (e i) r
      rwa [← hL (fun x => p r x (e i)) z] at hd
    have h0 : u 0 = G.delta i := by
      funext z
      simp only [u,h.p_zero,Mesh.delta,e.injective.eq_iff,hw]
    have hs := hG.flow_unique u hu s j
    rw [h0] at hs
    exact hs.symm
  refine ⟨hk,⟨hG.pos,hG.graph,h.hA₀,G.kernel_zero,fun _ ht => hG.kernel_nn ht,
    fun t _ => hG.kernel_symm t,fun t _ => hG.kernel_mass t,fun s _ t _ => hG.kernel_semi s t,
    hG.kernel_deriv,fun s hs i j => ?_⟩⟩
  rw [hk]
  exact h.heat_bound s hs _ _

namespace Dyadic

section Box
variable {N : ℕ} [NeZero N] {ε : ℝ}

theorem box_heat (hN : 2 ≤ N) (he : 0 < ε) (hp : 1 ≤ (N:ℝ)*ε) :
    MarkovHeatSemigroup (prodWeight N ε (prodWeight N ε (fun _ : ZMod N => ε)))
      (Box.matrix N N N ε) (Rectangular.kernel (N := N) (M := N) (L := N) ε) (4*16*512) :=
  prodHeat_is_MarkovHeatSemigroup (Varying.long_heat hN he hp)
    (Spatial.rectangle hN hN he hp hp).heat

theorem translation (he : 0 < ε) (x y : Rectangular.Cell N N N) :
    freeResolvent (Rectangular.kernel ε) 1 x y = Rectangular.periodic ε (y-x) := by
  unfold Rectangular.periodic freeResolvent
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [Rectangular.kernel,prodHeat,Prod.fst_zero,Prod.snd_zero,Prod.fst_sub,Prod.snd_sub]
  rw [LineWalk.shift he t x.1 y.1,LineWalk.shift he t x.2.1 y.2.1,LineWalk.shift he t x.2.2 y.2.2]

end Box

variable {k m : ℕ} {G : Collars.Grid (Fin k)} {E : Reference}
  {label : Fin k ≃ Collars.Site (2*m)} {ε : ℝ}

def mesh (G : Collars.Grid (Fin k)) (label : Fin k ≃ Collars.Site (2*m)) (ε : ℝ) : Mesh (Fin k) :=
  ⟨G.w,fun i j => if Near (label i) (label j) then ε else 0⟩

def place (label : Fin k ≃ Collars.Site (2*m)) : Fin k ≃ Rectangular.Cell (2*m) (2*m) (2*m) :=
  label.trans (cubesCell (2*m)).symm

theorem near_place (label : Fin k ≃ Collars.Site (2*m)) (i j : Fin k) :
    Near ![(place label i).1,(place label i).2.1,(place label i).2.2]
      ![(place label j).1,(place label j).2.1,(place label j).2.2] ↔ Near (label i) (label j) := by
  have h (i : Fin k) : ![(place label i).1,(place label i).2.1,(place label i).2.2] = label i :=
    (cubesCell (2*m)).apply_symm_apply (label i)
  rw [h,h]

variable (T : CubicTorus G E m label ε)
include T

theorem nonzero : NeZero (2*m) := ⟨by have := T.two; omega⟩

theorem valid : (mesh G label ε).Valid :=
  ⟨T.free.positive,fun i j => T.free.symm i j,T.free.nonneg⟩

variable [NeZero (2*m)]

theorem lap (hp : 1 ≤ ((2*m:ℕ):ℝ)*ε) (f : Rectangular.Cell (2*m) (2*m) (2*m) → ℝ) (i : Fin k) :
    (mesh G label ε).lap (f ∘ place label) i = matAct (Box.matrix (2*m) (2*m) (2*m) ε) f (place label i) := by
  have hm := T.two
  have he := T.step
  have hN : 2 ≤ 2*m := by omega
  let e := place label
  have hr : ∑ y, Box.matrix (2*m) (2*m) (2*m) ε (e i) y = 0 := by
    have hL : GraphLaplacian (prodWeight (2*m) ε (prodWeight (2*m) ε (fun _ : ZMod (2*m) => ε)))
        (Box.matrix (2*m) (2*m) (2*m) ε) :=
      (box_heat hN he hp).hL
    exact hL.row_sum_zero _
  have h₁ : matAct (Box.matrix (2*m) (2*m) (2*m) ε) f (e i) =
      ∑ j, Box.matrix (2*m) (2*m) (2*m) ε (e i) (e j) * (f (e j) - f (e i)) := by
    rw [e.sum_comp (fun y => Box.matrix (2*m) (2*m) (2*m) ε (e i) y * (f y - f (e i)))]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hr,zero_mul,sub_zero]
    rfl
  rw [h₁]
  unfold Mesh.lap
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j; simp [e]
  · have hc := cubes_matrix (N := 2*m) (by omega) he (e i) (e j) (e.injective.ne hij)
    rw [if_congr (near_place label i j) rfl rfl] at hc
    have hb : Box.matrix (2*m) (2*m) (2*m) ε (e i) (e j) =
        -(if Near (label i) (label j) then ε else 0)/ε^3 := by
      rw [← hc]; field_simp
    rw [hb]
    simp only [mesh,T.volume,Function.comp_apply]
    ring

theorem heat (hp : 1 ≤ ((2*m:ℕ):ℝ)*ε) :
    (∀ s i j, (mesh G label ε).kernel s i j =
      Rectangular.kernel ε s (place label j) (place label i)) ∧
    MarkovHeatSemigroup (mesh G label ε).w (mesh G label ε).matrix (mesh G label ε).kernel (4*16*512) := by
  have hm := T.two
  refine dyadic_transport (place label) (valid T) (box_heat (by omega) T.step hp) (fun i => ?_) (lap T hp)
  change G.w i = ε*(ε*ε)
  rw [T.volume]
  ring

theorem total : ∑ i, G.w i = (((2*m:ℕ):ℝ)*ε)^3 := by
  have hc : (Fintype.card (Fin k) : ℝ) = ((2*m:ℕ):ℝ)^3 := by
    rw [Fintype.card_congr label]
    simp [Collars.Site,ZMod.card]
  simp only [T.volume,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [hc]
  ring

/-- The data of the scale process for constant coefficients. -/
def data (hp : 1 ≤ ((2*m:ℕ):ℝ)*ε) {κ r d b : ℝ} (hb : 0 < b) (h₁ : b ≤ κ) (h₂ : κ ≤ d)
    (h₃ : |r| ≤ d) (h₄ : (((2*m:ℕ):ℝ)*ε)^3 ≤ d) : Physical.Data (Fin k) d (4*16*512) b where
  G := mesh G label ε
  valid := valid T
  heat := by convert (heat T hp).2
  k _ := κ
  residual _ := r
  lower := hb
  lam _ := h₁
  upper _ := h₂
  mass _ := h₃
  vol := (total T).trans_le h₄
  energy := by
    have h0 := (abs_nonneg r).trans h₃
    simpa [Mesh.energy,Mesh.form] using h0

theorem covariance (hp : 1 ≤ ((2*m:ℕ):ℝ)*ε) (i j : Fin k) :
    G.C i j = Rectangular.periodic ε (place label i - place label j) := by
  have hd : (((2*m:ℕ):ℝ)*ε)^3 ≤ max 1 ((((2*m:ℕ):ℝ)*ε)^3) := le_max_right _ _
  let D := data T hp (κ := 1) (r := 0) one_pos le_rfl (le_max_left 1 _)
    (by rw [abs_zero]; exact zero_le_one.trans (le_max_left _ _)) hd
  have h := (match_free T.free D rfl (fun _ _ _ => rfl)).2
  rw [h]
  change (valid T).C i j = _
  rw [← (valid T).free_eq (heat T hp).2,← translation T.step]
  unfold freeResolvent
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  exact congrArg (Real.exp (-1*s) * ·) ((heat T hp).1 s i j)

theorem row_sum (hp : 1 ≤ ((2*m:ℕ):ℝ)*ε) (F : ℝ → ℝ) (i : Fin k) :
    ∑ j, G.w j * F (G.C i j) = ε^3 * ∑ x, F (Rectangular.periodic (N := 2*m) (M := 2*m) (L := 2*m) ε x) := by
  rw [← ((place label).trans (Equiv.subLeft (place label i))).sum_comp
    (fun x => F (Rectangular.periodic ε x)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T.volume,covariance T hp]
  rfl

omit T in
/-- The green function of the reference is the one of the boxes. -/
theorem reference (T : CubicTorus G E m label ε) :
    E.γ = Rectangular.green ε 0 ∧ E.j = ε^3 * ∑' v, Rectangular.green ε v^3 ∧
      E.h = ε^3 * ∑' v, Rectangular.green ε v^4 ∧
      E.tri = ε^6 * ∑' v, ∑' w, Rectangular.green ε v^2 * Rectangular.green ε (w-v)^2 *
        Rectangular.green ε w^2 := by
  obtain ⟨g,hg,he⟩ := T.rows
  have h : g = fun z => Rectangular.green ε (z 0,z 1,z 2) :=
    (cubes_unique T.step hg).trans (cubes_unique T.step (cubes_rect T.step)).symm
  have h' (z) : g z = Rectangular.green ε (cubesTriple z) := congrFun h z
  have hs (x y : QuarticField.Site) : cubesTriple (x-y) = cubesTriple x - cubesTriple y := rfl
  subst E
  refine ⟨h' 0,?_,?_,?_⟩
  · simp only [rowsOf,h']
    rw [cubesTriple.tsum_eq (fun v => Rectangular.green ε v^3)]
  · simp only [rowsOf,h']
    rw [cubesTriple.tsum_eq (fun v => Rectangular.green ε v^4)]
  · simp only [rowsOf,h',hs]
    rw [← cubesTriple.tsum_eq (fun v => ∑' w, Rectangular.green ε v^2 *
      Rectangular.green ε (w-v)^2 * Rectangular.green ε w^2)]
    congr 1
    refine tsum_congr fun z => ?_
    exact cubesTriple.tsum_eq (fun w => Rectangular.green ε (cubesTriple z)^2 *
      Rectangular.green ε (w-cubesTriple z)^2 * Rectangular.green ε w^2)

end Dyadic
end Ordered.Profile.Built
end
