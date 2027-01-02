-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltDyadicMesh
public import Ordered.Proofs.ProfileTorus

/-! Cubic tori of a fixed side as one type, their laws with constant coefficients, and the four numbers which compare the torus with the infinite lattice. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature

/-- A cubic torus of side H. -/
structure TorusAt (H : ℝ) where
  k : ℕ
  m : ℕ
  ε : ℝ
  G : Collars.Grid (Fin k)
  E : Reference
  label : Fin k ≃ Collars.Site (2*m)
  cubic : CubicTorus G E m label ε
  side : ((2*m:ℕ):ℝ) * ε = H

namespace TorusAt
variable {H : ℝ} (X : TorusAt H)

def ref : LocalRows := ⟨X.E.γ,X.E.j,X.E.h,X.E.tri⟩

def law (κ b : ℝ) (hκ : 0 < κ) : Law where
  n := X.k
  G := X.G
  probability := X.cubic.free.prob
  rows _ := X.ref
  k _ := κ
  b _ := b
  pos _ := hκ

theorem local_eq (κ b : ℝ) (hκ : 0 < κ) :
    (X.law κ b hκ).localLog = X.G.homogeneousLog X.E κ b := rfl

/-- Diagonal, cube, fourth and triangle row of the torus against the lattice. -/
def number (i : Fin X.k) : Fin 4 → ℝ :=
  let C := graphRows X.G.w X.G.C i
  ![C.γ - X.E.γ, C.j - X.E.j, C.h - X.E.h - 4*(C.γ - X.E.γ)*X.E.j, X.E.tri - C.t]

theorem volume : ∑ i, X.G.w i = H^3 := by
  have := Dyadic.nonzero X.cubic
  rw [Dyadic.total X.cubic,X.side]

theorem shift_eq (κ b : ℝ) (hκ : 0 < κ) {r : Fin 4 → ℝ} (h : ∀ i, X.number i = r) :
    (X.law κ b hκ).shift =
      H^3 * (-3*κ*r 0^2 - b*r 0 + 12*κ^2*r 2 + 288*κ^3*r 3) := by
  rw [← X.volume,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h i]
  change X.G.w i * scalarTransport X.ref (graphRows X.G.w X.G.C i) κ b = _
  simp only [number,scalarTransport,ref]
  simp

theorem residual_eq (κ b : ℝ) (hκ : 0 < κ) {r : Fin 4 → ℝ} (h : ∀ i, X.number i = r)
    (i : Fin X.k) : (X.law κ b hκ).res i = b + 6*κ*r 0 - 48*κ^2*r 1 := by
  rw [Law.residual_eq,← h i]
  change b + 6*κ*(X.G.C i i - X.E.γ) + 48*(κ^2*X.E.j - κ*∑ j, X.G.w j*κ*X.G.C i j^3) = _
  have e : ∑ j, X.G.w j*κ*X.G.C i j^3 = κ * ∑ j, X.G.w j*X.G.C i j^3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  simp only [number,graphRows]
  simp
  ring

/-- One torus for every size. -/
theorem exist (hH : 0 < H) (n : ℕ) : ∃ X : TorusAt H, X.m = n+2 ∧ X.ε = H/((2*(n+2):ℕ):ℝ) := by
  have hz : NeZero (2*(n+2)) := ⟨by omega⟩
  have hp : (0:ℝ) < ((2*(n+2):ℕ):ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hε : 0 < H/((2*(n+2):ℕ):ℝ) := div_pos hH hp
  obtain ⟨G,hG⟩ := cubes_torus (m := n+2) (by omega) hε
    (Fintype.equivFin (Collars.Site (2*(n+2)))).symm
  exact ⟨⟨_,n+2,_,G,_,_,hG,mul_div_cancel₀ _ hp.ne'⟩,rfl,rfl⟩

def standard (hH : 0 < H) (n : ℕ) : TorusAt H := (exist hH n).choose

theorem standard_step (hH : 0 < H) : Tendsto (fun n => (standard hH n).ε) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2*(n+2)) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  exact ((tendsto_const_div_atTop_nhds_zero_nat H).comp h).congr fun n =>
    (exist hH n).choose_spec.2.symm

/-- With a fixed side the size goes to infinity when the spacing goes to zero. -/
theorem size {X : ℕ → TorusAt H} (hH : 0 < H) (h : Tendsto (fun n => (X n).ε) atTop (𝓝 0)) :
    Tendsto (fun n => (X n).m) atTop atTop := by
  have h1 : Tendsto (fun n => (X n).ε) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun n => (X n).cubic.step⟩
  have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (show 0 < H/2 by positivity)
  refine tendsto_natCast_atTop_iff.mp (h2.congr fun n => ?_)
  have h3 := (X n).side
  have h4 := (X n).cubic.step
  push_cast at h3
  simp only [Function.comp_apply]
  field_simp
  linarith

theorem step_eq (X : TorusAt H) : X.ε = H/((2*X.m:ℕ):ℝ) := by
  have := Dyadic.nonzero X.cubic
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne (2*X.m))),mul_comm]
  exact X.side

end TorusAt

/-- A family of values which converges along all parameters has a continuous limit. -/
theorem torus_diagonal {V : ℕ → ℝ → ℝ} {Q : ℝ → ℝ}
    (h : ∀ a : ℝ, 0 < a → ∀ q : ℕ → ℝ, (∀ i, 0 < q i) → Tendsto q atTop (𝓝 a) →
      ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → Tendsto (fun i => V (φ i) (q i)) atTop (𝓝 (Q a))) :
    ContinuousOn Q (Ioi 0) := by
  intro a ha
  refine tendsto_of_seq_tendsto fun q hq => ?_
  obtain ⟨hq1,hq2⟩ := tendsto_nhdsWithin_iff.mp hq
  let q' (i : ℕ) := if 0 < q i then q i else a
  have he : q' =ᶠ[atTop] q := hq2.mono fun i hi => ite_eq_left hi
  have hp (i : ℕ) : 0 < q' i := by
    simp only [q']; split_ifs with hi
    · exact hi
    · exact ha
  have hq' : Tendsto q' atTop (𝓝 a) := hq1.congr' he.symm
  have hex (i : ℕ) : ∃ n, i ≤ n ∧ |V n (q' i) - Q (q' i)| < 1/((i:ℝ)+1) := by
    have h1 := h (q' i) (hp i) (fun _ => q' i) (fun _ => hp i) tendsto_const_nhds id tendsto_id
    have h2 := (Metric.tendsto_nhds.mp h1 (1/((i:ℝ)+1)) (by positivity)).and (eventually_ge_atTop i)
    obtain ⟨n,h3,h4⟩ := h2.exists
    exact ⟨n,h4,h3⟩
  choose φ hφ hV using hex
  have h1 := h a ha q' hp hq' φ (tendsto_atTop_mono hφ tendsto_id)
  have h2 : Tendsto (fun i => V (φ i) (q' i) - Q (q' i)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => (hV i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr' (he.mono fun i hi => ?_)
  simp only [sub_sub_cancel,hi,Function.comp_apply]

end Ordered.Profile.Built
end
