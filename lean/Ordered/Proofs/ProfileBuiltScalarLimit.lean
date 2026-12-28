-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame
public import Ordered.Proofs.ProfileBuiltScalarCube
public import Ordered.Proofs.ProfileBuiltFlatRowsValues

/-! The regular values of the common kernel against the line and against the lattice, taken with one exclusion, differ by the four constants of the two charts. So the two scalar shifts differ by the chart shift, whatever the common kernel is. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField FiniteParts.Flux

variable {R lam mu : ℝ}

/-- The four channels in terms of the regular values: diagonal d, fourth row H, triangle T. -/
def amount (k b d H T : ℝ) : ℝ := -3*k*d^2 - b*d + 12*k^2*H + 288*k^3*T

theorem scalar_amount (K C : LocalRows) (k b : ℝ) : scalarTransport K C k b =
    amount k b (C.γ-K.γ) (C.h-K.h-4*(C.γ-K.γ)*K.j) (K.t-C.t) := rfl

variable {F G : LocalRows} (L : Lattices lam mu) (J : CylinderCurvatureKernelBounds F G R)
    (K : Resolution R)

/-- The relative rows of the cylinder data are the ones of the resolution. -/
structure ScalarBase : Prop where
  diag : J.BR1 = K.B
  cube : J.JR1 = K.J
  fourth : G.h - F.h - 4*K.B*F.j = K.fourthRow
  triangle : F.t - G.t = K.triangleRow

variable {L J K}

theorem scalar_base {B : Budget} (hB : withConstants B = B) (cylinder : Cylinder R) :
    ScalarBase (cylinder.forBudget B hB).K cylinder.K := by
  have key (B' : Budget) (h : withConstants B = B') :
      ScalarBase (cast (congrArg (Kernel R) h) (cylinder.kernel B)).K cylinder.K := by
    subst h
    exact ⟨rfl,rfl,by simp [Cylinder.kernel,Resolution.shifted,baseRows],
      by simp [Cylinder.kernel,Resolution.shifted,baseRows]⟩
  exact key B hB

/-- The fourth rows of the two references, with their diagonal corrections. -/
theorem scalar_four_gap (hF : FlatRows L.h L.tri) {p : ℝ} (hp : 0 < p) {r : ℝ → ℝ} {d d' H H' : ℝ}
    (hd : d' = d - K.B/p - (1/p-1)/(4*π))
    (h : Tendsto (fun η => r η - line4 K η/p - 4*d*line3 K η) (𝓝[>] 0) (𝓝 H))
    (h' : Tendsto (fun η => r η - yuk4 (p*η) - 4*d'*yuk3 (p*η)) (𝓝[>] 0) (𝓝 H')) :
    H - H' = L.h p + K.fourthRow/p + 4*d'*(-log p/(16*π^2)) + 4*(d-K.B/p)*K.J := by
  refine tendsto_nhds_unique (h.sub h') ?_
  have h1 := ((flat_values hF hp).1.add ((scalar_four_limit K).div_const p)).add
    ((yuk3_dilate hp).const_mul (4*d'))
  have h2 := h1.add ((scalar_cube_limit K).const_mul (4*(d-K.B/p)))
  refine h2.congr fun η => ?_
  rw [hd]
  ring

theorem scalar_tri_gap (hF : FlatRows L.h L.tri) {p : ℝ} (hp : 0 < p) {r : ℝ → ℝ} {T T' : ℝ}
    (h : Tendsto (fun η => lineTri K η - r η) (𝓝[>] 0) (𝓝 T))
    (h' : Tendsto (fun η => yukTri (p*η) - r η) (𝓝[>] 0) (𝓝 T')) :
    T - T' = K.triangleRow + L.tri p := by
  refine tendsto_nhds_unique (h.sub h') (((scalar_tri_limit K).add (flat_values hF hp).2).congr fun η => ?_)
  ring

/-- The identity of the two limits at one point. -/
theorem scalar_point (hF : FlatRows L.h L.tri) (hJ : ScalarBase J K) {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    {r₄ r₃ : ℝ → ℝ} {d d' H H' T T' : ℝ}
    (hd : d' = d - K.B/p - (1/p-1)/(4*π))
    (h : Tendsto (fun η => r₄ η - line4 K η/p - 4*d*line3 K η) (𝓝[>] 0) (𝓝 H))
    (h' : Tendsto (fun η => r₄ η - yuk4 (p*η) - 4*d'*yuk3 (p*η)) (𝓝[>] 0) (𝓝 H'))
    (ht : Tendsto (fun η => lineTri K η - r₃ η) (𝓝[>] 0) (𝓝 T))
    (ht' : Tendsto (fun η => yukTri (p*η) - r₃ η) (𝓝[>] 0) (𝓝 T')) :
    amount (lam*a/p) (exactChartB R lam mu J.BR1 J.JR1 p a) d H T -
      amount (lam*(a/p)) (dFlat lam mu (a/p)/2) d' H' T' = chartShift L J p a := by
  have e₁ := scalar_four_gap hF hp hd h h'
  have e₂ := scalar_tri_gap hF hp ht ht'
  let M := physicalRows F p
  let C : LocalRows := ⟨M.γ+d,0,M.h+4*d*M.j+H,M.t-T⟩
  rw [← common_cancel L J C hp ha,scalar_amount,scalar_amount]
  have g₁ := J.hdiag
  have g₂ := J.hcube
  have g₃ := hJ.fourth
  have g₄ := hJ.triangle
  rw [hJ.diag] at g₁
  rw [hJ.cube] at g₂
  have k₁ : C.γ - M.γ = d := by simp [C]
  have k₂ : C.h - M.h - 4*d*M.j = H := by simp only [C]; ring
  have k₃ : M.t - C.t = T := by simp only [C]; ring
  have k₄ : C.γ - (euclidean L G p).γ = d' := by
    simp only [C,M,euclidean,physicalRows]
    rw [hd,← g₁]
    ring
  have k₅ : C.h - (euclidean L G p).h - 4*d'*(euclidean L G p).j = H' := by
    simp only [C,M,euclidean,physicalRows]
    have e : G.h = F.h + 4*K.B*F.j + K.fourthRow := by linarith
    have e' : G.j = F.j + K.J := by linarith
    rw [show H = H' + (L.h p + K.fourthRow/p + 4*d'*(-log p/(16*π^2)) + 4*(d-K.B/p)*K.J) by linarith,
      e,e',hd]
    ring
  have k₆ : (euclidean L G p).t - C.t = T' := by
    simp only [C,M,euclidean,physicalRows]
    linarith
  rw [k₄,k₅,k₆]
  change _ = amount _ _ (C.γ-M.γ) (C.h-M.h-4*(C.γ-M.γ)*M.j) (M.t-C.t) - _
  rw [k₁,k₂,k₃]

end Ordered.Profile.Built
end
