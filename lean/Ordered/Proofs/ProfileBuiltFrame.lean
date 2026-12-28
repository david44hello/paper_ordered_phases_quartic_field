-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.CylinderData
public import Ordered.Proofs.LatitudeGeoAssembly

/-! Concrete descriptions of the finite graphs in the pressure comparison: the massive Gaussian of given conductances, the infinite lattice rows, the cubic torus, the folded graph as a Cartesian law, and the conformal change of the ring graph. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField


/-- Mass one plus the kinetic energy. Each pair is counted twice in the double sum. -/
def quadratic {ι : Type} [Fintype ι] (w : ι → ℝ) (J : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, w i * x i^2 + (∑ i, ∑ j, J i j * (x i - x j)^2) / 2) / 2

/-- The free law is the centered Gaussian of volumes w and conductances J. -/
structure Free {k : ℕ} (G : Collars.Grid (Fin k)) (J : Fin k → Fin k → ℝ) : Prop where
  prob : IsProbabilityMeasure G.μ
  positive : ∀ i, 0 < G.w i
  symm : ∀ i j, J j i = J i j
  nonneg : ∀ i j, 0 ≤ J i j
  density : ∃ z : ℝ≥0∞, G.μ = z • volume.withDensity
    (fun x => ENNReal.ofReal (Real.exp (-quadratic G.w J x)))
  cov : ∀ i j, G.C i j = ∫ x, x i * x j ∂G.μ

/-- The Green function of the infinite cubic lattice of any spacing and squared mass q. -/
structure IsMassive (q ε : ℝ) (g : QuarticField.Site → ℝ) : Prop where
  summable : Summable g
  nonneg : ∀ z, 0 ≤ g z
  equation : ∀ z, q * g z + ε^(-2:ℤ) * ∑ d : Fin 3,
    (2*g z - g (z + Pi.single d 1) - g (z - Pi.single d 1)) = if z = 0 then ε^(-3:ℤ) else 0

abbrev IsGreen := IsMassive 1

/-- The four local rows of the infinite lattice. -/
def rowsOf (ε : ℝ) (g : QuarticField.Site → ℝ) : Reference where
  γ := g 0
  j := ε^3 * ∑' z, g z^3
  h := ε^3 * ∑' z, g z^4
  tri := ε^6 * ∑' z, ∑' y, g z^2 * g (y-z)^2 * g y^2

/-- The two continuum constants of the change from mass 1/p to mass one. -/
def FlatRows (h tri : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → Tendsto ε atTop (𝓝 0) →
  ∀ e m : ℕ → QuarticField.Site → ℝ, (∀ i, IsGreen (ε i) (e i)) →
    (∀ i, IsMassive (p^(-2:ℤ)) (ε i) (m i)) →
    let E := fun i => rowsOf (ε i) (e i)
    let M := fun i => rowsOf (ε i) (m i)
    Tendsto (fun i => (E i).h - (M i).h - 4*((E i).γ - (M i).γ)*(M i).j) atTop (𝓝 (h p)) ∧
      Tendsto (fun i => (M i).tri - (E i).tri) atTop (𝓝 (tri p))

/-- Nearest neighbours on the discrete torus. -/
def Near {N : ℕ} (x y : Collars.Site N) : Prop :=
  ∃ d : Fin 3, y = x + Pi.single d 1 ∨ y = x - Pi.single d 1

open scoped Classical in
/-- The cubic torus with 2m sites of spacing ε per direction. -/
structure CubicTorus {k : ℕ} (G : Collars.Grid (Fin k)) (E : Reference) (m : ℕ)
    (label : Fin k ≃ Collars.Site (2*m)) (ε : ℝ) : Prop where
  two : 2 ≤ m
  step : 0 < ε
  volume : ∀ i, G.w i = ε^3
  free : Free G (fun i j => if Near (label i) (label j) then ε else 0)
  rows : ∃ g, IsGreen ε g ∧ E = rowsOf ε g

/-- The limit of the relative pressure along every sequence of cubic tori of side H.
The bare mass may be any sequence with the right limit. -/
def FlatPressure (lam mu : ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → ∀ q b : ℕ → ℝ, ∀ a : ℝ, 0 < a → (∀ i, 0 < q i) → Tendsto q atTop (𝓝 a) →
  Tendsto b atTop (𝓝 (dFlat lam mu a/2)) →
  ∀ (k m : ℕ → ℕ) (ε : ℕ → ℝ) (G : ∀ i, Collars.Grid (Fin (k i))) (E : ℕ → Reference)
    (label : ∀ i, Fin (k i) ≃ Collars.Site (2*m i)),
    (∀ i, CubicTorus (G i) (E i) (m i) (label i) (ε i)) → (∀ i, ((2*m i:ℕ):ℝ) * ε i = H) →
    Tendsto ε atTop (𝓝 0) →
    Tendsto (fun i => ((G i).homogeneousLog (E i) (lam*q i) (b i) -
      (G i).homogeneousLog (E i) lam (dFlat lam mu 1/2)) / H^3) atTop (𝓝 (P H a))

/-- A dilation of cubic tori. The large torus has mass one and spacing ε, the reference M has mass
1/p there, and the small torus has spacing ε/p. -/
structure Dilated {H p : ℝ} (D : Dilation H p) (m : ℕ) (ε : ℝ) : Prop where
  side : ((2*m:ℕ):ℝ) * ε = H
  tori : ∃ label : Fin D.n ≃ Collars.Site (2*m), CubicTorus D.big D.E m label ε ∧
    CubicTorus D.small (D.M.dilate p) m label (ε/p)
  mass : ∃ g, IsMassive (p^(-2:ℤ)) ε g ∧ D.M = rowsOf ε g

/-- A dyadic torus centered at the origin, on the sites of the lattice used in the folded graph. -/
structure Dyadic {H : ℝ} {D : Dilation H 1} (T : Torus D) (n : ℕ) : Prop where
  step : T.ε = QuarticField.mesh n
  torus : CubicTorus D.big D.E T.m T.label T.ε
  pos : ∀ i k, T.pos i k = ((i k).valMinAbs : ℝ) * QuarticField.mesh n

/-- Width of the smoothing in the comparison of pressures. It is small against
the distance 1/4 at which the exact charts begin. -/
def width : ℝ := 1/100
theorem width_pos : 0 < width := by norm_num [width]

section Physical
variable (P : Charts.Physical) {v : E} (a : Motion.Axes v)
theorem width_small : 20*width < P.period :=
  lt_of_lt_of_le (by norm_num [width]) P.period_lower
def factor : Charts.Factor P := P.smoothFactor width width_pos (width_small P)

/-- The free part, the charts and the exterior coupling of the Cartesian law on a folded graph.
Only the bare exterior mass is left open. -/
structure FoldedLaw {n : ℕ} {c : ℝ} (Y : P.Folded a (factor P) n c)
    (C : Cartesian P.R P.lam P.mu) : Prop where
  label : ∃ e : Fin C.n ≃ Y.I, (∀ i, C.G.w i = Y.G.w (e i)) ∧
    Free C.G (fun i j => Y.G.c (e i) (e j)) ∧
    (∀ i, i ∈ C.zone ↔ ‖Charts.Physical.lattice n (Y.site (e i))‖ ∈ Ioo (P.R+1/4) (5*P.R-1/4)) ∧
    (∀ i, C.time i = Y.time (e i)) ∧ ∀ i, C.exterior i = Y.quartic (e i)
  rows : ∃ g, IsGreen (QuarticField.mesh n) g ∧ C.E =
    let r := rowsOf (QuarticField.mesh n) g
    ⟨r.γ,r.j,r.h,r.tri⟩

/-- The change of metric on the ring graph, with the smooth factor sampled at the ring times. -/
structure RingLaw {Q : Ring P.R P.lam} (Z : Q.Conformal) : Prop where
  factor : ∀ i, Z.f i = (factor P).f (Q.time i)
  free : ∃ J, Free Q.G J ∧ Free Z.G (fun i j => Real.sqrt (Z.f i * Z.f j) * J i j)

/-- The metric data of a cylinder kernel. -/
abbrev metric {R lam : ℝ} {B : Budget} (K : Kernel R B) (hl : 0 < lam) (mu : ℝ) :
    Charts.Physical := ⟨R,lam,mu,K.K.BR1,K.K.JR1,K.K.hR,hl⟩

end Physical

end Ordered.Profile.Built
end
