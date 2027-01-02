-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeometry
public import Ordered.Proofs.LatitudeRingHeat
public import Ordered.Proofs.LatitudeCanonicalBands
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! Section 16, the second graph. The whole space is the double of the
annulus R ≤ |z| ≤ 5R. Both copies carry the cubic lattice and the two copies
are joined at the lattice points next to the boundary spheres. There are
no poles and no longitudes in this graph. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology Classical ENNReal ContDiff
namespace Ordered.Charts.Physical
open Profile.Annular.Data (polarArc polar_unit)

variable (P : Physical) {v : E} (a : Motion.Axes v)

/-- The second copy is the arc of reversed time. -/
def arc (x : Coordinates) : Bool := decide (P.period/2 < P.clock x)

def direction (x : Coordinates) : E :=
  a.rotation (AxisCells.rep (2*π) x.2.2) (polarArc (R := P.R) a (AxisCells.rep P.latLength x.2.1))

/-- The Euclidean point of either copy. -/
def place (x : Coordinates) : E := (P.R * P.profile (P.clock x)) • P.direction a x

theorem direction_unit (x : Coordinates) : ‖P.direction a x‖ = 1 := by
  rw [direction,LinearIsometryEquiv.norm_map,polar_unit]

theorem place_norm (x : Coordinates) : ‖P.place a x‖ = P.R * P.profile (P.clock x) := by
  have hp : 0 < P.R * P.profile (P.clock x) := mul_pos P.radius_pos (exp_pos _)
  rw [place,norm_smul,direction_unit,mul_one,Real.norm_of_nonneg hp.le]

def heightTime (b : Bool) (r : ℝ) :=
  if b then P.period - P.R*log (r/P.R) else P.R*log (r/P.R)

/-- The metric on either copy is this factor squared times |dz|². -/
def conformal (F : Factor P) (b : Bool) (z : E) := F.f (P.heightTime b ‖z‖) * P.R / ‖z‖

def shell : Set E := {z | ‖z‖ ∈ Icc P.R (5*P.R)}
def zoneSet : Set Coordinates := {x | P.profile (P.clock x) ∈ Ioo (8/5:ℝ) 4 ∧ P.clock x < P.period/2}

def lattice (n : ℕ) (z : Site) : E := coord.symm (point n z)

/-- The cubic mesh of spacing `mesh n` on both copies, with exact volumes. -/
structure Folded (F : Factor P) (n : ℕ) (C : ℝ) where
  I : Type
  [finite : Fintype I]
  G : Mesh I
  valid : G.Valid
  cells : Cells (P.coordMeasure F) G
  exact : ∀ i, cells.density i = 1
  site : I → Site
  copy : I → Bool
  inj : Function.Injective fun i => (site i,copy i)
  member : ∀ z b, (∃ i, site i = z ∧ copy i = b) ↔ lattice n z ∈ P.shell
  near : ∀ x, ‖P.place a x - lattice n (site (cells.site x))‖ ≤ 2*mesh n
  side : ∀ x, copy (cells.site x) = P.arc x
  lower : ∀ i, mesh n ^ 3 ≤ C * G.w i
  upper : ∀ i, G.w i ≤ C * mesh n ^ 3
  same : ∀ i j, copy i = copy j → G.c i j =
    if adj (site i) (site j) then mesh n *
      √(P.conformal F (copy i) (lattice n (site i)) * P.conformal F (copy j) (lattice n (site j)))
    else 0
  cross : ∀ i j, copy i ≠ copy j → G.c i j =
    if site i = site j ∧ ∃ z, adj (site i) z ∧ lattice n z ∉ P.shell then mesh n else 0
  whole : ∀ i, ‖lattice n (site i)‖ ∈ Icc (P.R+4*mesh n) (5*P.R-4*mesh n) →
    ∀ᵐ x ∂P.coordMeasure F, cells.site x = i ↔ P.arc x = copy i ∧
      ∀ k, |P.place a x k - lattice n (site i) k| ≤ mesh n/2

attribute [instance] Folded.finite

namespace Folded
variable {P a} {F : Factor P} {n : ℕ} {C : ℝ} (Y : P.Folded a F n C)

def time (i : Y.I) := P.heightTime (Y.copy i) ‖lattice n (Y.site i)‖
def quartic (i : Y.I) := P.k (P.profile (Y.time i)) (F.f (Y.time i))
def vertex (x : Coordinates) := Y.cells.site x

/-- The heights of all labels lie in the physical range. -/
theorem quartic_range (i : Y.I) : P.profile (Y.time i) ∈ Icc (1:ℝ) 5 := by
  have hm : ‖lattice n (Y.site i)‖ ∈ Icc P.R (5*P.R) := (Y.member _ _).mp ⟨i,rfl,rfl⟩
  have hr := P.radius_pos
  have hq : ‖lattice n (Y.site i)‖ / P.R ∈ Icc (1:ℝ) 5 :=
    ⟨(one_le_div hr).mpr hm.1,(div_le_iff₀ hr).mpr hm.2⟩
  have hlo := log_nonneg hq.1
  have hhi := log_le_log (zero_lt_one.trans_le hq.1) hq.2
  have he : P.profile (Y.time i) = ‖lattice n (Y.site i)‖ / P.R := by
    have h1 := mul_le_mul_of_nonneg_left hhi hr.le
    have h0 := mul_nonneg hr.le hlo
    unfold profile time heightTime
    split
    · rw [min_eq_right (by unfold period; linarith),sub_sub_cancel,
        mul_div_cancel_left₀ _ hr.ne',exp_log (zero_lt_one.trans_le hq.1)]
    · rw [min_eq_left (by unfold period; linarith),
        mul_div_cancel_left₀ _ hr.ne',exp_log (zero_lt_one.trans_le hq.1)]
  rw [he]
  exact hq

/-- Labels at which the bare coefficients are those of the infinite lattice. -/
def Inner (i : Y.I) := Y.copy i = false ∧ ‖lattice n (Y.site i)‖ ∈ Ioo (8/5*P.R) (4*P.R)
def window : Set Coordinates := {x | Y.Inner (Y.vertex x)}

def delta (x : Coordinates) := Y.valid.C (Y.vertex x) (Y.vertex x) - QuarticField.green n 0
def cube (x : Coordinates) := mesh n ^ 3 * (∑' z : Site, QuarticField.green n z ^ 3) -
  Y.G.row Y.valid.C 1 (Y.vertex x)

end Folded

/-- The mass-one resolvent kernel of a heat family. It is finite off a null set. -/
def resolvent {F : Factor P} (S : P.HeatFamily F) (x : Coordinates × Coordinates) :=
  Heat.resolventCut (fun t => (S.kernel t).val) 0 x

/-- Angular part of a test. It is constant on rays, and an eigenfunction on the sphere. -/
structure Angular where
  H : E → ℝ
  κ : ℝ
  nonneg : 0 ≤ κ
  smooth : ContDiffOn ℝ ∞ H {0}ᶜ
  scale : ∀ r > 0, ∀ x, H (r • x) = H x
  eigen : ∀ x ≠ 0, Laplacian.laplacian H x = -κ * H x / ‖x‖^2

def test (χ : ℝ → ℝ) (Y : Angular) (x : Coordinates) := χ (P.clock x) * Y.H (P.direction a x)

/-- One plus the metric Laplacian on a test. -/
def tested (F : Factor P) (χ : ℝ → ℝ) (Y : Angular) (x : Coordinates) :=
  let t := P.clock x
  Y.H (P.direction a x) * (χ t - deriv (fun u => F.f u * deriv χ u) t / F.f t ^ 3 +
    Y.κ * χ t / (P.R^2 * F.f t ^ 2))

/-- All fine ring graphs converge to the heat family. This is the conclusion of `exists_heat`. -/
def RingLimit {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
    (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) : Prop :=
  ∀ (n m N : ℕ → ℕ) [∀ r, NeZero (n r)] [∀ r, NeZero (m r)] [∀ r, NeZero (N r)],
    (∀ r, 2 ≤ n r) → Tendsto n atTop atTop → Tendsto m atTop atTop → Tendsto N atTop atTop →
    P.HeatApproximation hℓ hT n m N S.kernel

/-- The weak equation determines the resolvent of the heat family. -/
def Generates {F : Factor P} (S : P.HeatFamily F) : Prop :=
  ∀ u g : Coordinates → ℝ, MemLp u 2 (P.coordMeasure F) → MemLp g 2 (P.coordMeasure F) →
    (∀ χ : ℝ → ℝ, ContDiff ℝ 3 χ → Function.Periodic χ P.period → ∀ Y : Angular,
      ∫ x, u x * P.tested a F χ Y x ∂P.coordMeasure F =
        ∫ x, g x * P.test a χ Y x ∂P.coordMeasure F) →
    u =ᵐ[P.coordMeasure F] fun x => ∫ y, P.resolvent S (x,y) * g y ∂P.coordMeasure F

/-- Diagonal value of a kernel, by averages in the second variable. -/
def HasDiagonal (μ : Measure Coordinates) (Z : Set Coordinates)
    (u : Coordinates × Coordinates → ℝ) (D : Coordinates → ℝ) : Prop :=
  ∀ᵐ x ∂μ, x ∈ Z → Tendsto (fun r => ⨍ y in Metric.ball x r, u (x,y)) (𝓝[>] 0) (𝓝 (D x))

open FiniteParts.Flux Curvature in
/-- The images of the line kernel of the cylinder. -/
def image (K : Resolution P.R) (m : ℤ) (x y : Coordinates) :=
  let dir := fun x : Coordinates => (⟨P.R • P.direction a x,by
    rw [mem_sphere_zero_iff_norm,norm_smul,P.direction_unit a,mul_one,
      Real.norm_of_nonneg P.radius_pos.le]⟩ : FiniteParts.Sphere3 P.R)
  K.C (P.clock x,dir x) (P.clock y + m*P.period,dir y)

def ringPair (F : Factor P) (K : FiniteParts.Flux.Resolution P.R) (x y : Coordinates) :=
  P.image a K 0 x y / √(F.f (P.clock x) * F.f (P.clock y))

/-- The line cube minus the resolvent cube, in the metric volume. -/
def ringCubic (F : Factor P) (K : FiniteParts.Flux.Resolution P.R) (S : P.HeatFamily F)
    (x y : Coordinates) :=
  (∑' m : ℤ, P.image a K m x y ^ 3) / F.f (P.clock y) ^ 3 - P.resolvent S (x,y) ^ 3

def flatPair (x y : Coordinates) := Curvature.yukawaG ‖P.place a x - P.place a y‖

def flatCubic (F : Factor P) (S : P.HeatFamily F) (x y : Coordinates) :=
  (if P.arc y then 0 else P.flatPair a x y ^ 3 / P.conformal F false (P.place a y) ^ 3) -
    P.resolvent S (x,y) ^ 3

def flatTail (x : Coordinates) := ∫ z in P.shellᶜ, Curvature.yukawaG ‖P.place a x - z‖ ^ 3

end Ordered.Charts.Physical
end
