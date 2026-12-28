-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileCurvature
public import Ordered.Proofs.ProfileLaw
public import Ordered.Proofs.ProfileRing
public import Ordered.Proofs.ProfileCharts
public import Ordered.Proofs.ProfileTransport
public import Ordered.Proofs.ProfileGeometry
public import Ordered.Proofs.ProfileTorus
public import Ordered.Proofs.ProfileCut
public import Ordered.Proofs.ProfileDiagonal
public import Ordered.Proofs.ProfileAssembly
public import Ordered.Proofs.CylinderBudget
public import Ordered.Proofs.ProfileBuffer
public import Ordered.Proofs.ProfileStationary
public import Ordered.Proofs.Scale

/-!
# Physical assembly of the pressure comparison

Use the derived vacuum limit to compare the physical grids in the chosen diagonal.

## Interfaces

* `comparisons` constructs exactly `Collars.Comparisons` for the physical
  trace sequence with the line fourth and triangle rows. It chooses
  a dyadic torus side in [16R,32R] and uses one refinement for both
  the constant and the reflected trace at each selected ring count.
* `geometric` has the converging-test interface of Pressure. The area
  coefficient `areaCost` uses a width-b inner buffer and width-2b outer
  cutoff. `uniform_geometric` chooses the bound on bulk pressure once.
* `uniform_pr_change` gives the radius-uniform eventual upper limit.
  `mass_lower` then adds the thermal estimate, without a subdivision cost.

## Physical inputs that remain

1. Choose one `Collars.Lattices` and a radius-independent `Budget`.
   The three numerical constants are set by `withConstants`.
   `Cylinder.kernel` derives the §19 estimates from the resolvent,
   normal-coordinate formula and limits of the row differences.
   `curvature` proves the pointwise curvature premise. The flat rows in
   `euclidean` represent differences relative to the intermediate mass.
   `dilation_limit` identifies that representative with the lattice limit.
2. Supply the fixed-ring trace and spatial row convergence. The constructor
   `Stationary.refinements` only needs raw trace convergence and stationary
   time quadrature with converging spatial fourth and triangle rows.
3. On converging constant tests supply the actual meshes in `Physical.matching`.
   `Grids` requires the §20 input estimates and the profile-independent
   free Gaussian metric change. The algebra of the actions, scalars and
   cancellation of that normalization is proved in `Ring.Conformal`.
4. `Matching.scale` uses the common free heat and coefficient limits on the two graph
   families together for each profile, including the regional exterior
   residual. `Matching.rows` requires fixed-cutoff cell limits and small
   integrated tails for the four weighted scalar terms. The fourth-power
   term may be symmetrized before estimating the tail. `Law.transport`
   and `Matching.transport` derive the full limit.
5. `Cubes` supplies the dyadic labels, half-spin partition identities,
   torus row limits, free heat and coefficient limits for converging parameters,
   and equal-volume cells with centers converging almost everywhere.
   Radial integration, the reflected Jacobian and the Riemann sums follow.
6. `Matching.separation` uses the cut spin marginal identities, site
   counts, free diagonals, pair and eighth-moment estimates, disintegration
   with common insertions and the pinned marginal estimate of [G].
   `buffers_from_geometry` supplies the box count for these data. For b ≥ 4
   the layers of thickness 1/8 at distances 1/2 and 2 from the two spheres
   are unchanged. With 0 < w ≤ 1/4, `boxBudget w` is 304/(w/4)^3.

These are conditional theorems. No construction of the underlying
interacting measures or proof of the cited fixed-distance estimate is
included here.
-/

@[expose] public section
noncomputable section

namespace Ordered.Profile

open Filter Topology MeasureTheory Set

open Ordered.Collars Ordered.Curvature Ordered.Pressure

variable {R lam mu b H : ℝ} {B : Budget} {L : Lattices lam mu}
    {D : ℕ → Traces} {h t a : ℕ → ℝ} {x : ℝ}

/-- One chosen diagonal supplies a Collars.Comparison. Its two pressure
errors are the fixed-ring refinements. All four estimates involving
the chart are derived from the two graph families. -/
def assemble (T₀ : ScaleEvolution.Calculus) {hb : 0 < b} (J : Kernel R B)
    (ha : ∀ i, a i ∈ Icc (1:ℝ) 5) (hx : x ∈ Icc (1:ℝ) 5) (ht : Tendsto a atTop (𝓝 x))
    (Q : ∀ i, Refinements R lam (h i) (t i) (a i) (D i)) (m : ℕ → ℕ)
    (hf : Tendsto (fun i => (Q i).frozenError (m i)) atTop (𝓝 0))
    (hp : Tendsto (fun i => (Q i).physicalError (m i)) atTop (𝓝 0))
    (Z : Grids B R lam hb a) (he : ∀ i, Z.P i = (Q i).P (m i))
    {hH : 0 < H} (hlo : 16*R ≤ H) (hhi : H ≤ 32*R) (P : Cubes L hH)
    (Y : Matching J L Z ha x P) :
    Comparison R (2*b) (B.coef lam mu) L.flat D (fun i => line lam (h i) (t i)) a x := by
  have hr := zero_lt_one.trans_le J.K.hR
  have hs : 2 ≤ H := by linarith [J.K.hR]
  exact {
    U := ramp R hb
    S := chartShift L J.K
    curvature := J.control L
    integrable := shift_integrable L J.K _ hx
    sample := Z.sample mu
    free i := (Q i).norm (m i)
    frozen := hf.congr (fun i => by
      change (Q i).frozenError (m i) = (D i).logT (a i) + period R * line lam (h i) (t i) (a i) -
        ((Q i).norm (m i) + (Z.P i).total (fun _ => a i))
      rw [he i]
      rfl)
    loop := hp.congr (fun i => by
      change (Q i).physicalError (m i) = Real.log (D i).loop +
        (∫ s in Ioc 0 (period R), line lam (h i) (t i) (profile R s)) -
        ((Q i).norm (m i) + (Z.P i).total (profile R))
      rw [he i]
      rfl)
    chart i := (Y.C i).change (ramp R hb) (ha i)
    transport := Y.transport T₀ hx
    H := H
    side := hs
    comparable := hhi.trans (mul_le_mul_of_nonneg_right B.large hr.le)
    W := P.W hr hb ha
    mesh := P.step
    homogeneous := P.uniform T₀ hs hr hb ha
    riemann := (P.sampling hr hb hlo ha hx ht).riemann _
    V := Y.V
    M := eighth Y.M Y.D
    moment := eighth_nonneg _ _
    buffers := buffers Y.moment Y.separation }

/-- Physical inputs at a single radius. The ring approximations are
pointwise in the constant test. The free kernels, matching and spin
representations may be chosen along the resulting diagonal. The side
is chosen by dyadic_side, before the chart and lattice data. -/
structure Physical (B : Budget) (L : Lattices lam mu) (R b : ℝ) (D : ℕ → Traces)
    (h t : ℕ → ℝ) where
  cylinder : Cylinder R
  calibrated : withConstants B = B
  width : 0 < b
  rings : ∀ n : ℕ, ∀ y ∈ Icc (1:ℝ) 5, Refinements R lam (h n) (t n) y (D n)
  lower : ℕ → ℕ
  matching : ∀ N : ℕ, 16*R ≤ (2:ℝ)^N → (2:ℝ)^N ≤ 32*R →
    ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ a : ℕ → ℝ, ∀ ha : ∀ i, a i ∈ Icc (1:ℝ) 5, ∀ x ∈ Icc (1:ℝ) 5,
    Tendsto a atTop (𝓝 x) → ∀ m : ℕ → ℕ, (∀ i, lower (φ i) ≤ m i) → Tendsto m atTop atTop →
    ∃ (Z : Grids B R lam width a) (P : Cubes L (show 0 < (2:ℝ)^N by positivity)),
      (∀ i, Z.P i = (rings (φ i) (a i) (ha i)).P (m i)) ∧
        Nonempty (Matching (cylinder.forBudget B calibrated) L Z ha x P)

def Physical.kernel (A : Physical B L R b D h t) : Kernel R B :=
  A.cylinder.forBudget B A.calibrated

/-- The exact uniform geometric premise used by §23. -/
theorem comparisons (T₀ : ScaleEvolution.Calculus) (A : Physical B L R b D h t) :
    Comparisons R (2*b) (B.coef lam mu) L.flat D (fun n => line lam (h n) (t n)) := by
  obtain ⟨N,hlo,hhi⟩ := dyadic_side A.kernel.K.hR
  intro φ hφ a ha x hx ht
  let Q := fun i => A.rings (φ i) (a i) (ha i)
  obtain ⟨m,hm,hm',hf,hp⟩ := diagonal (D := D ∘ φ) (h := h ∘ φ) (t := t ∘ φ)
    (a := a) Q (A.lower ∘ φ)
  obtain ⟨Z,P,he,⟨Y⟩⟩ := A.matching N hlo hhi φ hφ a ha x hx ht m hm hm'
  exact ⟨assemble T₀ (D := D ∘ φ) (h := h ∘ φ) (t := t ∘ φ)
    A.kernel ha hx ht Q m hf hp Z he hlo hhi P Y⟩

theorem pr_change (T₀ : ScaleEvolution.Calculus) (A : Physical B L R b D h t) {M : ℝ}
    (hm : ∀ y ∈ Icc (1:ℝ) 5, |L.flat.bulk y| ≤ M) :
    UpperLimit (fun i => (D i).change R) (comparisonCost L.flat (2*b) (B.coef lam mu) M * R^2) :=
  Collars.pr_change A.kernel.K.hR B.pos hm (fun _ => line_cont _ _ _) (comparisons T₀ A)

/-- The radius threshold and one area constant, independent of all
diagonal choices. -/
theorem uniform_pr_change (T₀ : ScaleEvolution.Calculus) {D : ℝ → ℕ → Traces} {h t : ℝ → ℕ → ℝ}
    (A : ∀ᶠ R in atTop, Nonempty (Physical B L R b (D R) (h R) (t R))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop,
      UpperLimit (fun i => (D R i).change R) (C * R^2) :=
  Collars.eventually_pr_change L.flat D h t lam (2*b) (B.coef lam mu) B.pos
    (A.mono fun _ hA => comparisons T₀ hA.some)

/-- Explicit area constant for the standard width-b ramp. The width
of its outer support in cylinder time is 2b. -/
def areaCost (B : Budget) (L : Lattices lam mu) (b M : ℝ) :=
  comparisonCost L.flat (2*b) (B.coef lam mu) M

/-- Direct input to the existing convergent-test averaging argument.
The thermal estimate is separate from this geometric charge. -/
theorem geometric (T₀ : ScaleEvolution.Calculus) (A : Physical B L R b D h t) {M : ℝ}
    (hm : ∀ y ∈ Icc (1:ℝ) 5, |L.flat.bulk y| ≤ M)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (a : ℕ → ℝ) (ha : ∀ i, a i ∈ Icc (1:ℝ) 5)
    (x : ℝ) (hx : x ∈ Icc (1:ℝ) 5) (ht : Tendsto a atTop (𝓝 x)) :
    UpperLimit (fun i => Pressure.error R (D (φ i)) (line lam (h (φ i)) (t (φ i)))
      (bulk L.flat R) (a i)) (areaCost B L b M * R^2) :=
  Collars.geometric A.kernel.K.hR B.pos hm ha hx ht ((comparisons T₀ A) φ hφ a ha x hx ht).some

/-- A single explicit coefficient works also before taking the average.
The approximation threshold may still depend on R. -/
theorem uniform_geometric (T₀ : ScaleEvolution.Calculus) (L : Lattices lam mu) (B : Budget) (b : ℝ) :
    ∃ M : ℝ, ∀ (R : ℝ) (D : ℕ → Traces) (h t : ℕ → ℝ), Physical B L R b D h t →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Icc (1:ℝ) 5,
        Pressure.error R (D n) (line lam (h n) (t n)) (bulk L.flat R) x ≤
          areaCost B L b M * R^2 + ε := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (L.flat.cont.mono (show Icc (1:ℝ) 5 ⊆ ratios from fun _ => in_ratios))
  refine ⟨M,fun R D h t A ε he => ?_⟩
  exact uniform_of_converging_tests
    (F := fun n => Pressure.error R (D n) (line lam (h n) (t n)) (bulk L.flat R))
    (geometric T₀ A (fun y hy => by simpa only [Real.norm_eq_abs] using hM y hy)) ε he

theorem mass_lower (T₀ : ScaleEvolution.Calculus) (A : Physical B L R b D h t) {M : ℝ}
    (hm : ∀ y ∈ Icc (1:ℝ) 5, |L.flat.bulk y| ≤ M)
    {T δ : ℝ} (ht : ∀ᶠ n in atTop, (D n).ThermalBound (T*R^2)) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Real.exp (-((T + areaCost B L b M + δ) * R^2)) ≤ (D n).mass R :=
  eventually_mass_lower (zero_lt_one.trans_le A.kernel.K.hR) D ht (pr_change T₀ A hm) hδ

end Ordered.Profile
