-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- QuarticField definitions adapted under Apache-2.0; see NOTICE.
module
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
/-! Shared statement definitions for Theorems 1.1, 3.1 and 25.1 of
"Below Critical Mass, the 3D Quartic Quantum Field Allows Only Two Locally
Normal Pure Phases" (version 1) from named outside inputs, together with the
finite Gibbs normalization dependency used in the definition of the lattice law. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Classical Topology ENNReal NNReal BigOperators InnerProductSpace
namespace LatticeGibbs.Quartic
variable {V : Type} [Fintype V] (J : V → V → ℝ) (h r lam : V → ℝ)
def logWeight (x : V → ℝ) : ℝ := (∑ i, (h i * x i - (r i / 2) * x i ^ 2 - lam i * x i ^ 4)) + (1 / 2) * ∑ i, ∑ j, J i j * x i * x j
def weight (x : V → ℝ) : ℝ := Real.exp (logWeight J h r lam x)
def partitionFn : ℝ := ∫ x, weight J h r lam x
def gibbsMean (F : (V → ℝ) → ℝ) : ℝ := (∫ x, weight J h r lam x * F x) / partitionFn J h r lam
def pairMean (i j : V) : ℝ := gibbsMean J h r lam (fun x => x i * x j)
def density (x : V → ℝ) : ℝ := (partitionFn J h r lam)⁻¹ * weight J h r lam x
def gibbsMeasure : Measure (V → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (density J h r lam x))
/-- Finite normalization used in the definition of the lattice law. -/
theorem isProbabilityMeasure_gibbsMeasure (hlam : ∀ i, 0 < lam i) :
    IsProbabilityMeasure (gibbsMeasure J h r lam) := by
  have hweight_pos : ∀ x : V → ℝ, 0 < weight J h r lam x := fun x => Real.exp_pos _
  have hcont_log : Continuous (logWeight J h r lam) := by unfold logWeight; fun_prop
  have hcont_w : Continuous (weight J h r lam) := hcont_log.rexp
  have hqb : ∀ a l t : ℝ, 0 < l → a * t ^ 2 - l * t ^ 4 ≤ a ^ 2 / (4 * l) := fun a l t hl => by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hl)]
    linear_combination sq_nonneg (a - 2 * l * t ^ 2)
  have hint_le : ∀ x : V → ℝ,
      (1 / 2) * (∑ i, ∑ j, J i j * x i * x j) ≤
        ∑ i, (∑ j, (J i j ^ 2 / 4 + 1 / 4)) * x i ^ 2 := fun x => by
    calc
      _ ≤ ∑ i, ∑ j, (J i j ^ 2 / 4 * x i ^ 2 + (1 / 4) * x j ^ 2) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        linear_combination (1 / 4) * sq_nonneg (J i j * x i - x j)
      _ = ∑ i, (∑ j, (J i j ^ 2 / 4 + 1 / 4)) * x i ^ 2 := by
        simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
        congr 1; exact Finset.sum_comm
  have hlog_le : ∃ C : ℝ, ∀ x : V → ℝ, logWeight J h r lam x ≤ C - ∑ i, x i ^ 2 := by
    let A (i : V) := 1 - r i / 2 + (∑ j, (J i j ^ 2 / 4 + 1 / 4)) + 1
    refine ⟨∑ i, (h i ^ 2 / 4 + A i ^ 2 / (4 * lam i)), fun x => ?_⟩
    unfold logWeight
    refine (add_le_add le_rfl (hint_le x)).trans ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hqb (A i) (lam i) (x i) (hlam i)
    simp only [A] at hi ⊢
    linear_combination hi + (1 / 4) * sq_nonneg (h i - 2 * x i)
  have hexp_pos : 0 < ∫ x : V → ℝ, Real.exp (-(∑ i, x i ^ 2)) := by
    let f : V → ℝ → ℝ := fun _ t => Real.exp (-(1 : ℝ) * t ^ 2)
    have hp : 0 < (∫ x : V → ℝ, (∏ i, f i (x i))
        ∂(Measure.pi (fun _ : V => (volume : Measure ℝ)))) := by
      rw [integral_fintype_prod_eq_prod]
      refine Finset.prod_pos fun i _ => ?_
      change 0 < ∫ t : ℝ, Real.exp (-(1 : ℝ) * t ^ 2)
      rw [integral_gaussian]; positivity
    change 0 < (∫ x : V → ℝ, ∏ i, f i (x i)) at hp
    simpa only [f, ← Real.exp_sum, neg_one_mul, Finset.sum_neg_distrib] using hp
  have hexp_int : Integrable (fun x : V → ℝ => Real.exp (-(∑ i, x i ^ 2))) := by
    by_contra hn; exact hexp_pos.ne' (integral_undef hn)
  have hint_w : Integrable (weight J h r lam) := by
    obtain ⟨C, hC⟩ := hlog_le
    refine (hexp_int.const_mul (Real.exp C)).mono' hcont_w.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (hweight_pos x), weight, ← Real.exp_add, Real.exp_le_exp]
    linear_combination hC x
  have hZ_pos : 0 < partitionFn J h r lam := by
    unfold partitionFn
    refine (integral_pos_iff_support_of_nonneg (fun x => (hweight_pos x).le) hint_w).2 ?_
    have hs : Function.support (weight J h r lam) = Set.univ :=
      Set.eq_univ_of_forall fun x => (hweight_pos x).ne'
    rw [hs]; exact isOpen_univ.measure_pos volume Set.univ_nonempty
  have hd_pos : ∀ x, 0 < density J h r lam x :=
    fun x => mul_pos (inv_pos.mpr hZ_pos) (hweight_pos x)
  have hd_int : Integrable (density J h r lam) := hint_w.const_mul (partitionFn J h r lam)⁻¹
  have hd_one : (∫ x, density J h r lam x) = 1 := by
    unfold density; rw [integral_const_mul]; exact inv_mul_cancel₀ hZ_pos.ne'
  constructor
  rw [gibbsMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hd_int (ae_of_all _ fun x => (hd_pos x).le),
    hd_one, ENNReal.ofReal_one]
def gibbsLaw (hlam : ∀ i, 0 < lam i) : ProbabilityMeasure (V → ℝ) := ⟨gibbsMeasure J h r lam, isProbabilityMeasure_gibbsMeasure J h r lam hlam⟩
end LatticeGibbs.Quartic
namespace QuarticField
open LatticeGibbs.Quartic
open scoped ContDiff
abbrev Space := Fin 3 → ℝ
abbrev Site := Fin 3 → ℤ
def mesh (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n+1)
def point (n : ℕ) (x : Site) : Space := fun i => mesh n * x i
def green (n : ℕ) (x : Site) : ℝ :=
  (2 * Real.pi * mesh n)⁻¹ ^ 3 * ∫ θ : Space in Icc (fun _ => -Real.pi) (fun _ => Real.pi),
    Real.cos (∑ i, θ i * x i) / (1 + 4 / mesh n ^ 2 * ∑ i, Real.sin (θ i / 2) ^ 2)
def counterterm (n : ℕ) (l : ℝ) : ℝ := -12 * l * green n 0 + 96 * l ^ 2 * mesh n ^ 3 * ∑' x : Site, green n x ^ 3
structure Parameters where
  coupling : ℝ
  positive : 0 < coupling
  mass : ℝ
  field : ℝ
def Parameters.bare (p : Parameters) (n : ℕ) := 1 + p.mass + counterterm n p.coupling
def diagonal (p : Parameters) (n : ℕ) := 6 * mesh n + mesh n ^ 3 * p.bare n
def adj {R : Type} [Ring R] (x y : Fin 3 → R) : Prop := ∃ i : Fin 3, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → y j = x j
def side (s : ℕ) : ℕ := 2 * (s+1)
def period (n s : ℕ) : ℕ := side s * 2 ^ (n+1)
instance instNeZeroNatPeriod (n s : ℕ) : NeZero (period n s) := ⟨by unfold period side; positivity⟩
abbrev Torus (n s : ℕ) := Fin 3 → ZMod (period n s)
def interaction {V : Type} (n : ℕ) (edge : V → V → Prop) (x y : V) : ℝ := if edge x y then mesh n else 0
def law {V : Type} [Fintype V] (p : Parameters) (n : ℕ)
    (edge : V → V → Prop) (boundary : V → ℝ) : ProbabilityMeasure (V → ℝ) :=
  gibbsLaw (interaction n edge) (fun i => mesh n ^ 3 * p.field + boundary i)
    (fun _ => diagonal p n) (fun _ => p.coupling * mesh n ^ 3)
    (fun _ => mul_pos p.positive (by unfold mesh; positivity))
def periodic (p : Parameters) (n s : ℕ) : ProbabilityMeasure (Torus n s → ℝ) := law p n adj (fun _ => 0)
def susceptibility (p : Parameters) (n s : ℕ) : ℝ :=
  mesh n ^ 3 * ∑ x : Torus n s, ∫ φ, φ 0 * φ x ∂(periodic {p with field := 0} n s : Measure (Torus n s → ℝ))
def UniformSusceptibility (p : Parameters) : Prop := ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s, susceptibility p n s ≤ C
def hotMasses (p : Parameters) : Set ℝ := {m | UniformSusceptibility {p with mass := m, field := 0}}
def criticalMass (p : Parameters) := sInf (hotMasses p)
def IsCube (n : ℕ) (B : Finset Site) : Prop := ∃ (center : Space) (r : ℝ), 0 < r ∧ ∀ x, x ∈ B ↔ ‖point n x - center‖ < r
def shift (x : Site) (i : Fin 3) (k : ℤ) : Site := x + Pi.single i k
def exteriorSites (B : Finset Site) : Finset Site := (B.biUnion fun x => Finset.univ.biUnion fun i : Fin 3 => {shift x i 1, shift x i (-1)}) \ B
abbrev Pins (B : Finset Site) := ↥(exteriorSites B) → ℝ
def admissible (n : ℕ) {B : Finset Site} (η : Pins B) : Prop := ∀ y, |η y| ≤ (mesh n)⁻¹
def pinned (p : Parameters) (n : ℕ) (B : Finset Site) (η : Pins B) : ProbabilityMeasure (↥B → ℝ) :=
  law p n (fun x y : ↥B => adj x.val y.val)
    (fun x => ∑ y : ↥(exteriorSites B), interaction n adj x.val y.val * η y)
abbrev Test := TestFunction (⊤ : TopologicalSpace.Opens Space) ℝ ⊤
abbrev Field := Test → ℝ
abbrev State := ProbabilityMeasure Field
def regionTests (U : Set Space) := {f : Test | tsupport f ⊆ U}
def observe (U : Set Space) (X : Field) : ↥(regionTests U) → ℝ := fun f => X f.val
abbrev regionSigma (U : Set Space) : MeasurableSpace Field := MeasurableSpace.comap (observe U) inferInstance
def marginal (P : State) (U : Set Space) := (P : Measure Field).map (observe U)
def exterior (D : Set Space) := (closure D)ᶜ
def Regular (D : Set Space) : Prop :=
  IsOpen D ∧ ∀ x ∈ frontier D, ∃ g : Space → ℝ, ∃ U ∈ 𝓝 x,
    ContDiffOn ℝ 2 g U ∧ g x = 0 ∧ fderiv ℝ g x ≠ 0 ∧ ∀ y ∈ U, y ∈ D ↔ g y < 0
def BoundedDomain (D : Set Space) := Regular D ∧ Bornology.IsBounded D
abbrev Jet := (j : Fin 4) → Lp (Space [×j.val]→L[ℝ] ℝ) 2 (volume : Measure Space)
def jet (f : Test) : Jet := fun j =>
  ((f.contDiff.continuous_iteratedFDeriv (m := j.val) (by simp)).memLp_of_hasCompactSupport
    (f.hasCompactSupport.iteratedFDeriv j.val)).toLp _
def sobolev3 (f : Test) : ℝ := ‖jet f‖
def LocallyHMinus3 (X : Field) : Prop :=
  (∀ f g : Test, X (f + g) = X f + X g) ∧ (∀ (c : ℝ) (f : Test), X (c • f) = c * X f) ∧
  ∀ K : Set Space, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f ∈ regionTests K, ∀ g ∈ regionTests K, |X f - X g| ≤ C * dist (jet f) (jet g)
abbrev SobolevField := {X : Field // LocallyHMinus3 X}
def FieldLaw (P : State) : Prop := ∃ ν : ProbabilityMeasure SobolevField, ν.map Subtype.val = P
def LocalConvergence (X : ℕ → Field) (Y : Field) : Prop :=
  ∀ K : Set Space, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ f ∈ regionTests K, sobolev3 f ≤ 1 → |X n f - Y f| < ε
def ContinuousObservable (F : Field → ℝ) : Prop :=
  Measurable F ∧ (∃ C : ℝ, ∀ X, |F X| ≤ C) ∧
    ∀ X Y, (∀ n, LocallyHMinus3 (X n)) → LocallyHMinus3 Y →
      LocalConvergence X Y → Tendsto (fun n => F (X n)) atTop (𝓝 (F Y))
def LocalWeak (P : ℕ → State) (Q : State) : Prop :=
  FieldLaw Q ∧ (∀ n, FieldLaw (P n)) ∧
  ∀ F, ContinuousObservable F →
    Tendsto (fun n => ∫ X, F X ∂(P n : Measure Field)) atTop (𝓝 (∫ X, F X ∂(Q : Measure Field)))
def boxField (n : ℕ) (B : Finset Site) (φ : ↥B → ℝ) : Field := fun f => mesh n ^ 3 * ∑ x, f (point n x.val) * φ x
def Mixture (p : Parameters) (n : ℕ) (B : Finset Site) (P : State) : Prop :=
  ∃ ν : ProbabilityMeasure (Pins B), (∀ᵐ η ∂(ν : Measure (Pins B)), admissible n (B := B) η) ∧
    ∀ A : Set Field, MeasurableSet A →
      (P : Measure Field) A = ∫⁻ η, (pinned p n B η : Measure (↥B → ℝ)) ((boxField n B) ⁻¹' A)
        ∂(ν : Measure (Pins B))
def Exhausts (n : ℕ → ℕ) (B : ℕ → Finset Site) : Prop :=
  Tendsto n atTop atTop ∧ (∀ j, IsCube (n j) (B j)) ∧
  ∀ R : ℝ, ∀ᶠ j in atTop, ∀ x, ‖point (n j) x‖ ≤ R → x ∈ B j
def BoxLimit (p : Parameters) (P : State) : Prop :=
  ∃ (n : ℕ → ℕ) (B : ℕ → Finset Site) (Q : ℕ → State),
    Exhausts n B ∧ (∀ j, Mixture p (n j) (B j) (Q j)) ∧ LocalWeak Q P
def torusField (n s : ℕ) (φ : Torus n s → ℝ) : Field := fun f => mesh n ^ 3 * ∑' x : Site, f (point n x) * φ (fun i => (x i : ZMod (period n s)))
def torusState (p : Parameters) (n s : ℕ) : State := (periodic p n s).map (torusField n s)
def Reference (p : Parameters) (s : ℕ) (P : State) : Prop := (∃ j : ℕ, side s = 2 ^ j) ∧ LocalWeak (fun n => torusState p n s) P
def Encloses (U : Set Space) (s : ℕ) : Prop := ∃ z : Space, closure U ⊆ Metric.ball z ((side s : ℝ) / 2)
def LocallyNormal (p : Parameters) (P : State) : Prop :=
  FieldLaw P ∧ ∀ U : Set Space, IsOpen U → Bornology.IsBounded U →
    ∃ s T, Encloses U s ∧ Reference p s T ∧ marginal P U ≪ marginal T U
namespace Threshold
def chi (p : Parameters) (m : ℝ) (n s : ℕ) := susceptibility {p with mass := m, field := 0} n s
def spatialSecond (p : Parameters) (m : ℝ) (n s : ℕ) := chi p m n s / (side s : ℝ)^3
def refIndex (j : ℕ) : ℕ := 2^j - 1
end Threshold
namespace PeriodicMass
def torus (p : Parameters) (s n : ℕ) (m : ℝ) := periodic {p with mass := m, field := 0} n s
def moment (p : Parameters) (s n : ℕ) (m : ℝ) (x : Torus n s) := ∫ φ, (φ x) ^ 2 ∂(torus p s n m).toMeasure
end PeriodicMass
def surfaceMeasure (S : Set Space) : Measure Space :=
  (ENNReal.ofReal (Real.pi / 4) •
    (Measure.hausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 3))).map
      (fun x => (fun i => x i : Space))).restrict S
def Approximates (U S : Set Space) (f : Test) (g : ℕ → Test) : Prop :=
  (∀ n, g n ∈ regionTests U) ∧
  (∀ W : Set Space, IsOpen W → tsupport f ∩ S ⊆ W → ∀ᶠ n in atTop, tsupport (g n) ⊆ W) ∧
  (∃ K : Set Space, IsCompact K ∧ ∀ n, g n ∈ regionTests K) ∧
  (∃ C : ℝ, ∀ n x (r : ℝ), 0 < r → (∫ y in Metric.ball x r, |g n y|) ≤ C * r ^ 2) ∧
  ∀ ψ : Space → ℝ, Continuous ψ →
    Tendsto (fun n => ∫ y, ψ y * g n y) atTop (𝓝 (∫ y, ψ y * f y ∂surfaceMeasure S))
abbrev Trace := ℕ → ℝ
abbrev TraceMap := Field → Trace
def DenseOnSurface (S : Set Space) (f : ℕ → Test) : Prop :=
  ∀ g : Test, ∃ K : Set Space, IsCompact K ∧ tsupport g ⊆ K ∧
    ∀ ε : ℝ, 0 < ε → ∃ n, tsupport (f n) ⊆ K ∧ ∀ x ∈ S, |f n x - g x| < ε
def ReadFrom (P : State) (U : Set Space) (γ : TraceMap) : Prop :=
  ∃ version : TraceMap, Measurable[regionSigma U] version ∧ γ =ᵐ[(P : Measure Field)] version
def SharpTrace (D : Set Space) (family : Set State) (γ : TraceMap) : Prop :=
  Measurable γ ∧ (∀ P ∈ family, ReadFrom P D γ ∧ ReadFrom P (exterior D) γ) ∧
  ∃ f : ℕ → Test, DenseOnSurface (frontier D) f ∧ ∀ i U, U = D ∨ U = exterior D →
    ∃ g : ℕ → Test, Approximates U (frontier D) (f i) g ∧
      ∀ P ∈ family, TendstoInMeasure (P : Measure Field) (fun n X => X (g n)) atTop (fun X => γ X i)
abbrev Inside (D : Set Space) := ↥(regionTests D) → ℝ
abbrev InteriorKernel (D : Set Space) := Kernel Trace (Inside D)
def conditionalLaw (P : State) (D U : Set Space) (γ : TraceMap) (K : InteriorKernel D) : Prop :=
  ∀ A : Set (Inside D), MeasurableSet A →
    (fun X => (K (γ X)).real A) =ᵐ[(P : Measure Field)]
      (P : Measure Field)[(observe D ⁻¹' A).indicator (fun _ => (1 : ℝ)) | regionSigma U]
def periodicExterior (s : ℕ) (D : Set Space) : Set Space := {x | ∀ k : Site, (fun i => x i + (side s : ℝ) * k i) ∉ closure D}
abbrev Domain := {D : Set Space // BoundedDomain D}
structure Specification where
  trace : Domain → TraceMap
  inside : ∀ D : Domain, InteriorKernel D.val
def DLR (p : Parameters) (K : Specification) (P : State) : Prop :=
  LocallyNormal p P ∧ ∀ D : Domain, conditionalLaw P D.val (exterior D.val) (K.trace D) (K.inside D)
def referenceFamily (p : Parameters) (D : Domain) (s₀ : ℕ) : Set State := {P | ∃ s ≥ s₀, Encloses D.val s ∧ Reference p s P}
def UniformDensities (p : Parameters) : Prop :=
  ∀ U : Set Space, IsOpen U → Bornology.IsBounded U → ∀ s T, Encloses U s → Reference p s T →
    ∃ C : ℝ≥0, 0 < C ∧ ∀ P, BoxLimit p P → marginal P U ≤ C • marginal T U ∧ marginal T U ≤ C • marginal P U
def translateTest (z : Space) (f : Test) : Test :=
  ⟨fun x => f (x + -z), f.contDiff.comp (contDiff_id.add contDiff_const),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-z)), fun _ _ => trivial⟩
def translateField (z : Space) (X : Field) : Field := fun f => X (translateTest z f)
def Invariant (P : State) : Prop := ∀ z, P.map (translateField z) = P
def HasMean (P : State) (m : ℝ) : Prop := ∀ f : Test, Integrable (fun X => X f) (P : Measure Field) ∧ (∫ X, X f ∂(P : Measure Field)) = m * ∫ x, f x
def Opposite (P Q : State) := ∃ m : ℝ, 0 < m ∧ HasMean P m ∧ HasMean Q (-m)
def Below (P Q : State) : Prop :=
  ∀ (n : ℕ) (f : Fin n → Test), (∀ i x, 0 ≤ f i x) →
    ∀ F : (Fin n → ℝ) → ℝ, Monotone F → ContDiff ℝ ∞ F →
    (∃ C : ℝ, ∀ x, |F x| ≤ C ∧ ‖fderiv ℝ F x‖ ≤ C) →
      (∫ X, F (fun i => X (f i)) ∂(P : Measure Field)) ≤ ∫ X, F (fun i => X (f i)) ∂(Q : Measure Field)
def Endpoints (p : Parameters) (K : Specification) (lo hi : State) : Prop := DLR p K lo ∧ DLR p K hi ∧ ∀ P, DLR p K P → Below lo P ∧ Below P hi
def Mix (P Q R : State) (t : ℝ) : Prop := R.toMeasure = ENNReal.ofReal t • P.toMeasure + ENNReal.ofReal (1-t) • Q.toMeasure
def GibbsCompact (p : Parameters) (K : Specification) : Prop :=
  ∀ P : ℕ → State, (∀ n, DLR p K (P n)) →
    ∃ Q : State, DLR p K Q ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧ LocalWeak (P ∘ σ) Q
def cube (n R : ℕ) : Finset Site := let k := (R : ℤ) * 2^(n+1); Finset.Icc (fun _ => 1 - k) (fun _ => k - 1)
def IncreasingCylinder (F : Field → ℝ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → Test) (g : (Fin n → ℝ) → ℝ),
    (∀ i x, 0 ≤ f i x) ∧ Monotone g ∧ ContDiff ℝ ∞ g ∧
    (∃ C : ℝ, ∀ x, |g x| ≤ C ∧ ‖fderiv ℝ g x‖ ≤ C) ∧ F = fun X => g (fun i => X (f i))
def expectation (P : State) (F : Field → ℝ) := ∫ X, F X ∂P.toMeasure
end QuarticField
namespace Ordered
open QuarticField
def CommonTraceLaws (p : Parameters) (K : Specification) : Prop :=
  ∃ s₀ : ℕ, (∀ s ≥ s₀, (∃ j : ℕ, side s = 2 ^ j) → ∃! T, Reference p s T) ∧
    ∀ D : Domain,
      SharpTrace D.val ((referenceFamily p D s₀ ∪ {P | BoxLimit p P}) ∪ {P | LocallyNormal p P}) (K.trace D) ∧
      (∀ s ≥ s₀, Encloses D.val s → ∀ P, Reference p s P →
        ReadFrom P (periodicExterior s D.val) (K.trace D) ∧
        conditionalLaw P D.val (periodicExterior s D.val) (K.trace D) (K.inside D)) ∧
      ProbabilityTheory.IsMarkovKernel (K.inside D)
structure Goel (p : Parameters) (K : Specification) (lo hi : State) : Prop where
  zeroField : p.field = 0
  common : CommonTraceLaws p K
  box : ∀ P, BoxLimit p P ↔ DLR p K P
  comparison : UniformDensities p
  nonempty : (hotMasses p).Nonempty
  lower : BddBelow (hotMasses p)
  endpoints : Endpoints p K lo hi
  plusInvariant : Invariant hi
  minusInvariant : Invariant lo
  below : p.mass < criticalMass p → Opposite hi lo
  phase : (∃! P, DLR p K P) ↔ criticalMass p ≤ p.mass
  compact : GibbsCompact p K
abbrev E := EuclideanSpace ℝ (Fin 3)
def coord : E ≃L[ℝ] Space := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
def ball (a : E) (r : ℝ) : Set Space := coord.symm ⁻¹' Metric.ball a r
abbrev B (r : ℝ) := ball 0 r
abbrev O := E ≃ₗᵢ[ℝ] E
def move (g : O) (h : E) : Space ≃ₜ Space := coord.symm.toHomeomorph.trans <| g.toHomeomorph.trans <| (Homeomorph.addRight h).trans coord.toHomeomorph
def pull (g : O) (h : E) (f : Test) : Test :=
  ⟨fun x => f (move g h x), f.contDiff.comp
    (coord.contDiff.comp ((g.contDiff.comp coord.symm.contDiff).add contDiff_const)),
    f.hasCompactSupport.comp_homeomorph (move g h), fun _ _ => trivial⟩
def act (g : O) (h : E) (X : Field) : Field := fun f => X (pull g h f)
def shift (h : E) := translateField (-coord h)
def Euclidean (P : State) : Prop := ∀ g h, P.map (act g h) = P
def IsBall (D : Domain) : Prop := ∃ a r, 0 < r ∧ D.val = ball a r
def NormalInside (p : Parameters) (P : State) (H : ℝ) : Prop :=
  ∀ W : Set Space, IsOpen W → Bornology.IsBounded W → closure W ⊆ B H →
    ∃ s T, Encloses W s ∧ Reference p s T ∧ marginal P W ≪ marginal T W
def ChartTrace (p : Parameters) (K : Specification) (D : Domain) (H : ℝ) (P : State) (γ : TraceMap) : Prop :=
  ReadFrom P (exterior D.val ∩ B H) γ ∧
  ∀ W : Set Space, IsOpen W → frontier D.val ⊆ W → closure W ⊆ B H →
    ∀ᶠ s in atTop, Encloses D.val s → ∀ T, Reference p s T →
      ∃ read : Inside W → Trace, Measurable read ∧
        read ∘ observe W =ᵐ[P.toMeasure] γ ∧ read ∘ observe W =ᵐ[T.toMeasure] K.trace D
def Interior (p : Parameters) (K : Specification) (H : ℝ) (P : State) : Prop :=
  NormalInside p P H ∧ ∀ D : Domain, IsBall D → closure D.val ⊆ B H →
    ∃ γ, ChartTrace p K D H P γ ∧ conditionalLaw P D.val (exterior D.val ∩ B H) γ (K.inside D)
def dTest (F : Field → ℝ) (v : E) (X : Field) : ℝ := limUnder atTop (fun n : ℕ => (n+1:ℝ) * (F (shift (((n+1:ℝ)⁻¹) • v) X) - F X))
abbrev MotionCoord := (E →L[ℝ] E) × E
def origin : MotionCoord := (ContinuousLinearMap.id ℝ E, 0)
def pose (g : O) (h : E) : MotionCoord := (g.toContinuousLinearEquiv.toContinuousLinearMap, h)
section
open scoped ContDiff
def SmoothAtIdentity (P : State) (F : Field → ℝ) : Prop :=
  ∃ (S : Set Field) (ν : ProbabilityMeasure (↥S)), ν.map Subtype.val = P ∧
  ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ᵐ X ∂ν.toMeasure,
    ∃ f : MotionCoord → ℝ, ContDiffOn ℝ ∞ f (Metric.ball origin δ) ∧
      (∀ g h, pose g h ∈ Metric.ball origin δ → f (pose g h) = F (act g h X.val)) ∧
      ∀ y ∈ Metric.ball origin δ, ‖fderiv ℝ f y‖ ≤ M ∧
        ∀ u v : MotionCoord, ‖fderiv ℝ (fderiv ℝ f) y u v‖ ≤ M * ‖u‖ * ‖v‖
end
def SmoothLocal (P : State) (r : ℝ) (F : Field → ℝ) : Prop := (∃ u < r, Measurable[regionSigma (B u)] F) ∧ (∃ M : ℝ, ∀ X, |F X| ≤ M) ∧ SmoothAtIdentity P F
def mean (P : State) (F : Field → ℝ) := ∫ X, F X ∂P.toMeasure
def variance (P : State) (F : Field → ℝ) := ∫ X, (F X - mean P F)^2 ∂P.toMeasure
def radius (r₀ r : ℝ) (h : E) := max r₀ (r + ‖h‖ + 1)
def TVLe {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω) (c : ℝ) : Prop := ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ c
def Gradient (p : Parameters) (K : Specification) (C r₀ : ℝ) : Prop :=
  ∀ (H : ℝ) (P : State), Interior p K H P → ∀ r : ℝ, r₀ ≤ r → 64*r ≤ H →
    ∀ (v : E), ‖v‖ = 1 → ∀ F, SmoothLocal P r F → (mean P (dTest F v))^2 ≤ C / Real.log (H/r) * variance P F
def TranslationBound (p : Parameters) (K : Specification) (C r₀ : ℝ) : Prop :=
  ∀ (H : ℝ) (P : State), Interior p K H P → ∀ (r : ℝ), 0 < r → ∀ h : E, 64 * radius r₀ r h ≤ H →
    TVLe (marginal P (B r)) (marginal (P.map (shift h)) (B r))
      (C * ‖h‖ / Real.sqrt (Real.log (H / radius r₀ r h)))
def Classification (p : Parameters) (K : Specification) (lo hi : State) : Prop :=
  ∀ P, DLR p K P → (∃! α : ℝ, α ∈ Icc (0:ℝ) 1 ∧ Mix hi lo P α) ∧ Euclidean P
def UniformQuantitative (p : Parameters) : Prop :=
  ∃ C r₀ : ℝ, 1 ≤ C ∧ 1 ≤ r₀ ∧ ∀ (K : Specification) (lo hi : State),
    Goel p K lo hi → Gradient p K C r₀ ∧ TranslationBound p K C r₀
def atMass (p : Parameters) (m : ℝ) : Parameters := {p with mass := m}
def growing (q : Parameters) (n : ℕ) := torusState q n (Threshold.refIndex n)
namespace Mesh
def Diagonal (p : Parameters) (s : ℕ) : Prop := ∀ m : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x, |PeriodicMass.moment p s n m x - green n 0| ≤ C
end Mesh
namespace Across
def Tori (p : Parameters) : Prop := ∀ᶠ s : ℕ in atTop, (∃ j : ℕ, side s = 2^j) → Mesh.Diagonal p s ∧ ∀ m : ℝ, ∃ T, Reference (atMass p m) s T
end Across
structure TorusInputs (p : Parameters) : Prop where
  fixed : Across.Tori p
  expanding : ∀ᶠ m : ℝ in atTop, let q := atMass p m
    ∃ (L : Specification) (P : State) (σ : ℕ → ℕ),
      CommonTraceLaws q L ∧ UniformDensities q ∧ BoxLimit q P ∧ DLR q L P ∧
      StrictMono σ ∧ LocalWeak (growing q ∘ σ) P
def PeroniWeber (p : Parameters) : Prop :=
  ∀ᶠ m : ℝ in atTop, ∃ (ν : State) (J : ℕ → ProbabilityMeasure (Field × Field)),
    Euclidean ν ∧ (∀ n, (J n).map Prod.fst = growing (atMass p m) n) ∧
    (∀ f : Test, (∀ n, Integrable (fun x => |x.1 f - x.2 f|) (J n).toMeasure) ∧
      Tendsto (fun n => ∫ x, |x.1 f - x.2 f| ∂(J n).toMeasure) atTop (𝓝 0)) ∧
    ∀ F, IncreasingCylinder F → Tendsto (fun n => ∫ x, F x.2 ∂(J n).toMeasure) atTop (𝓝 (expectation ν F))
namespace Comparison
def residue (n s : ℕ) (x : Site) : Torus n s := fun i => (x i : ZMod (period n s))
abbrev Spins (n s : ℕ) := Torus n s → ℝ
end Comparison
namespace Surface
namespace Split
open LatticeGibbs.Quartic
section
variable {I : Type}
abbrev In (A : I → Prop) := Subtype A
abbrev Out (A : I → Prop) := {i // ¬ A i}
def split (A : I → Prop) [DecidablePred A] : (I → ℝ) ≃ᵐ (In A → ℝ) × (Out A → ℝ) := MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) A
variable (A : I → Prop) [DecidablePred A]
def left (φ : I → ℝ) (i : In A) := φ i.val
def join (x : In A → ℝ) (y : Out A → ℝ) := (split A).symm (x,y)
variable [Fintype I] (J : I → I → ℝ) (h r l : I → ℝ)
def Jl (i j : In A) := J i.val j.val
def source (y : Out A → ℝ) (i : In A) := h i.val + ∑ j : Out A, J i.val j.val * y j
end
section
variable {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A] (J : I → I → ℝ) (h r l : I → ℝ)
def law (y : Out A → ℝ) := gibbsMeasure (Jl A J) (source A J h y) (left A r) (left A l)
end
def normalized {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (S : Set Ω) := (μ S)⁻¹ • μ.restrict S
def conditional {I : Type} [Fintype I] (A : I → Prop) [DecidablePred A]
    (J : I → I → ℝ) (h r l : I → ℝ) (S : Set (In A → ℝ)) (F : (I → ℝ) → ℝ) (y : Out A → ℝ) :=
  ∫ x, F (join A x y) ∂normalized (law A J h r l y) S
end Split
open Split Comparison
def quad (p : Parameters) (n : ℕ) (I : Type) : I → ℝ := fun _ => diagonal p n
def quart (p : Parameters) (n : ℕ) (I : Type) : I → ℝ := fun _ => p.coupling * mesh n ^ 3
def bulk (p : Parameters) (n : ℕ) (I : Type) : I → ℝ := fun _ => mesh n ^ 3 * p.field
def clip (n : ℕ) (I : Type) := {φ : I → ℝ | ∀ i, |φ i| ≤ (mesh n)⁻¹}
def AtQuarter (p : Parameters) (n s : ℕ) (b : ℝ) : Prop :=
  ∀ (A : Torus n s → Prop) (C : Finset Space),
    (∀ c ∈ C, ∀ x ∈ Metric.closedBall c (1/8), ∀ z, ¬ A (residue n s z) → 1/4 ≤ dist (point n z) x) →
    ∀ G : Spins n s → ℝ, Measurable G → (∀ x, G x ∈ Icc (0:ℝ) 1) →
    (∀ φ ψ, (∀ z, (∃ c ∈ C, dist (point n z) c ≤ 1/8) → φ (residue n s z) = ψ (residue n s z)) → G φ = G ψ) →
    ∀ y ∈ clip n (Out A), ∀ y' ∈ clip n (Out A),
      let H := conditional A (interaction n adj) (bulk p n _) (quad p n _) (quart p n _) (clip n (In A)) G
      H y ≤ Real.exp (b*C.card) * H y'
def FixedDistance (p : Parameters) (b : ℝ) : Prop := ∀ s, ∀ᶠ n in atTop, AtQuarter p n s b
def Tail {I : Type} (n : ℕ) (κ : ℝ) (μ : Measure (I → ℝ)) : Prop := ∀ i : I, μ.real {φ | (mesh n)⁻¹ < |φ i|} ≤ 2 * Real.exp (-κ / Real.sqrt (mesh n))
def Cutoff (p : Parameters) (κ : ℝ) : Prop :=
  ∀ s, ∀ᶠ n in atTop, Tail n κ (periodic p n s).toMeasure ∧
    ∀ D : Finset Site, IsCube n D → ∀ η : Pins D, admissible n η → Tail n κ (pinned p n D η).toMeasure
structure Inputs (p : Parameters) : Prop where
  tail : ∃ κ, 0 < κ ∧ Cutoff p κ
  distance : ∃ b, 0 ≤ b ∧ FixedDistance p b
end Surface
namespace Mean
namespace Lattice
variable {n s : ℕ}
def axis (z : ZMod (period n s)) := mesh n * (z.valMinAbs.natAbs : ℝ)
def sqDist (x y : Torus n s) := ∑ i, axis (x i - y i) ^ 2
def distance (x y : Torus n s) := Real.sqrt (sqDist x y)
end Lattice
def periodicPair (p : Parameters) {n s : ℕ} (x y : Torus n s) : ℝ := ∫ φ, φ x * φ y ∂(periodic p n s).toMeasure
def PairEstimate (p : Parameters) (s : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x y : Torus n s,
    0 ≤ periodicPair p x y ∧ periodicPair p x y ≤ C / (Lattice.distance x y + mesh n)
def Goel31 (p : Parameters) : Prop := ∀ᶠ s in atTop, (∃ j : ℕ, side s = 2 ^ j) → PairEstimate {p with field := 0} s
end Mean
namespace Parity
def spin (b : Bool) : ℝ := if b then -1 else 1
abbrev Config (Λ : Type) := (Λ → ℝ) × (Λ → ℝ)
variable {Λ : Type}
def rot (a : Λ × Bool) (z : Config Λ) : ℝ := (z.1 a.1 + spin a.2 * z.2 a.1) / Real.sqrt 2
def U (i : Λ) (z : Config Λ) : ℝ := rot (i, false) z
def V (i : Λ) (z : Config Λ) : ℝ := rot (i, true) z
end Parity
namespace TwoCopy
open Parity
def width (n : ℕ) : ℝ := 2^n
def count (j : ℕ) : ℕ := 2^j
def index (n j : ℕ) : ℕ := 2^(n+j) - 1
def length (n j : ℕ) : ℝ := side (index n j)
abbrev Cell := ℕ × ℕ × ℕ
def cells (a b : ℕ) : Finset Cell := Finset.range a ×ˢ Finset.range b ×ˢ Finset.range b
def full (j : ℕ) := cells (2*count j) (2*count j)
def corner (n j : ℕ) (t : Cell) : Space := fun i => -length n j / 4 + width n * (![t.1, t.2.1, t.2.2] i : ℕ)
def cube (n : ℕ) (z : Space) : Set Space := {x | ∀ i, z i ≤ x i ∧ x i < z i + width n}
theorem finite_sites (m n : ℕ) (z : Space) : {x : Site | point m x ∈ cube n z}.Finite := by
  let a : Site := fun i => ⌊z i / mesh m⌋; let b : Site := fun i => ⌈(z i + width n) / mesh m⌉
  refine (finite_Icc a b).subset fun x hx => ⟨fun i => ?_, fun i => ?_⟩
  · exact_mod_cast (Int.floor_le _).trans ((div_le_iff₀' (by unfold mesh; positivity)).mpr (hx i).1)
  · exact_mod_cast ((le_div_iff₀' (by unfold mesh; positivity)).mpr (hx i).2.le).trans (Int.le_ceil _)
def sites (m n : ℕ) (z : Space) : Finset Site := (finite_sites m n z).toFinset
def project (m s : ℕ) (x : Site) : Torus m s := fun i => (x i : ZMod (period m s))
def average (m s n : ℕ) (z : Space) (φ : Torus m s → ℝ) := mesh m ^ 3 / width n ^ 3 * ∑ x ∈ sites m n z, φ (project m s x)
namespace Grid
variable {m n s j : ℕ}
def steps (m n : ℕ) := (2:ℕ)^n * 2^(m+1)
abbrev Spins (m n j : ℕ) := Torus m (index n j) → ℝ
def B (φ : Spins m n j) : Spins m n j := fun i =>
  ∑ t ∈ full j, if ∃ x ∈ sites m n (corner n j t), project m (index n j) x = i
    then average m (index n j) n (corner n j t) φ else 0
def displacement (m n : ℕ) : Site := Pi.single 0 (3 * steps m n)
def tau (φ : Spins m n j) : Spins m n j := fun i => φ (i + project m (index n j) (displacement m n))
def backward (φ : Spins m n j) : Spins m n j := fun i => φ (i - project m (index n j) (displacement m n))
def pairing (φ ψ : Spins m n j) := mesh m ^ 3 * ∑ i, φ i * ψ i
def K (ψ : Spins m n j) : Spins m n j := fun i => (B (tau (B ψ)) i + B (backward (B ψ)) i) / 2
def I (m n j : ℕ) (z : Config (Torus m (index n j))) := pairing (m := m) (n := n) (j := j) (fun i => U i z) (K (fun i => V i z))
end Grid
def periodicGreen (m s : ℕ) (x : Torus m s) : ℝ :=
  ((side s : ℝ)^3)⁻¹ * ∑ q : Torus m s,
    Real.cos (2 * Real.pi * (∑ i, (q i).val * ((x i).val : ℝ)) / period m s) /
      (1 + 4 / mesh m ^ 2 * ∑ i, Real.sin (Real.pi * (q i).val / period m s) ^ 2)
def periodicCounterterm (p : Parameters) (m s : ℕ) : ℝ :=
  -12 * p.coupling * periodicGreen m s 0 + 96 * p.coupling ^ 2 * mesh m ^ 3 * ∑ x, periodicGreen m s x ^ 3
def freePair (p : Parameters) (m : ℕ) (b : ℝ) (r : ℕ) (x : Site) : ℝ :=
  let B := QuarticField.cube m r
  if h : (0 : Site) ∈ B ∧ x ∈ B then
    LatticeGibbs.Quartic.pairMean (interaction m (fun i l : ↥B => adj i.val l.val)) 0
      (fun _ => 6 * mesh m + mesh m ^ 3 * b) (fun _ => p.coupling * mesh m ^ 3) ⟨0, h.1⟩ ⟨x, h.2⟩
  else 0
def summableMasses (p : Parameters) (m : ℕ) : Set ℝ := {b | ∃ G : Site → ℝ, Summable G ∧ ∀ x, Tendsto (fun r => freePair p m b r x) atTop (𝓝 (G x))}
def criticalBare (p : Parameters) (m : ℕ) := sInf (summableMasses p m)
def MassIdentification (p : Parameters) : Prop := Tendsto (fun m => criticalBare p m - 1 - counterterm m p.coupling) atTop (𝓝 (criticalMass p))
def Zhao31 (p : Parameters) : Prop :=
  ∀ D τ : ℝ, 0 < D → 0 < τ → ∃ v : ℝ, 0 < v ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    |p.bare m - criticalBare p m| ≤ D → p.bare m ≤ criticalBare p m - τ →
    v ≤ Threshold.spatialSecond p p.mass m (Threshold.refIndex l)
def Zhao61 (p : Parameters) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ l : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let s := Threshold.refIndex l
    |periodicCounterterm p m s - counterterm m p.coupling| ≤ C * Real.exp (-c * side s)
def ZhaoLemma6 (p : Parameters) : Prop :=
  ∀ D v : ℝ, 0 < D → 0 < v → ∀ n : ℕ, ∀ γ : ℝ, 0 < γ →
    ∃ θ : ℝ, θ ∈ Ioo (0:ℝ) 1 ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let s := index n j; let L := length n j; let μ := (periodic p m s).toMeasure
      24 * width n < L → L / width n = 2^(j+1) → side s ∣ period m s →
      |p.bare m - periodicCounterterm p m s| ≤ D → v ≤ Threshold.spatialSecond p p.mass m s →
      ∀ k : ℕ, Even k → 2 ≤ k → (k : ℝ) ≤ θ * L ^ 3 →
        eLpNorm (Grid.I m n j) k (μ.prod μ) ≤ ENNReal.ofReal (γ * L ^ 3)
end TwoCopy
structure PeriodicInputs (p : Parameters) : Prop where
  pair : Mean.Goel31 p
  identification : TwoCopy.MassIdentification p
  lower : TwoCopy.Zhao31 p
  counterterm : TwoCopy.Zhao61 p
  separated : TwoCopy.ZhaoLemma6 p
namespace Longitude
structure Interaction where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  V : Ω → ℝ
  cut : ℕ → Ω → ℝ
  measurable : Measurable V
  cut_measurable : ∀ n, Measurable (cut n)
attribute [instance] Interaction.meas Interaction.prob
def wick₂ (v x : ℝ) := x ^ 2 - v
def wick₄ (v x : ℝ) := x ^ 4 - 6 * v * x ^ 2 + 3 * v ^ 2
def quadratic (L J d : ℝ) := 48 * L * J + d / 2
def site (L v J d x : ℝ) := L * wick₄ v x + quadratic L J d * wick₂ v x
structure GaussianSites (T : Type) [MeasurableSpace T] (X : Interaction) where
  φ : X.Ω → T → ℝ
  L : T → ℝ
  v : T → ℝ
  J : T → ℝ
  d : T → ℝ
  K : T → T → ℝ
  field_meas : Measurable (Function.uncurry φ)
  site_meas : Measurable (fun p : X.Ω × T => site (L p.2) (v p.2) (J p.2) (d p.2) (φ p.1 p.2))
  projections : ∀ (n : ℕ) (t : Fin n → T) (u : Fin n → ℝ),
    ∃ q : ℝ≥0, (q : ℝ) = ∑ i, ∑ j, u i * u j * K (t i) (t j) ∧
      HasLaw (fun z => ∑ i, u i * φ z (t i)) (gaussianReal 0 q) X.μ
namespace GaussianSites
def density {T : Type} [MeasurableSpace T] {X : Interaction} (F : GaussianSites T X) (z : X.Ω) (t : T) := site (F.L t) (F.v t) (F.J t) (F.d t) (F.φ z t)
def Joint {T : Type} [MeasurableSpace T] {X : Interaction} (F : ℕ → GaussianSites T X) : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ) (t : Fin r → T) (u : Fin r → ℝ),
    ∃ q : ℝ≥0, HasLaw (fun z => ∑ i, u i * (F (n i)).φ z (t i)) (gaussianReal 0 q) X.μ
def space {T : Type} [MeasurableSpace T] {X : Interaction} (F : ℕ → GaussianSites T X) : Submodule ℝ (Lp ℝ 2 X.μ) :=
  Submodule.span ℝ {f | ∃ (n : ℕ) (t : T), ⇑f =ᵐ[X.μ] (fun z => (F n).density z t)}
def DegreeFour : Prop :=
  ∀ {T : Type} [MeasurableSpace T] {X : Interaction} (F : ℕ → GaussianSites T X),
    Joint F → ∀ (f : X.Ω → ℝ), (∃ g ∈ (space F).topologicalClosure, ⇑g =ᵐ[X.μ] f) →
      ∀ p : ℕ, 2 ≤ p → Integrable (fun z => |f z|^p) X.μ ∧
        (∫ z, |f z|^p ∂X.μ) ≤ ((p:ℝ)^2 * Real.sqrt (∫ z, |f z|^2 ∂X.μ))^p
end GaussianSites
end Longitude
namespace ThermalInfo
abbrev Spin (S : Type) := S → ℝ
structure Model (S : Type) where
  W : S → S → ℝ
  k : S → ℝ
  r : S → ℝ
  attractive : ∀ i j, i ≠ j → 0 ≤ W i j
  symm : ∀ i j, W i j = W j i
  pos : ∀ i, 0 < k i
namespace Model
variable {S : Type} [Fintype S] (G : Model S)
def base (x : Spin S) := exp ((1/2) * (∑ p : S × S, G.W p.1 p.2 * x p.1 * x p.2) - ∑ i, (G.k i * x i ^ 4 + G.r i * x i ^ 2))
def force (h x : Spin S) := ∑ i, h i * x i
def law (h : Spin S) (P : Measure (Spin S)) : Prop :=
  IsProbabilityMeasure P ∧ ∃ c : ℝ, 0 < c ∧
    P = volume.withDensity (fun x => ENNReal.ofReal (c * (exp (force h x) * G.base x)))
end Model
def DSSZeroDiagonal (S : Type) [Fintype S] : Prop :=
  ∀ (G : Model S), (∀ i, G.W i i = 0) → (∀ i j, 0 ≤ G.W i j) →
    ∀ (h : Spin S) (P Q : Measure (Spin S)), G.law h P → G.law 0 Q → ∀ i j : S,
      covariance (fun x => x i) (fun x => x j) P ≤ covariance (fun x => x i) (fun x => x j) Q
def Signed : Prop := ∀ (I : Type) [Fintype I], DSSZeroDiagonal I
end ThermalInfo
namespace TimeWalk
variable {N : ℕ} [NeZero N]
def generator (N : ℕ) [NeZero N] (ε : ℝ) : (ZMod N → ℝ) →L[ℝ] (ZMod N → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f x => (f (x+1) + f (x-1) - 2*f x) / ε^2
    map_add' := by intros; ext x; simp only [Pi.add_apply]; ring
    map_smul' := by intros; ext x; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring
  }
def flow (ε s : ℝ) := NormedSpace.exp (s • generator N ε)
def spike (ε : ℝ) (y x : ZMod N) := if x = y then ε⁻¹ else 0
def heat (ε s : ℝ) (x y : ZMod N) := flow ε s (spike ε y) x
def embedT (N : ℕ) {M : ℕ} (k : Fin (M-1)) : ZMod N := ((k.val+1:ℕ) : ZMod N)
end TimeWalk
namespace Skeleton
section
variable {ι : Type} (w : ι → ℝ) (L : ι → ι → ℝ) (r k : ι → ℝ)
def edges [DecidableEq ι] (i j : ι) := if i = j then 0 else -(w i * L i j)
def mass (i : ι) := w i * (r i + L i i)
def coupling (i : ι) := w i * k i
end
def cost (K : ℝ) := 3456 * K^3
namespace Strip
variable {I : Type} [DecidableEq I] {M : ℕ}
abbrev Site (M : ℕ) (I : Type) := Fin (M-1) × I
def vol (M : ℕ) (ε : ℝ) (w : I → ℝ) (x : Site M I) := ε * w x.2
def lift (M : ℕ) (a : I → ℝ) (x : Site M I) := a x.2
def time (ε : ℝ) (i j : Fin (M-1)) := ((if i = j then (2:ℝ) else 0) - ((if i.val+1 = j.val then 1 else 0) + (if j.val+1 = i.val then 1 else 0))) / ε^2
def lap (M : ℕ) (ε : ℝ) (L : I → I → ℝ) (x y : Site M I) := (if x.1 = y.1 then L x.2 y.2 else 0) + if x.2 = y.2 then time ε x.1 y.1 else 0
end Strip
end Skeleton
namespace Thermal
section
variable {Ω : Type*} [Fintype Ω]
structure GraphLaplacian (ω : Ω → ℝ) (L : Ω → Ω → ℝ) : Prop where
  symm : ∀ x y, ω x * L x y = ω y * L y x
  off_diag_nonpos : ∀ x y, x ≠ y → L x y ≤ 0
  row_sum_zero : ∀ x, ∑ y, L x y = 0
def matAct (L : Ω → Ω → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ := ∑ y, L x y * f y
def freeResolvent (p : ℝ → Ω → Ω → ℝ) (v : ℝ) (x y : Ω) : ℝ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-v * s) * p s x y
def refBareMass (ω : Ω → ℝ) (C : Ω → Ω → ℝ) (v : ℝ) (lam d : Ω → ℝ) (x : Ω) : ℝ :=
  v - 12 * lam x * C x x + 96 * lam x * (∑ z, ω z * lam z * (C x z) ^ 3) + d x
end
def hmPotConst (A₀ lam_max B₀ : ℝ) : ℝ := B₀ + 12 * lam_max + 288 * lam_max ^ 2 * (14 * A₀ + 4 + 7 * A₀)
def hmDiffConst (A₀ lam_max B₀ c_skel : ℝ) : ℝ :=
  let cV := hmPotConst A₀ lam_max B₀; let B83 := 8 * (24 * (3 * A₀) ^ ((5 : ℝ) / 3) + 2)
  let B2 := 14 * A₀ + 6; let RD := 288 * lam_max ^ 2 * (B2 + 7 * A₀)
  let cJC := 96 * lam_max ^ 2 * (918 * A₀ ^ 2 * Real.sqrt A₀) + 2 * RD * Real.sqrt (7 * A₀)
  let RF := Real.sqrt B2 * Real.sqrt (B83 ^ 3) + Real.sqrt (B83 ^ 3 * B2)
  cJC * Real.sqrt B2 + cV * Real.sqrt (7 * A₀) * Real.sqrt B2 + c_skel * RF * Real.sqrt (7 * A₀) * Real.sqrt B2
def hmThreshold (A₀ lam_max B₀ c_skel : ℝ) : ℝ := max 4 (max (2 * hmPotConst A₀ lam_max B₀ + 1) ((2 * hmDiffConst A₀ lam_max B₀ c_skel + 1) ^ 2))
def stripMassThreshold (C_V1 C_K2 : ℝ) : ℝ :=
  let c1 := max 0 C_V1; let c2 := max 0 C_K2
  let t0 := min ((1 : ℝ) / 8) ((1 / (60 * (c1 + 1) + 24 * (8 * c2 + 1))) ^ 2)
  let δ0 := min ((1 : ℝ) / 8) ((1 / (24 * (5 * c1 + 8 * c2 + 1))) ^ 2)
  let η0 := min t0 δ0; max 1 (((5 / 2) * c1 / η0 + 8 * c2 + 1) / η0)
def thermalRefMassV (v₀ D v_info C_com : ℝ) : ℝ := let c := max 0 C_com; max (max v₀ v_info) (max ((2 * c + 1) ^ 2) (2 * (v₀ + c + max 0 D + 1)))
def prodWeight {I : Type*} (N : ℕ) (ε : ℝ) (w : I → ℝ) (x : ZMod N × I) : ℝ := ε * w x.2
def timeLapMat (N : ℕ) [NeZero N] (ε : ℝ) (t₁ t₂ : ZMod N) : ℝ :=
  ((if t₁ = t₂ then (2 : ℝ) else 0) - (if t₂ = t₁ + 1 then (1 : ℝ) else 0) -
   (if t₂ = t₁ - 1 then (1 : ℝ) else 0)) / ε ^ 2
def prodLapMat {I : Type*} [DecidableEq I] (N : ℕ) [NeZero N] (ε : ℝ)
    (L_x : I → I → ℝ) (x y : ZMod N × I) : ℝ :=
  (if x.1 = y.1 then L_x x.2 y.2 else 0) + (if x.2 = y.2 then timeLapMat N ε x.1 y.1 else 0)
structure SpatialGraphHeat {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (L_x : I → I → ℝ) (p_x : ℝ → I → I → ℝ) (C₀ : ℝ) : Prop where
  hw : ∀ i, 0 < w i
  hLx : GraphLaplacian w L_x
  hC₀ : 0 < C₀
  p_zero : ∀ i j, p_x 0 i j = if i = j then (w i)⁻¹ else 0
  nonneg : ∀ s ≥ 0, ∀ i j, 0 ≤ p_x s i j
  symm : ∀ s ≥ 0, ∀ i j, p_x s i j = p_x s j i
  markov : ∀ s ≥ 0, ∀ i, ∑ j, w j * p_x s i j = 1
  semi : ∀ s ≥ 0, ∀ u ≥ 0, ∀ i j, ∑ k, w k * p_x s i k * p_x u k j = p_x (s + u) i j
  hasDeriv : ∀ i j s, HasDerivAt (fun r => p_x r i j) (- matAct L_x (fun k => p_x s k j) i) s
  heat_bound : ∀ s > 0, ∀ i j, p_x s i j ≤ C₀ * (1 + s⁻¹)
def prodHeat {I : Type*} {N : ℕ} (p_t : ℝ → ZMod N → ZMod N → ℝ) (p_x : ℝ → I → I → ℝ)
    (s : ℝ) (x y : ZMod N × I) : ℝ := p_t s x.1 y.1 * p_x s x.2 y.2
def prodRefBareMass {I : Type*} [Fintype I] (N : ℕ) [NeZero N] (ε : ℝ) (w lam : I → ℝ)
    (p_t : ℝ → ZMod N → ZMod N → ℝ) (p_x : ℝ → I → I → ℝ) (v : ℝ) (x : ZMod N × I) : ℝ :=
  refBareMass (prodWeight N ε w) (freeResolvent (prodHeat p_t p_x) v) v (fun z => lam z.2) (fun _ => 0) x
structure Spatial {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ) (B : ℝ) where
  lap : I → I → ℝ
  kernel : ℝ → I → I → ℝ
  heat : SpatialGraphHeat w lap kernel B
structure Uniform where
  C_t : ℝ
  C₀ : ℝ
  lam_min : ℝ
  lam_max : ℝ
  c_skel : ℝ
  v₀ : ℝ
  D : ℝ
namespace Uniform
variable (c : Uniform)
def A₀ : ℝ := 4 * c.C_t * c.C₀
def C_free : ℝ := 26 * c.C_t * c.C₀
def C_tjump : ℝ := 3024 * c.C_t ^ 3 * c.C₀ ^ 2
def C_per_V : ℝ := 12 * c.lam_max + 288 * c.lam_max ^ 2 * (5 * max 0 (7 * c.A₀) + 4)
def C_V1 : ℝ := c.C_per_V + 12 * c.lam_max * max 0 (2 * (c.C_free + 1))
def C_K2 : ℝ := 96 * c.lam_max ^ 2 * (8 * max 0 c.C_tjump + 8)
def v_info : ℝ := max (hmThreshold c.A₀ c.lam_max 0 c.c_skel) (stripMassThreshold c.C_V1 c.C_K2)
def C_diag_per : ℝ := 52 * c.C_t * c.C₀
def C_per : ℝ := 12 * c.lam_max * c.C_diag_per + 96 * c.lam_max ^ 2 * (3 * (2 * c.C_diag_per) * (42 * c.C_t * c.C₀))
def C_com : ℝ := c.C_per + 12 * c.lam_max * (5 * c.A₀) + 96 * c.lam_max ^ 2 * (3 * (5 * c.A₀) * (14 * c.A₀))
def v : ℝ := thermalRefMassV c.v₀ c.D c.v_info c.C_com
end Uniform
namespace Prediction
section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {I : Type} [Fintype I]
def linear (v : I → Ω → ℝ) (b : I → ℝ) (ω : Ω) := ∑ i, b i * v i ω
def error (X : Ω → ℝ) (v w : I → Ω → ℝ) (t : ℝ) (b c : I → ℝ) (ω : Ω) := t*X ω - (linear v b ω + linear w c ω)
def Source (μ : Measure Ω) (ν : Measure Ω') (X : Ω → ℝ) (v w : I → Ω → ℝ) (Y : Ω' → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ b c : I → ℝ, (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧
    (∫ ω, Real.exp (error X v w t b c ω) ∂μ) ≤ mgf Y ν t
end
structure System (J : Type) where
  w : J → ℝ
  L : J → J → ℝ
  r : J → ℝ
  k : J → ℝ
  volume : ∀ i, 0 < w i
  coupling_pos : ∀ i, 0 < k i
  off : ∀ i j, i ≠ j → L i j ≤ 0
namespace System
open LatticeGibbs.Quartic Skeleton
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
def law (P : System J) := gibbsMeasure (edges P.w P.L) 0 (mass P.w P.L P.r) (coupling P.w P.k)
def predicts (P : System J) (Q : System K) (x : J) (y : K) (e f : I → J) :=
  Source P.law Q.law (fun X => X x) (fun i X => X (e i)) (fun i X => X (f i)) (fun X => X y)
end System
end Prediction
section
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [h2N : NeZero (2*N)]
  {ε b : ℝ} {w : I → ℝ} {c : Uniform}
structure Geometry (N : ℕ) (ε b : ℝ) (w : I → ℝ) (c : Uniform) [NeZero N] where
  M : ℕ
  hM : 2 ≤ M
  even : N = 2 * M
  lam : I → ℝ
  r : I → ℝ
  space : Spatial w c.C₀
  step : 0 < ε
  base : b ∈ Icc (1:ℝ) 2
  period : b = (N:ℝ)*ε
  «constant» : 16 ≤ c.C_t
  hlam_min_pos : 0 < c.lam_min
  hlam_lo : ∀ i, c.lam_min ≤ lam i
  hlam_hi : ∀ i, lam i ≤ c.lam_max
  cap : 0 ≤ c.lam_max
  budget : Skeleton.cost c.lam_max ≤ c.c_skel
  hv₀ : 1 ≤ c.v₀
  hr_diff : ∀ i : I, |r i - prodRefBareMass N ε w lam (TimeWalk.heat (N := N) ε) space.kernel c.v₀ (0, i)| ≤ c.D
namespace Geometry
open Skeleton
variable (g : Geometry N ε b w c)
def start (i : I) := prodRefBareMass N ε w g.lam (TimeWalk.heat (N := N) ε) g.space.kernel c.v (0,i)
include h2N in
def periodic : Prediction.System (ZMod N × I) where
  w := prodWeight N ε w
  L := prodLapMat N ε g.space.lap
  r := fun z => g.start z.2
  k := fun z => g.lam z.2
  volume z := mul_pos g.step (g.space.heat.hw z.2)
  coupling_pos z := g.hlam_min_pos.trans_le (g.hlam_lo z.2)
  off x y hxy := by
    unfold prodLapMat timeLapMat
    by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
      simp [h1, h2, g.space.heat.hLx.off_diag_nonpos _ _ h2]
    · by_cases h2 : x.2 = y.2
      · simp only [h1, h2, ite_false, ite_true, zero_add, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg (by split_ifs <;> norm_num) (sq_nonneg ε)
      · simp [h1, h2]
include h2N in
def pinned : Prediction.System (Strip.Site g.M I) where
  w := Strip.vol g.M ε w
  L := Strip.lap g.M ε g.space.lap
  r := Strip.lift g.M g.start
  k := Strip.lift g.M g.lam
  volume z := mul_pos g.step (g.space.heat.hw z.2)
  coupling_pos z := g.hlam_min_pos.trans_le (g.hlam_lo z.2)
  off x y hxy := by
    unfold Strip.lap Strip.time
    by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
      simp [h1, h2, g.space.heat.hLx.off_diag_nonpos _ _ h2]
    · by_cases h2 : x.2 = y.2
      · simp only [h1, h2, ite_false, ite_true, zero_add, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg (by split_ifs <;> norm_num) (sq_nonneg ε)
      · simp [h1, h2]
def row (x : Strip.Site g.M I) : ZMod N × I := (TimeWalk.embedT N x.1, x.2)
include h2N in
def zhao : Prop := ∀ x : Strip.Site g.M I, g.periodic.predicts g.pinned (g.row x) x (fun i => (0,i)) (fun i => ((g.M:ZMod N),i))
end Geometry
end
def Geometry.Prediction : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N] [NeZero (2*N)]
    {ε b : ℝ} {w : I → ℝ} {c : Uniform} (g : Geometry N ε b w c), g.zhao
structure Laws : Prop where
  prediction : Geometry.Prediction
  signed : ThermalInfo.Signed
  gaussian : Longitude.GaussianSites.DegreeFour
end Thermal
namespace Curvature
def cylinderFreqSq (R : ℝ) (j : ℕ) : ℝ := 1 + (j : ℝ) * ((j : ℝ) + 1) / R ^ 2
def cylinderFreq (R : ℝ) (j : ℕ) : ℝ := Real.sqrt (cylinderFreqSq R j)
end Curvature
namespace FiniteParts
abbrev E3 := EuclideanSpace ℝ (Fin 3)
def cylDistSq (R τ : ℝ) (x y : E3) : ℝ := 4 * R ^ 2 * Real.sinh (τ / (2 * R)) ^ 2 + ‖x - y‖ ^ 2
def cylDist (R τ : ℝ) (x y : E3) : ℝ := Real.sqrt (cylDistSq R τ x y)
abbrev UnitSphere3 := Metric.sphere (0 : E3) 1
abbrev Sphere3 (R : ℝ) := Metric.sphere (0 : E3) R
def unitSphereMeasure : Measure UnitSphere3 := (volume : Measure E3).toSphere
def unitSphereToSphere (R : ℝ) (hR : 0 < R) : UnitSphere3 ≃ₜ Sphere3 R where
  toFun ω := ⟨R • (ω : E3), by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp ω.2, mul_one]⟩
  invFun y := ⟨R⁻¹ • (y : E3), by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mem_sphere_zero_iff_norm.mp y.2, inv_mul_cancel₀ hR.ne']⟩
  left_inv ω := by ext; simp [smul_smul, inv_mul_cancel₀ hR.ne']
  right_inv y := by ext; simp [smul_smul, mul_inv_cancel₀ hR.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def sphereMeasure (R : ℝ) : Measure (Sphere3 R) := if hR : 0 < R then (ENNReal.ofReal (R ^ 2)) • (unitSphereMeasure.map (unitSphereToSphere R hR)) else 0
def cylMeasure (R : ℝ) : Measure (ℝ × Sphere3 R) := volume.prod (sphereMeasure R)
def linearIsometrySphereEquiv (R : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) : Sphere3 R ≃ₜ Sphere3 R where
  toFun y := ⟨L (y : E3), by rw [mem_sphere_zero_iff_norm, L.norm_map, mem_sphere_zero_iff_norm.mp y.2]⟩
  invFun y := ⟨L.symm (y : E3), by rw [mem_sphere_zero_iff_norm, L.symm.norm_map, mem_sphere_zero_iff_norm.mp y.2]⟩
  left_inv y := by ext; simp
  right_inv y := by ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
namespace Flux
abbrev Cyl (R : ℝ) := ℝ × Sphere3 R
def distance {R : ℝ} (x : Sphere3 R) (y : Cyl R) := cylDist R y.1 (x : E3) (y.2 : E3)
def recenter {R : ℝ} (a : Cyl R) : Cyl R ≃ᵐ Cyl R := (MeasurableEquiv.addRight (-a.1)).prodCongr (MeasurableEquiv.refl _)
def intensity (R : ℝ) (j : ℕ) := (2*(j:ℝ)+1)/(4*π*R^2)
def cosine {R : ℝ} (x y : Sphere3 R) := 1 - ‖(x:E3) - (y:E3)‖^2 / (2*R^2)
structure Harmonics (R : ℝ) where
  Y : ∀ j : ℕ, Sphere3 R → Fin (2*j+1) → ℝ
  P : ℕ → ℝ → ℝ
  base : ∀ t, P 0 t = 1
  step : ∀ t (j : ℕ), ((j:ℝ)+1) * P (j+1) t = (2*j+1)*t*P j t - j*P (j-1) t
  addition : ∀ j x y, (∑ i, Y j x i * Y j y i) = intensity R j * P j (cosine x y)
namespace Harmonics
def coord {R : ℝ} (H : Harmonics R) (f : Sphere3 R → ℝ) (j : ℕ) (i : Fin (2*j+1)) := ∫ y, f y * H.Y j y i ∂sphereMeasure R
def Complete {R : ℝ} (H : Harmonics R) : Prop :=
  ∀ f : Sphere3 R → ℝ, MemLp f 2 (sphereMeasure R) →
    HasSum (fun j => ∑ i, H.coord f j i ^ 2) (∫ y, f y ^ 2 ∂sphereMeasure R)
end Harmonics
namespace Cap
variable {R : ℝ}
def disk (x : Sphere3 R) (r : ℝ) := {q | distance x q ≤ r}
def u (x : Sphere3 R) (q : Cyl R) := inner ℝ (x:E3) (q.2:E3) / R^2
def arg (R t v : ℝ) := 2*R^2 * (cosh (t/R)-v)
def lap (f : ℝ → ℝ → ℝ) (R t v : ℝ) := deriv (deriv (fun s => f s v)) t + ((1-v^2) * deriv (deriv (f t)) v - 2*v*deriv (f t) v) / R^2
def test (R : ℝ) (g : ℝ → ℝ) (t v : ℝ) := g (arg R t v)
def op (x : Sphere3 R) (g : ℝ → ℝ) (q : Cyl R) := test R g q.1 (u x q) - lap (test R g) R q.1 (u x q)
def Inverse (p : Cyl R) (K : Cyl R → ℝ) : Prop :=
  ∀ (x : Sphere3 R) (r : ℝ), 0 < r → r < distance x p →
    ∀ f g : ℝ → ℝ, (∀ s ∈ Icc 0 (r^2), ContDiffAt ℝ 2 f s) → (∀ s ∈ Ici (r^2), ContDiffAt ℝ 2 g s) →
      f (r^2) = g (r^2) → deriv f (r^2) = deriv g (r^2) →
      (∃ B : ℝ, ∀ s ≥ 1, |g s| + |deriv g s| ≤ B * exp (-√s)) →
      IntegrableOn (fun q => K q * op x f q) (disk x r) (cylMeasure R) →
      IntegrableOn (fun q => K q * op x g q) (disk x r)ᶜ (cylMeasure R) →
      g (distance x p ^ 2) =
        (∫ q in disk x r, K q * op x f q ∂cylMeasure R) + ∫ q in (disk x r)ᶜ, K q * op x g q ∂cylMeasure R
end Cap
namespace Spectrum
def boundedTest (φ : ℝ → ℂ) : Prop := ContDiff ℝ 2 φ ∧ ∃ B : ℝ, ∀ t, ‖φ t‖ + ‖deriv φ t‖ + ‖deriv (deriv φ) t‖ ≤ B
def pair {R : ℝ} (H : Harmonics R) (C : Cyl R → ℝ) (j : ℕ) (i : Fin (2*j+1)) (q : Cyl R) := C q * H.Y j q.2 i
def action (ω : ℝ) (φ : ℝ → ℂ) (s : ℝ) := (ω:ℂ)^2 * φ s - deriv (deriv φ) s
def Separated {R : ℝ} (H : Harmonics R) (C : Cyl R → ℝ) (p : Cyl R) : Prop :=
  ∀ j i, ∀ φ : ℝ → ℂ, boundedTest φ →
    (∫ q : Cyl R, (pair H C j i q:ℂ) * action (Curvature.cylinderFreq R j) φ q.1 ∂cylMeasure R) =
      (H.Y j p.2 i:ℂ) * φ p.1
end Spectrum
structure Resolution (R : ℝ) where
  radius : 1 ≤ R
  C : Cyl R → Cyl R → ℝ
  joint : Measurable (Function.uncurry C)
  sym : ∀ p q, C p q = C q p
  rot : ∀ (L : E3 ≃ₗᵢ[ℝ] E3) (p q : Cyl R),
    C (p.1, linearIsometrySphereEquiv R L p.2) (q.1, linearIsometrySphereEquiv R L q.2) = C p q
  stationary : ∀ a b, C a b = C (0,a.2) (recenter a b)
  positive : ∀ a b, 0 ≤ C a b
  H : Harmonics R
  complete : H.Complete
  continuous : ∀ j i, Continuous (fun x => H.Y j x i)
  integrable : ∀ p, Integrable (C p) (cylMeasure R)
  separated : ∀ p, Spectrum.Separated H (C p) p
  away : ∀ p y, p ≠ y → ContinuousAt (C p) y
  inverse : ∀ p, Cap.Inverse p (C p)
end Flux
end FiniteParts
namespace CylinderData
abbrev Elliptic := ∀ R : ℝ, 1 ≤ R → FiniteParts.Flux.Resolution R
end CylinderData
namespace ScaleEvolution
def D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v
def e {I : Type} (i : I) : I → ℝ := Pi.single i 1
abbrev Noise (I : Type) := EuclideanSpace ℝ I
structure Modes (E I : Type) where
  b : I → E
  mass : I → ℝ
  pos : ∀ i, 0 < mass i
def Modes.r {E I : Type} (M : Modes E I) (s : ℝ) (i : I) := (M.mass i + s)⁻¹
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
def Modes.synth (M : Modes E I) : (I → ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => ∑ i, y i • M.b i
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, smul_smul]
  }
def Modes.push (M : Modes E I) (t : ℝ) (z : Noise I) : E := ∑ i, (M.r t i * z i) • M.b i
end
def active (q : ℝ) (g : ℝ → ℝ) (t : ℝ) := ∀ r ∈ Icc q t, g r < 0
structure Paths (E Ω : Type) [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace Ω] (q : ℝ) where
  X : ℝ → Ω → E
  meas : ∀ t, Measurable (X t)
  cont : ∀ ω, ContinuousOn (fun t => X t ω) (Ici q)
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] {q : ℝ}
def Paths.incr (X : Paths E Ω q) (x : Ω) (t : ℝ) := X.X (max q t) x - X.X q x
end
def tilt {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℝ) := μ.withDensity fun x => ENNReal.ofReal (w x)
structure Control (E I : Type) [NormedAddCommGroup E] (q : ℝ) where
  a : ℝ → E → Noise I
  gate : ℝ → E → ℝ
  ca : ContinuousOn (fun p : ℝ × E => a p.1 p.2) (Ici q ×ˢ univ)
  cg : ContinuousOn (fun p : ℝ × E => gate p.1 p.2) (Ici q ×ˢ univ)
namespace Control
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] {q : ℝ}
variable (u : Control E I q) (M : Modes E I) (X : Paths E Ω q)
def live (x : Ω) (t : ℝ) := active q (fun r => u.gate r (X.X r x)) (max q t)
def value (x : Ω) (t : ℝ) : Noise I := if u.live X x t then u.a (max q t) (X.X (max q t) x) else 0
def drift (x : Ω) (t : ℝ) := -M.push (max q t) (u.value X x t)
def energy (x : Ω) := ∫ t in Ioi q, ‖u.value X x t‖ ^ 2
def innovation (x : Ω) (s : ℝ) := X.X (max q s) x - X.X q x - ∫ t in Ioc q s, u.drift M X x t
def driver (x : Ω) : E × (ℝ → E) := (X.X q x, u.innovation M X x)
end
end Control
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace E] {q : ℝ}
variable {free : Measure Ω} {X : Paths E Ω q} {M : Modes E I}
def source (free : Measure Ω) (X : Paths E Ω q) (ψ : E → ℝ) := ((tilt free (ψ ∘ X.X q)).map (X.X q)).prod (free.map X.incr)
structure Start (free : Measure Ω) (X : Paths E Ω q) (ψ : E → ℝ) : Prop where
  meas : Measurable ψ
  nonneg : ∀ z, 0 ≤ ψ z
  int : Integrable (ψ ∘ X.X q) free
  one : (∫ x, ψ (X.X q x) ∂free) = 1
def exponential (X : Paths E Ω q) (last : (Ω → ℝ → Noise I) → Ω → ℝ) (ψ : E → ℝ) (u : Control E I q) (x : Ω) :=
  ψ (X.X q x) * Real.exp (-last (u.value X) x - u.energy X x / 2)
structure Girsanov (M : Modes E I) (X : Paths E Ω q) (free : Measure Ω) where
  last : (Ω → ℝ → Noise I) → Ω → ℝ
  meas : ∀ u : Control E I q, Measurable (last (u.value X))
  locality : ∀ a b : Ω → ℝ → Noise I, (∃ u : Control E I q, a = u.value X) → (∃ u : Control E I q, b = u.value X) →
    ∀ᵐ x ∂free, (∀ t ≥ q, a x t = b x t) → last a x = last b x
  change : ∀ ψ, Start free X ψ → ∀ u : Control E I q,
    (∃ B, ∀ x, IntegrableOn (fun t => ‖u.value X x t‖ ^ 2) (Ioi q) ∧ u.energy X x ≤ B) →
    (tilt free (exponential X last ψ u)).map (u.driver M X) = source free X ψ
structure Ito (g : Girsanov M X free) : Prop where
  formula : ∀ F : ℝ → E → ℝ, ContDiffOn ℝ 2 (fun p : ℝ × E => F p.1 p.2) (Ici q ×ˢ univ) →
    ∀ u : Control E I q, (∀ x t, q ≤ t → ∀ i, u.value X x t i = M.r t i * D (M.b i) (F t) (X.X t x)) →
    ∀ᵐ x ∂free, ∃ m : ℝ → ℝ,
      (∀ t ≥ q, F t (X.X t x) = F q (X.X q x) + m t +
        ∫ s in Ioc q t, (deriv (fun r => F r (X.X s x)) s +
          (∑ i, M.r s i ^ 2 * D (M.b i) (D (M.b i) (F s)) (X.X s x)) / 2)) ∧
      (IntegrableOn (fun t => ‖u.value X x t‖ ^ 2) (Ioi q) → Tendsto m atTop (𝓝 (g.last (u.value X) x)))
end
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} [Fintype I]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {M : Modes E I} {q : ℝ}
structure ClockLaw (M : Modes E I) (μ : Measure Ω) (q : ℝ) (U : ℝ → Ω → I → ℝ) : Prop where
  meas : ∀ t, Measurable (U t)
  cont : ∀ x, ContinuousOn (fun t => U t x) (Ici q)
  gaussian : ∀ J : Type, ∀ [Fintype J], ∀ t : J → ℝ, (∀ j, q ≤ t j) → HasGaussianLaw (fun x j => U (t j) x) μ
  centered : ∀ t ≥ q, (∫ x, U t x ∂μ) = 0
  clock : ∀ s ≥ q, ∀ t ≥ s, ∀ i j, (∫ x, U s x i * U t x j ∂μ) = (∫ r in Ioc 0 s, M.r r i ^ 2) * e i j
end
def StochasticRules (E I Ω : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [Fintype I] [MeasurableSpace Ω] : Prop :=
  ∀ (M : Modes E I) (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℝ), 0 ≤ q →
    ∀ (U : ℝ → Ω → I → ℝ), ClockLaw M μ q U → ∀ X : Paths E Ω q,
      (∀ t x, X.X t x = M.synth (U t x)) → ∃ g : Girsanov M X μ, Ito g
namespace Wiener
abbrev Sample := C(ℝ≥0, ℝ)
def eval (t : ℝ≥0) (x : Sample) := x t
end Wiener
structure Calculus where
  P : Measure Wiener.Sample
  [prob : IsProbabilityMeasure P]
  brownian : IsBrownianReal Wiener.eval P
  rules : ∀ (I : Type) [Fintype I], StochasticRules (I → ℝ) I (I → Wiener.Sample)
attribute [instance] Calculus.prob
end ScaleEvolution
end Ordered
end
