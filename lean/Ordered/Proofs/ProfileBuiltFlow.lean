-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFrame

/-! Section 20 at one finite graph. The scale polynomials at time t = 1+s, the interacting path with its drift, the localized norms, and the bounds which are uniform in the graph. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal


section Definitions
variable {k : ℕ} (G : Collars.Grid (Fin k)) (T : ℝ → Fin k → Fin k → ℝ) (κ β a v : Fin k → ℝ)

/-- The scale graph with propagator (t+L)⁻¹ at time t. At t = 1 it is the full covariance. -/
def scaled (hT : ∀ s ≥ 0, ∀ i j, T s i j = T s j i) (t : ℝ) : Scale.Graph (Fin k) :=
  ⟨G.w,κ,β,G.C,freeResolvent T t,G.sym,fun i j => by
    unfold freeResolvent
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    change _ * _ = _ * _
    rw [hT s (le_of_lt hs)]⟩

/-- The endpoint at infinite time. -/
def final : Scale.Graph (Fin k) := ⟨G.w,κ,β,G.C,0,G.sym,fun _ _ => rfl⟩

/-- The square of the propagator, as a kernel for the volume. -/
def square (t : ℝ) (i j : Fin k) := ∑ l, G.w l * freeResolvent T t i l * freeResolvent T t l j

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)

/-- The localized probability space. -/
def local' (M : ℝ) : Measure (Fin k × Ω) :=
  (Measure.count.withDensity fun i => ENNReal.ofReal (G.w i * v i / M)).prod P

/-- A bound for the localized moment of order q. -/
def Moment (M : ℝ) (q : ℕ) (f : Ω → Fin k → ℝ) (b : ℝ) : Prop :=
  0 ≤ b ∧ (∀ i, Integrable (fun x => |f x i|^q) P) ∧
    M⁻¹ * ∑ i, G.w i * v i * ∫ x, |f x i|^q ∂P ≤ b^q

/-- (cr:rough) and (cr:Xi) for one random configuration at time t. -/
structure Rough (M t : ℝ) (c : ℕ → ℝ) (x : Ω → Fin k → ℝ) : Prop where
  measurable : ∀ i, AEStronglyMeasurable (fun z => x z i) P
  moments : ∀ (q : ℕ) i, Integrable (fun z => |x z i|^q) P ∧
    (∫ z, |x z i|^q ∂P) ≤ c q * t^((q:ℝ)/4)
  increments : ∀ s > 0, M⁻¹ * ∑ i, ∑ j, G.w i * G.w j * v i * T s i j * ∫ z, (x z i - x z j)^2 ∂P ≤
    c 0 * Real.exp (s/8) * Real.sqrt t * min 1 (Real.sqrt (s*t))

end Definitions

section Path
variable {k : ℕ} (G : Collars.Grid (Fin k)) {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
    {A₀ : ℝ} (h : MarkovHeatSemigroup G.w L T A₀) (κ β : Fin k → ℝ)

/-- (cr:drift) and (cr:back) on one probability space. Only identities at fixed graph. -/
structure Flow (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) where
  prob : IsProbabilityMeasure P
  past : ℝ → MeasurableSpace Ω
  le : ∀ t, past t ≤ mΩ
  mono : Monotone past
  Φ : Ω → Fin k → ℝ
  X : ℝ → Ω → Fin k → ℝ
  Y : ℝ → Ω → Fin k → ℝ
  g : ℝ → Ω → Fin k → ℝ
  measurable : Measurable Φ
  joint : Measurable (fun z : ℝ × Ω => X z.1 z.2) ∧ Measurable (fun z : ℝ × Ω => Y z.1 z.2) ∧
    Measurable (fun z : ℝ × Ω => g z.1 z.2)
  adapted : ∀ t ≥ 1, ∀ i, StronglyMeasurable[past t] (fun x => X t x i) ∧
    StronglyMeasurable[past t] (fun x => Y t x i)
  gibbs : ∀ f : (Fin k → ℝ) → ℝ, Measurable f →
    ∫ x, f (Φ x) ∂P = (∫ y, G.weightFn κ β y * f y ∂G.μ) / G.Z κ β
  moments : ∀ (q : ℕ) i, ∃ m, ∀ t ≥ 1, (Integrable (fun x => |X t x i|^q) P ∧
    Integrable (fun x => |Y t x i|^q) P ∧ Integrable (fun x => |g t x i|^q) P) ∧
    (∫ x, |X t x i|^q ∂P) ≤ m ∧ (∫ x, |Y t x i|^q ∂P) ≤ m ∧ (∫ x, |g t x i|^q ∂P) ≤ m
  begins : ∀ x, X 1 x = 0 ∧ Y 1 x = 0
  /-- X is the resolvent of the observation (t-1)Φ + noise, with noise independent of Φ. -/
  observe : ∀ t ≥ 1, ∃ N : Ω → Fin k → ℝ, Measurable N ∧ ProbabilityTheory.IndepFun Φ N P ∧
    (∀ b : Fin k → ℝ, Integrable (fun x => Real.exp (∑ i, b i * N x i)) P ∧
      ∫ x, Real.exp (∑ i, b i * N x i) ∂P = Real.exp (∑ i, (t-1) * b i^2 / G.w i / 2)) ∧
    ∀ᵐ x ∂P, ∀ i, X t x i = ∑ j, G.w j * freeResolvent T t i j * ((t-1)*Φ x j + N x j)
  /-- The law of Y is the centered Gaussian of covariance C - (t+L)⁻¹, by its exponential moments. -/
  gaussian : ∀ t ≥ 1, ∀ b : Fin k → ℝ, Integrable (fun x => Real.exp (∑ i, b i * Y t x i)) P ∧
    ∫ x, Real.exp (∑ i, b i * Y t x i) ∂P =
      Real.exp ((∑ i, ∑ j, b i * b j * (G.C i j - freeResolvent T t i j)) / 2)
  /-- Continuity in mean square. The other moments follow from `moments`. -/
  continuous : ∀ t ≥ 1, ∀ i, Tendsto (fun s => ∫ x, (X s x i - X t x i)^2 ∂P) (𝓝[≥] t) (𝓝 0) ∧
    Tendsto (fun s => ∫ x, (g s x i - g t x i)^2 ∂P) (𝓝[≥] t) (𝓝 0) ∧
    (1 < t → Tendsto (fun s => ∫ x, (X s x i - X t x i)^2 ∂P) (𝓝 t) (𝓝 0) ∧
      Tendsto (fun s => ∫ x, (g s x i - g t x i)^2 ∂P) (𝓝 t) (𝓝 0))
  gradient : ∀ t ≥ 1, ∀ i, (fun x => g t x i) =ᵐ[P]
    P[fun x => Polynomial.p (final G κ β) (Φ x) i + Polynomial.r (final G κ β) (Φ x) i | past t]
  field : ∀ t ≥ 1, ∀ i, (fun x => ∑ j, G.w j * square G T t i j * g t x j) =ᵐ[P]
    fun x => ∑ j, G.w j * freeResolvent T t i j * (X t x j - (P[fun x => Φ x j | past t]) x)
  drift : ∀ᵐ x ∂P, ∀ t ≥ 1, ∀ i, X t x i - Y t x i =
    -∫ s in Ioc 1 t, ∑ j, G.w j * square G T s i j * g s x j
  /-- The Itô formula for expectations of polynomials, with the drift of (cr:drift).
  At t = 1 it is a derivative from the right. -/
  ito : ∀ f : MvPolynomial (Fin k) ℝ, ∀ t ≥ 1, HasDerivWithinAt (fun s => ∫ x, f.eval (X s x) ∂P)
    (∫ x, ((∑ i, ∑ j, square G T t i j * (((f.pderiv i).pderiv j).eval (X t x))) / 2 -
      ∑ i, (∑ j, G.w j * square G T t i j * g t x j) * ((f.pderiv i).eval (X t x))) ∂P) (Ici 1) t
  limit : ∀ f : MvPolynomial (Fin k) ℝ,
    Tendsto (fun s => ∫ x, f.eval (X s x) ∂P) atTop (𝓝 (∫ x, f.eval (Φ x) ∂P))
  /-- The backward equation for the gradient, before any estimate. -/
  backward : ∀ t ≥ 1, ∀ i,
    let S := scaled G T κ β h.symm
    let R := fun s x j => ∑ l, G.w l * square G T s j l *
      (g s x l - Polynomial.p (S s) (X s x) l)
    let E := fun s x j => ∑ l, G.w l * square G T s j l * g s x l
    P[fun x => Polynomial.p (final G κ β) (Φ x) i + Polynomial.r (final G κ β) (Φ x) i -
      (Polynomial.p (S t) (X t x) i + Polynomial.r (S t) (X t x) i) +
      ∫ s in Ioi t, ((S s).deriv₂ i (X s x i) * R s x i +
        Polynomial.hessian (S s) (X s x) (E s x) i) | past t] =ᵐ[P] 0

end Path

/-- The conductances of a graph Laplacian. -/
def conductance {k : ℕ} (G : Collars.Grid (Fin k)) (L : Fin k → Fin k → ℝ) (i j : Fin k) : ℝ :=
  if i = j then 0 else -(G.w i * L i j)

/-- The interacting two-point function in the free normalization. -/
def pairMean {k : ℕ} (G : Collars.Grid (Fin k)) (κ β : Fin k → ℝ) (i j : Fin k) : ℝ :=
  (∫ x, G.weightFn κ β x * (x i * x j) ∂G.μ) / G.Z κ β

theorem pair_diagonal {k : ℕ} (G : Collars.Grid (Fin k)) (κ β : Fin k → ℝ) (i : Fin k) :
    pairMean G κ β i i = G.spin κ β i := by
  simp only [pairMean,Collars.Grid.spin,sq]

section Bounds
variable {k : ℕ} (G : Collars.Grid (Fin k)) (L : Fin k → Fin k → ℝ) (T : ℝ → Fin k → Fin k → ℝ)
    (κ β a v : Fin k → ℝ)

/-- The weight concentrated at the strips where the coefficients differ, a = k-l. -/
structure Weight (M A c : ℝ) : Prop where
  positive : ∀ i, 0 < v i ∧ v i ≤ c
  mass : M = ∑ i, G.w i * v i
  mass_pos : 0 < M
  area : M ≤ c * A
  change : ∀ i, |a i| ≤ c * v i
  slow : ∀ m : ℤ, |m| ≤ 16 → ∀ i, |matAct L (fun j => v j ^ m) i| ≤ v i ^ m / 8

/-- Everything about a graph and its coefficients which enters the estimates. -/
structure Setting (A₀ M A c : ℝ) : Prop where
  heat : MarkovHeatSemigroup G.w L T A₀
  heat_le : A₀ ≤ c
  free : ∀ i j, G.C i j = freeResolvent T 1 i j
  prob : IsProbabilityMeasure G.μ
  law : Free G (conductance G L)
  wick : Scale.WickRule G.μ G.C (fun i x => x i)
  quartic : ∀ i, c⁻¹ ≤ κ i ∧ κ i ≤ c
  bare : ∀ i, |β i| ≤ c
  pair : ∀ i j, |pairMean G κ β i j - G.C i j| ≤ c
  weight : Weight G L a v M A c

/-- The polynomial bounds (cr:pr) and (cr:gradient) at one random configuration. -/
structure PolyBounds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (M t d : ℝ)
    (S : Scale.Graph (Fin k)) (H : Fin k → Fin k → ℝ) (x : Ω → Fin k → ℝ) : Prop where
  first : ∀ q ∈ ({2,4,8} : Finset ℕ),
    Moment G v P M q (fun z => Polynomial.p S (x z)) (d*t^(3/4:ℝ)) ∧
    Moment G v P M q (fun z i => Polynomial.p (Polynomial.dotted S a) (x z) i / v i) (d*t^(3/4:ℝ))
  second : ∀ q ∈ ({2,4,8} : Finset ℕ),
    Moment G v P M q (fun z => Polynomial.r S (x z)) (d*t^(1/4:ℝ)*ell t) ∧
    Moment G v P M q (fun z i => Polynomial.dotR S a (x z) i / v i) (d*t^(1/4:ℝ)*ell t)
  gradient : ∃ y : Ω → Fin k → ℝ,
    (∀ z b, HasDerivAt (fun s => Polynomial.mixedDot S H a (Polynomial.line (x z) b s))
      (∑ i, G.w i * y z i * b i) 0) ∧
    Moment G v P M 2 (fun z i => y z i / v i) (d*t^(-5/4:ℝ)*ell t)

variable {G L T κ β a v}

/-- The abstract backward data is the one of the actual path. -/
structure Reads {A₀ : ℝ} {h : MarkovHeatSemigroup G.w L T A₀} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (F : Flow G h κ β Ω P) (a v : Fin k → ℝ) (M : ℝ) {d : ℝ}
    (B : Backward (Lp ℝ 2 (local' G v P M)) d) : Prop where
  paths : ∀ t ≥ 1, B.X t =ᵐ[local' G v P M] (fun z => F.X t z.2 z.1) ∧
    B.Y t =ᵐ[local' G v P M] (fun z => F.Y t z.2 z.1) ∧
    B.g t =ᵐ[local' G v P M] (fun z => F.g t z.2 z.1)
  polynomials : ∀ t ≥ 1, let S := scaled G T κ β h.symm t
    B.p t =ᵐ[local' G v P M] (fun z => Polynomial.p S (F.X t z.2) z.1) ∧
    B.r t =ᵐ[local' G v P M] (fun z => Polynomial.r S (F.X t z.2) z.1) ∧
    B.dp t =ᵐ[local' G v P M] (fun z => Polynomial.p (Polynomial.dotted S a) (F.X t z.2) z.1 / v z.1) ∧
    B.dr t =ᵐ[local' G v P M] (fun z => Polynomial.dotR S a (F.X t z.2) z.1 / v z.1)
  kernel : ∀ t ≥ 1, ∀ f, B.H t f =ᵐ[local' G v P M]
    fun z => ∑ j, G.w j * square G T t z.1 j * f (j,z.2)
  mixed : ∀ t ≥ 1, ∀ u ∈ Icc (0:ℝ) 1, B.J t u = M⁻¹ * ∫ x,
    Polynomial.mixedDot (scaled G T κ β h.symm t) (square G T t) a
      (fun i => F.Y t x i + u*(F.X t x i - F.Y t x i)) ∂P

end Bounds

end Ordered.Profile.Built
end
