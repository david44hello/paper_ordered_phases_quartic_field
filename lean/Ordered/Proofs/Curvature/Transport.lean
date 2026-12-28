-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sin
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import Std.Internal.Order.Automation

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

@[expose] public section

noncomputable section

namespace Ordered.Curvature

/-! ## 1. Wick Polynomials, Covariance Shifts, and Conformal Field Rescaling -/

/-- Centered quadratic Wick polynomial `:x^2:_γ = x^2 - γ`. -/
def wick2 (γ x : ℝ) : ℝ :=
  x ^ 2 - γ

/-- Quartic Wick polynomial `:x^4:_γ = x^4 - 6 γ x^2 + 3 γ^2`. -/
def wick4 (γ x : ℝ) : ℝ :=
  x ^ 4 - 6 * γ * x ^ 2 + 3 * γ ^ 2

/-- Changing the Wick covariance from `γK` to `γC` shifts `:x^2:` by `δ = γC - γK`. -/
theorem wick2_shift (γC γK x : ℝ) :
    wick2 γK x = wick2 γC x + (γC - γK) := by
  unfold wick2
  ring

/-- Changing the Wick covariance from `γK` to `γC` shifts `:x^4:` by `6 δ :x^2:_C + 3 δ^2`. -/
theorem wick4_shift (γC γK x : ℝ) :
    wick4 γK x = wick4 γC x + 6 * (γC - γK) * wick2 γC x + 3 * (γC - γK) ^ 2 := by
  unfold wick4 wick2
  ring

/-- Under `y = √f · x` with `f > 0`, `:y^2:_{γF} = f · :x^2:_{γF / f}`. -/
theorem wick2_conformal_rescale {f : ℝ} (hf : 0 < f) (γF x : ℝ) :
    wick2 γF (Real.sqrt f * x) = f * wick2 (γF / f) x := by
  have hsq : (Real.sqrt f) ^ 2 = f := Real.sq_sqrt (le_of_lt hf)
  have hf0 : f ≠ 0 := ne_of_gt hf
  unfold wick2
  calc
    (Real.sqrt f * x) ^ 2 - γF = (Real.sqrt f) ^ 2 * x ^ 2 - γF := by ring
    _ = f * x ^ 2 - γF := by rw [hsq]
    _ = f * (x ^ 2 - γF / f) := by field_simp [hf0]

/-- Under `y = √f · x` with `f > 0`, `:y^4:_{γF} = f^2 · :x^4:_{γF / f}`. -/
theorem wick4_conformal_rescale {f : ℝ} (hf : 0 < f) (γF x : ℝ) :
    wick4 γF (Real.sqrt f * x) = f ^ 2 * wick4 (γF / f) x := by
  have hsq : (Real.sqrt f) ^ 2 = f := Real.sq_sqrt (le_of_lt hf)
  have h4 : (Real.sqrt f) ^ 4 = f ^ 2 := by
    calc
      (Real.sqrt f) ^ 4 = ((Real.sqrt f) ^ 2) ^ 2 := by ring
      _ = f ^ 2 := by rw [hsq]
  have hf0 : f ≠ 0 := ne_of_gt hf
  unfold wick4
  calc
    (Real.sqrt f * x) ^ 4 - 6 * γF * (Real.sqrt f * x) ^ 2 + 3 * γF ^ 2
        = (Real.sqrt f) ^ 4 * x ^ 4 - 6 * γF * ((Real.sqrt f) ^ 2 * x ^ 2) + 3 * γF ^ 2 := by ring
    _ = f ^ 2 * x ^ 4 - 6 * γF * (f * x ^ 2) + 3 * γF ^ 2 := by rw [h4, hsq]
    _ = f ^ 2 * (x ^ 4 - 6 * (γF / f) * x ^ 2 + 3 * (γF / f) ^ 2) := by
        field_simp [hf0]

/-! ## 2. Local Reference Rows and Physical Coordinate Convention `(18.1)` -/

/-- Local reference row invariants `(γ_K, j_K, h_K, t_K)` at a site:
diagonal, cube row, fourth row, and triangle row (the paper §18.1). -/
structure LocalRows where
  /-- Diagonal value `γ_K`. -/
  γ : ℝ
  /-- Cube row `j_K`. -/
  j : ℝ
  /-- Fourth row `h_K`. -/
  h : ℝ
  /-- Triangle row `t_K`. -/
  t : ℝ

@[ext]
theorem LocalRows.ext {A B : LocalRows}
    (hγ : A.γ = B.γ) (hj : A.j = B.j) (hh : A.h = B.h) (ht : A.t = B.t) : A = B := by
  cases A
  cases B
  simp_all

/-- Conformal rescaling of a symmetric kernel `K_{ij} = F_{ij} / √(f_i f_j)` in `(18.1)`. -/
def physicalKernel {ι : Type*} (F : ι → ι → ℝ) (f : ι → ℝ) (i j : ι) : ℝ :=
  F i j / Real.sqrt (f i * f j)

/-- Diagonal of `K_{ij} = F_{ij} / √(f_i f_j)` equals `F_{ii} / f_i` when `f_i > 0`. -/
theorem physicalKernel_diag {ι : Type*} (F : ι → ι → ℝ) (f : ι → ℝ) (i : ι) (hf : 0 < f i) :
    physicalKernel F f i i = F i i / f i := by
  unfold physicalKernel
  have hsq : Real.sqrt (f i * f i) = f i := Real.sqrt_mul_self (le_of_lt hf)
  rw [hsq]

/-- Local row conversion `(18.1)` (`\eqref{tr:convention}`) from cylinder rows `F`
at conformal dilation `f`: `γ_K = γ_F / f`, `j_K = j_F`, `h_K = h_F / f`, `t_K = t_F`. -/
def physicalRows (F : LocalRows) (f : ℝ) : LocalRows where
  γ := F.γ / f
  j := F.j
  h := F.h / f
  t := F.t

/-- Local interaction density `k :X^4:_K + (b + 48 k^2 j_K) :X^2:_K` per unit volume. -/
def localInteractionDensity (K : LocalRows) (k b x : ℝ) : ℝ :=
  k * wick4 K.γ x + (b + 48 * k ^ 2 * K.j) * wick2 K.γ x

def localVacuumDensity (K : LocalRows) (k : ℝ) : ℝ :=
  -12 * k ^ 2 * K.h + 288 * k ^ 3 * K.t

theorem fourth_row_measure_scaling (F : LocalRows) (lam a f : ℝ) (hf : f ≠ 0) :
    (lam * a / f) ^ 2 * (physicalRows F f).h * f ^ 3 = (lam * a) ^ 2 * F.h := by
  unfold physicalRows
  dsimp
  field_simp [hf]

/-- Measure scaling `k^3 t_K f^3 = (λ a)^3 t_F` (`k^3 t_K dm = (λ a)^3 t_F dc`). -/
theorem triangle_row_measure_scaling (F : LocalRows) (lam a f : ℝ) (hf : f ≠ 0) :
    (lam * a / f) ^ 3 * (physicalRows F f).t * f ^ 3 = (lam * a) ^ 3 * F.t := by
  unfold physicalRows
  dsimp
  field_simp [hf]

/-- Full local vacuum density scaling under `dm = f^3 dc` and `k = λ a / f`. -/
theorem localVacuumDensity_measure_scaling (F : LocalRows) (lam a f : ℝ) (hf : f ≠ 0) :
    localVacuumDensity (physicalRows F f) (lam * a / f) * f ^ 3 =
      localVacuumDensity F (lam * a) := by
  unfold localVacuumDensity physicalRows
  dsimp
  field_simp [hf]

theorem localInteractionDensity_conformal_scaling (F : LocalRows) (lam a f V dR x : ℝ)
    (hf : 0 < f) :
    localInteractionDensity (physicalRows F f) (lam * a / f)
        ((V - 1 + dR / f ^ 2) / 2) x * f ^ 3 =
      localInteractionDensity F (lam * a) (dR / 2) (Real.sqrt f * x) +
        ((V - 1) / 2) * f ^ 2 * wick2 F.γ (Real.sqrt f * x) := by
  have hf0 : f ≠ 0 := ne_of_gt hf
  unfold localInteractionDensity physicalRows
  dsimp
  rw [wick4_conformal_rescale hf, wick2_conformal_rescale hf]
  field_simp [hf0]
  ring

/-! ## 3. Scalar Transport Density `S(K, C; k, b)` and Cocycle Cancellations -/

/-- Scalar transport density `S(K, C; k, b)` from `(18.3)` (`\eqref{tr:scalar}`) and
`(18.5)` (`\eqref{tr:local}`):
`S(K, C; k, b) = -3 k δ^2 - b δ + 12 k^2 (h_C - h_K - 4 δ j_K) + 288 k^3 (t_K - t_C)`
where `δ = γ_C - γ_K`. -/
def scalarTransport (K C : LocalRows) (k b : ℝ) : ℝ :=
  -3 * k * (C.γ - K.γ) ^ 2 - b * (C.γ - K.γ) +
    12 * k ^ 2 * (C.h - K.h - 4 * (C.γ - K.γ) * K.j) +
    288 * k ^ 3 * (K.t - C.t)

def transferResidual (K E : LocalRows) (k b : ℝ) : ℝ :=
  b + 6 * k * (E.γ - K.γ) + 48 * k ^ 2 * (K.j - E.j)

@[simp]
theorem scalarTransport_self (K : LocalRows) (k b : ℝ) :
    scalarTransport K K k b = 0 := by
  unfold scalarTransport
  ring

@[simp]
theorem transferResidual_self (K : LocalRows) (k b : ℝ) :
    transferResidual K K k b = b := by
  unfold transferResidual
  ring

/-- Transitivity of the local residual mass transfer `(K → M → E) = (K → E)`. -/
theorem transferResidual_trans (K M E : LocalRows) (k b : ℝ) :
    transferResidual M E k (transferResidual K M k b) = transferResidual K E k b := by
  unfold transferResidual
  ring

theorem scalarTransport_trans (K M E : LocalRows) (k b : ℝ) :
    scalarTransport K M k b + scalarTransport M E k (transferResidual K M k b) =
      scalarTransport K E k b := by
  unfold scalarTransport transferResidual
  ring

theorem scalarTransport_sub_common (K E C : LocalRows) (k b : ℝ) :
    scalarTransport K C k b - scalarTransport E C k (transferResidual K E k b) =
      scalarTransport K E k b := by
  unfold scalarTransport transferResidual
  ring

/-- Antisymmetry of `scalarTransport` under reversing `(K, b) ↔ (E, b_E)`. -/
theorem scalarTransport_antisymm (K E : LocalRows) (k b : ℝ) :
    scalarTransport E K k (transferResidual K E k b) = -scalarTransport K E k b := by
  have h := scalarTransport_trans K E K k b
  rw [scalarTransport_self] at h
  linarith

/-- Pointwise single-site algebra linking `localInteractionDensity` and `localVacuumDensity`
at `K` to the `C`-ordered polynomials and `scalarTransport K C k b`. -/
theorem pointwise_transport_decomposition (K C : LocalRows) (k b x : ℝ) :
    -(localInteractionDensity K k b x) + localVacuumDensity K k =
      -(k * wick4 C.γ x +
          (b + 6 * k * (C.γ - K.γ) + 48 * k ^ 2 * K.j) * wick2 C.γ x) +
        localVacuumDensity C k +
        scalarTransport K C k b := by
  unfold localInteractionDensity localVacuumDensity scalarTransport
  rw [wick4_shift C.γ K.γ x, wick2_shift C.γ K.γ x]
  ring

/-! ## 4. Exact Comparison at Finite Graph (`\eqref{tr:residual}` and `\eqref{tr:scalar}`) -/

section FiniteGraph

variable {ι : Type*} [Fintype ι]

def graphRows (m : ι → ℝ) (C : ι → ι → ℝ) (i : ι) : LocalRows where
  γ := C i i
  j := ∑ j, m j * (C i j) ^ 3
  h := ∑ j, m j * (C i j) ^ 4
  t := ∑ j, ∑ l, m j * m l * (C i j) ^ 2 * (C j l) ^ 2 * (C l i) ^ 2

/-- Common-graph residual quadratic coefficient `b_C` of `(18.2)` (`\eqref{tr:residual}`):
`b_{C,i} = b_i + 6 k_i δ_i + 48 (k_i^2 j_{K,i} - k_i ∑_j m_j k_j C_{ij}^3)`. -/
def graphResidual (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows) (k b : ι → ℝ) (i : ι) : ℝ :=
  b i + 6 * k i * (C i i - (K i).γ) +
    48 * ((k i) ^ 2 * (K i).j - k i * ∑ j, m j * k j * (C i j) ^ 3)

/-- When `k` is constant, `graphResidual` reduces to `transferResidual (K i) (graphRows m C i)`. -/
theorem graphResidual_const (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows)
    (k₀ : ℝ) (b : ι → ℝ) (i : ι) :
    graphResidual m C K (fun _ => k₀) b i =
      transferResidual (K i) (graphRows m C i) k₀ (b i) := by
  unfold graphResidual transferResidual graphRows
  dsimp
  have hsum : k₀ * ∑ j, m j * k₀ * (C i j) ^ 3 = k₀ ^ 2 * ∑ j, m j * (C i j) ^ 3 := by
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hsum]
  ring

/-- Two local conventions `(K, b)` and `(E, b_E)` with the same quartic profile `k` induce
identical common-graph residual `b_C` at site `i` if and only if
`b_E i = transferResidual (K i) (E i) (k i) (b i)`. Notice that both `C_{ii}` and the nonlocal
cubic sum `k_i ∑_j m_j k_j C_{ij}^3` cancel identically. -/
theorem graphResidual_eq_iff (m : ι → ℝ) (C : ι → ι → ℝ) (K E : ι → LocalRows)
    (k b bE : ι → ℝ) (i : ι) :
    graphResidual m C K k b i = graphResidual m C E k bE i ↔
      bE i = transferResidual (K i) (E i) (k i) (b i) := by
  unfold graphResidual transferResidual
  constructor <;> intro h <;> linarith

def commonU (m : ι → ℝ) (C : ι → ι → ℝ) (k bC X : ι → ℝ) : ℝ :=
  ∑ i, m i * (k i * wick4 (C i i) (X i) + bC i * wick2 (C i i) (X i))

def commonW (m : ι → ℝ) (C : ι → ι → ℝ) (k X : ι → ℝ) : ℝ :=
  48 * ∑ i, ∑ j, m i * m j * k i * k j * (C i j) ^ 3 * wick2 (C i i) (X i)

def commonA2 (m : ι → ℝ) (C : ι → ι → ℝ) (k : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, m i * m j * (k i) ^ 2 * (C i j) ^ 4

def commonA3 (m : ι → ℝ) (C : ι → ι → ℝ) (k : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, m i * m j * m l * (k i) ^ 3 * (C i j) ^ 2 * (C j l) ^ 2 * (C l i) ^ 2

/-- Local interaction action `∑_i m_i (k_i :X_i^4:_{K_i} + (b_i + 48 k_i^2 j_{K,i}) :X_i^2:_{K_i})`. -/
def localAction (m : ι → ℝ) (K : ι → LocalRows) (k b X : ι → ℝ) : ℝ :=
  ∑ i, m i * localInteractionDensity (K i) (k i) (b i) (X i)

/-- Local vacuum subtraction `∑_i m_i (-12 k_i^2 h_{K,i} + 288 k_i^3 t_{K,i})`. -/
def localVacuumSum (m : ι → ℝ) (K : ι → LocalRows) (k : ι → ℝ) : ℝ :=
  ∑ i, m i * localVacuumDensity (K i) (k i)

/-- Constant field-independent shift gained by `localAction` over `commonU + commonW`. -/
def actionScalarShift (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows) (k b : ι → ℝ) : ℝ :=
  ∑ i, m i *
    (3 * k i * (C i i - (K i).γ) ^ 2 +
      b i * (C i i - (K i).γ) +
      48 * (k i) ^ 2 * (C i i - (K i).γ) * (K i).j)

/-- Common vacuum combination `-12 A_2 + 288 A_3` equals `∑_i m_i localVacuumDensity (graphRows i)`. -/
theorem commonVacuum_eq_sum_graphRows (m : ι → ℝ) (C : ι → ι → ℝ) (k : ι → ℝ) :
    -12 * commonA2 m C k + 288 * commonA3 m C k =
      ∑ i, m i * localVacuumDensity (graphRows m C i) (k i) := by
  unfold commonA2 commonA3 localVacuumDensity graphRows
  dsimp
  have h2 :
      -12 * ∑ i, ∑ j, m i * m j * (k i) ^ 2 * (C i j) ^ 4 =
        ∑ i, m i * (-12 * (k i) ^ 2 * ∑ j, m j * (C i j) ^ 4) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 :
      288 * ∑ i, ∑ j, ∑ l,
          m i * m j * m l * (k i) ^ 3 * (C i j) ^ 2 * (C j l) ^ 2 * (C l i) ^ 2 =
        ∑ i, m i *
          (288 * (k i) ^ 3 *
            ∑ j, ∑ l, m j * m l * (C i j) ^ 2 * (C j l) ^ 2 * (C l i) ^ 2) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Pointwise-in-`X` decomposition of the finite-graph local interaction into `commonU + commonW`
plus `actionScalarShift`. -/
theorem localAction_eq_common_add_shift (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows)
    (k b X : ι → ℝ) :
    localAction m K k b X =
      commonU m C k (graphResidual m C K k b) X + commonW m C k X +
        actionScalarShift m C K k b := by
  unfold localAction commonU commonW graphResidual actionScalarShift localInteractionDensity
  have hW :
      48 * ∑ i, ∑ j, m i * m j * k i * k j * (C i j) ^ 3 * wick2 (C i i) (X i) =
        ∑ i, m i * ((48 * k i * ∑ j, m j * k j * (C i j) ^ 3) * wick2 (C i i) (X i)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hW, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [wick4_shift (C i i) (K i).γ (X i), wick2_shift (C i i) (K i).γ (X i)]
  ring

/-- Exact finite-graph exponent-plus-vacuum identity proving `(18.2)` and `(18.3)`:
for every field configuration `X`,
`(-localAction + localVacuumSum) - (-(commonU + commonW) - 12 A_2 + 288 A_3)`
equals `∑_i m_i S(K_i, C_i; k_i, b_i)`. -/
theorem finite_graph_subtracted_exponent_diff (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows)
    (k b X : ι → ℝ) :
    (-localAction m K k b X + localVacuumSum m K k) -
      (-(commonU m C k (graphResidual m C K k b) X + commonW m C k X) -
        12 * commonA2 m C k + 288 * commonA3 m C k) =
      ∑ i, m i * scalarTransport (K i) (graphRows m C i) (k i) (b i) := by
  rw [localAction_eq_common_add_shift m C K k b X]
  have hvac := commonVacuum_eq_sum_graphRows m C k
  have hgoal :
      (-(commonU m C k (graphResidual m C K k b) X + commonW m C k X +
          actionScalarShift m C K k b) + localVacuumSum m K k) -
        (-(commonU m C k (graphResidual m C K k b) X + commonW m C k X) -
          12 * commonA2 m C k + 288 * commonA3 m C k) =
        -actionScalarShift m C K k b + localVacuumSum m K k -
          (-12 * commonA2 m C k + 288 * commonA3 m C k) := by
    ring
  rw [hgoal, hvac]
  unfold actionScalarShift localVacuumSum localVacuumDensity scalarTransport graphRows
  dsimp
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Local subtracted log integral on a measure space `(ι → ℝ, μ)`:
`log ∫ exp(-localAction) dμ + localVacuumSum`. -/
def localSubtractedLogIntegral (μ : MeasureTheory.Measure (ι → ℝ))
    (m : ι → ℝ) (K : ι → LocalRows) (k b : ι → ℝ) : ℝ :=
  Real.log (∫ X, Real.exp (-localAction m K k b X) ∂μ) + localVacuumSum m K k

def commonSubtractedLogIntegral (μ : MeasureTheory.Measure (ι → ℝ))
    (m : ι → ℝ) (C : ι → ι → ℝ) (k bC : ι → ℝ) : ℝ :=
  Real.log (∫ X, Real.exp (-(commonU m C k bC X + commonW m C k X)) ∂μ) -
    12 * commonA2 m C k + 288 * commonA3 m C k

theorem localSubtractedLogIntegral_sub_common
    (μ : MeasureTheory.Measure (ι → ℝ))
    (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows) (k b : ι → ℝ)
    (hZ : (∫ X, Real.exp (-(commonU m C k (graphResidual m C K k b) X + commonW m C k X)) ∂μ) ≠ 0) :
    localSubtractedLogIntegral μ m K k b -
        commonSubtractedLogIntegral μ m C k (graphResidual m C K k b) =
      ∑ i, m i * scalarTransport (K i) (graphRows m C i) (k i) (b i) := by
  unfold localSubtractedLogIntegral commonSubtractedLogIntegral
  have hexp :
      (fun X : ι → ℝ => Real.exp (-localAction m K k b X)) =
        fun X : ι → ℝ =>
          Real.exp (-actionScalarShift m C K k b) *
            Real.exp (-(commonU m C k (graphResidual m C K k b) X + commonW m C k X)) := by
    ext X
    rw [localAction_eq_common_add_shift m C K k b X, ← Real.exp_add]
    congr 1
    ring
  rw [hexp, MeasureTheory.integral_const_mul]
  have he0 : Real.exp (-actionScalarShift m C K k b) ≠ 0 := Real.exp_ne_zero _
  rw [Real.log_mul he0 hZ, Real.log_exp]
  have hvac := commonVacuum_eq_sum_graphRows m C k
  have hlin :
      (-actionScalarShift m C K k b +
          Real.log (∫ X, Real.exp (-(commonU m C k (graphResidual m C K k b) X +
            commonW m C k X)) ∂μ) +
          localVacuumSum m K k) -
        (Real.log (∫ X, Real.exp (-(commonU m C k (graphResidual m C K k b) X +
            commonW m C k X)) ∂μ) -
          12 * commonA2 m C k + 288 * commonA3 m C k) =
        -actionScalarShift m C K k b + localVacuumSum m K k -
          (-12 * commonA2 m C k + 288 * commonA3 m C k) := by
    ring
  rw [hlin, hvac]
  unfold actionScalarShift localVacuumSum localVacuumDensity scalarTransport graphRows
  dsimp
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-! ## 5. Regional Prescriptions, Fixed Bare Exterior Action, and Buffer Separation -/

section RegionalBuffer

variable [DecidableEq ι]

/-- Effective local-or-exterior reference rows: uses `K i` inside the chart `Ω` and the common
graph rows `graphRows m C i` on the exterior `Ωᶜ`. -/
def regionalRows (Ω : Finset ι) (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows) (i : ι) :
    LocalRows :=
  if i ∈ Ω then K i else graphRows m C i

def regionalBareParam (Ω : Finset ι) (m : ι → ℝ) (C : ι → ι → ℝ)
    (k b β_ext : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ Ω then b i else β_ext i - 48 * (k i) ^ 2 * (graphRows m C i).j

/-- Regional action using the local prescription `(K, k, b)` inside `Ω` and the fixed bare
exterior action `k_i :X_i^4:_C + β_{ext,i} :X_i^2:_C` outside `Ω`. -/
def regionalAction (Ω : Finset ι) (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows)
    (k b β_ext X : ι → ℝ) : ℝ :=
  ∑ i, m i *
    (if i ∈ Ω then
      localInteractionDensity (K i) (k i) (b i) (X i)
    else
      k i * wick4 (C i i) (X i) + β_ext i * wick2 (C i i) (X i))

/-- Regional action coincides with `localAction` for `(regionalRows, regionalBareParam)`. -/
theorem regionalAction_eq_localAction (Ω : Finset ι) (m : ι → ℝ) (C : ι → ι → ℝ)
    (K : ι → LocalRows) (k b β_ext X : ι → ℝ) :
    regionalAction Ω m C K k b β_ext X =
      localAction m (regionalRows Ω m C K) k (regionalBareParam Ω m C k b β_ext) X := by
  unfold regionalAction localAction regionalRows regionalBareParam localInteractionDensity
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hi : i ∈ Ω
  · simp [hi]
  · simp [hi, graphRows]

/-- Common residual `b_C` induced by the regional prescription: uses `(18.2)` on `Ω` (including
the buffer) and `β_{ext,i} - 48 k_i ∑_j m_j k_j C_{ij}^3` on the exterior `Ωᶜ`. -/
def regionalResidual (Ω : Finset ι) (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows)
    (k b β_ext : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ Ω then
    graphResidual m C K k b i
  else
    β_ext i - 48 * k i * ∑ j, m j * k j * (C i j) ^ 3

theorem graphResidual_regional_eq (Ω : Finset ι) (m : ι → ℝ) (C : ι → ι → ℝ)
    (K : ι → LocalRows) (k b β_ext : ι → ℝ) (i : ι) :
    graphResidual m C (regionalRows Ω m C K) k (regionalBareParam Ω m C k b β_ext) i =
      regionalResidual Ω m C K k b β_ext i := by
  unfold regionalResidual regionalRows regionalBareParam
  by_cases hi : i ∈ Ω
  · simp [hi, graphResidual]
  · simp [hi, graphResidual, graphRows]
    ring

theorem regionalResidual_exterior_diff
    (Ω Ω₀ : Finset ι) (hΩ₀ : Ω₀ ⊆ Ω)
    (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows)
    (k k' b b' β_ext : ι → ℝ)
    (hk_supp : ∀ j, j ∉ Ω₀ → k' j = k j)
    {i : ι} (hi : i ∉ Ω) :
    regionalResidual Ω m C K k' b' β_ext i - regionalResidual Ω m C K k b β_ext i =
      -48 * k i * ∑ j ∈ Ω₀, m j * (k' j - k j) * (C i j) ^ 3 := by
  have hi₀ : i ∉ Ω₀ := fun h => hi (hΩ₀ h)
  have hki : k' i = k i := hk_supp i hi₀
  unfold regionalResidual
  simp only [hi, ↓reduceIte, hki]
  have hsum :
      (∑ j, m j * k' j * (C i j) ^ 3) - (∑ j, m j * k j * (C i j) ^ 3) =
        ∑ j ∈ Ω₀, m j * (k' j - k j) * (C i j) ^ 3 := by
    rw [← Finset.sum_sub_distrib]
    have hterm :
        (fun j => m j * k' j * (C i j) ^ 3 - m j * k j * (C i j) ^ 3) =
          fun j => m j * (k' j - k j) * (C i j) ^ 3 := by
      ext j
      ring
    rw [hterm]
    symm
    refine Finset.sum_subset (Finset.subset_univ Ω₀) ?_
    intro j _ hj
    rw [hk_supp j hj]
    ring
  calc
    (β_ext i - 48 * k i * ∑ j, m j * k' j * (C i j) ^ 3) -
        (β_ext i - 48 * k i * ∑ j, m j * k j * (C i j) ^ 3)
      = -48 * k i * ((∑ j, m j * k' j * (C i j) ^ 3) - (∑ j, m j * k j * (C i j) ^ 3)) := by
          ring
    _ = -48 * k i * ∑ j ∈ Ω₀, m j * (k' j - k j) * (C i j) ^ 3 := by rw [hsum]

/-- Regional scalar transport sum vanishes outside `Ω`, and when `(k', b') = (k, b)` outside
`Ω₀ ⊆ Ω`, the profile difference of scalar transport sums localizes strictly to `Ω₀`. -/
theorem regional_scalarTransport_profile_diff
    (Ω Ω₀ : Finset ι) (hΩ₀ : Ω₀ ⊆ Ω)
    (m : ι → ℝ) (C : ι → ι → ℝ) (K : ι → LocalRows)
    (k k' b b' β_ext : ι → ℝ)
    (hk_supp : ∀ j, j ∉ Ω₀ → k' j = k j)
    (hb_supp : ∀ j, j ∉ Ω₀ → b' j = b j) :
    (∑ i, m i * scalarTransport (regionalRows Ω m C K i) (graphRows m C i)
        (k' i) (regionalBareParam Ω m C k' b' β_ext i)) -
      (∑ i, m i * scalarTransport (regionalRows Ω m C K i) (graphRows m C i)
        (k i) (regionalBareParam Ω m C k b β_ext i)) =
      ∑ i ∈ Ω₀, m i *
        (scalarTransport (K i) (graphRows m C i) (k' i) (b' i) -
          scalarTransport (K i) (graphRows m C i) (k i) (b i)) := by
  rw [← Finset.sum_sub_distrib]
  symm
  calc
    ∑ i ∈ Ω₀, m i *
        (scalarTransport (K i) (graphRows m C i) (k' i) (b' i) -
          scalarTransport (K i) (graphRows m C i) (k i) (b i))
      = ∑ i ∈ Ω₀,
          (m i * scalarTransport (regionalRows Ω m C K i) (graphRows m C i)
              (k' i) (regionalBareParam Ω m C k' b' β_ext i) -
            m i * scalarTransport (regionalRows Ω m C K i) (graphRows m C i)
              (k i) (regionalBareParam Ω m C k b β_ext i)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi₀
          have hi : i ∈ Ω := hΩ₀ hi₀
          simp only [regionalRows, regionalBareParam, hi, ↓reduceIte]
          ring
    _ = ∑ i,
          (m i * scalarTransport (regionalRows Ω m C K i) (graphRows m C i)
              (k' i) (regionalBareParam Ω m C k' b' β_ext i) -
            m i * scalarTransport (regionalRows Ω m C K i) (graphRows m C i)
              (k i) (regionalBareParam Ω m C k b β_ext i)) := by
          refine Finset.sum_subset (Finset.subset_univ Ω₀) ?_
          intro i _ hi₀
          by_cases hi : i ∈ Ω
          · simp [regionalRows, regionalBareParam, hi, hk_supp i hi₀, hb_supp i hi₀]
          · simp [regionalRows, hi, scalarTransport_self]

end RegionalBuffer

end FiniteGraph

end Ordered.Curvature

end
