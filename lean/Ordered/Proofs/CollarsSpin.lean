-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ScaleWick
public import Mathlib.Algebra.Order.Star.Real

/-!
# Compact spin integrals and changes of Wick ordering

Sections 20, 21 and 23 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Collars

open Filter Topology MeasureTheory Set

open Ordered.Scale

variable {ι : Type} [Fintype ι]

/-- The two local Wick polynomials change by an exactly known quadratic
and scalar. -/
theorem wick_change (C K k b j x : ℝ) :
    k * wick K x true + (b + 48 * k^2 * j) * wick K x false =
      k * wick C x true + (b + 6*k*(C-K) + 48*k^2*j) * wick C x false +
        (3*k*(C-K)^2 + (b+48*k^2*j)*(C-K)) := by
  simp [wick]
  ring

/-- Input graph. The intended μ is the free compact Gaussian of covariance
C. The algebra and the residual bound work for general positive measures. -/
structure Grid (ι : Type) where
  μ : Measure (ι → ℝ)
  w : ι → ℝ
  weight : ∀ i, 0 ≤ w i
  C : ι → ι → ℝ
  sym : ∀ i j, C j i = C i j

structure Rows (ι : Type) where
  γ : ι → ℝ
  j : ι → ℝ
  h : ι → ℝ
  tri : ι → ℝ

def vacuum (k h tri : ℝ) := -12*k^2*h + 288*k^3*tri

def scalar (k b δ j h tri : ℝ) :=
  -3*k*δ^2 - b*δ + 12*k^2*(h-4*δ*j) + 288*k^3*tri

namespace Grid

variable (G : Grid ι) (k b : ι → ℝ)

def graph : Graph ι := ⟨G.w,k,b,G.C,G.C,G.sym,G.sym⟩

def cube (i : ι) := ∑ j, G.w j * (k j * G.C i j ^ 3)

def rows : Rows ι where
  γ i := G.C i i
  j := G.cube (fun _ => 1)
  h i := ∑ j, G.w j * G.C i j ^ 4
  tri i := ∑ j, ∑ l, G.w j * G.w l * triangle G.C i j l

/-- Bare two-vertex action, already in compact Wick ordering. -/
def action (x : ι → ℝ) := single G.w fun i =>
  k i * wick (G.C i i) (x i) true +
    (b i + 48*k i*G.cube k i) * wick (G.C i i) (x i) false

theorem action_eq (x : ι → ℝ) :
    G.action k b x = (G.graph k b).U (fun i z => z i) x +
      (G.graph k b).W (fun i z => z i) x := by
  unfold action single Graph.U Graph.W single pair
  simp only [graph, Graph.site, Graph.wCoeff]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul (b i), ← add_assoc, mul_add, add_right_inj]
  unfold cube
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def weightFn (x : ι → ℝ) := Real.exp (-G.action k b x)

def Z := ∫ x, G.weightFn k b x ∂G.μ

def F := Real.log (G.Z k b)

def compact := G.F k b - 12 * (G.graph k b).A₂ + 288 * (G.graph k b).A₃

theorem compact_eq :
    G.compact k b = G.F k b + single G.w (fun i => vacuum (k i) (G.rows.h i) (G.rows.tri i)) := by
  unfold compact Graph.A₂ Graph.A₃ pair triple single
  simp only [graph, Graph.a₂, Graph.a₃, rows, vacuum]
  rw [sub_eq_add_neg, add_assoc, ← neg_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add]
  congr 1
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- Fixed graph second moments, before Wick centering. -/
structure Spins (D : ℝ) : Prop where
  positive : 0 < G.Z k b
  pair : ∀ i, ∃ u : ℝ, HasMean G.μ (fun x => G.weightFn k b x * x i ^ 2) (G.Z k b * u) ∧
    |u - G.C i i| ≤ D

variable {G k b} {D : ℝ}

theorem Spins.total (P : G.Spins k b D) : HasMean G.μ (G.weightFn k b) (G.Z k b) := by
  refine ⟨?_, rfl⟩
  by_contra h
  exact P.positive.ne (integral_undef h).symm

theorem Spins.centered (P : G.Spins k b D) (i : ι) :
    ∃ v : ℝ, HasMean G.μ (fun x => G.weightFn k b x * wick (G.C i i) (x i) false)
      (G.Z k b * v) ∧ |v| ≤ D := by
  obtain ⟨u,hu,hb⟩ := P.pair i
  refine ⟨u - G.C i i, (hu.add (P.total.mul (-G.C i i))).congr ?_ (by ring), hb⟩
  intro x
  simp [wick]
  ring

/-- Gibbs supporting plane inequality derived directly from exp.
Only the law at the first endpoint is needed. -/
theorem Spins.support (P : G.Spins k b D) {b' : ι → ℝ} (hp : 0 < G.Z k b') :
    G.F k b - G.F k b' ≤ D * single G.w (fun i => |b i - b' i|) := by
  choose v hv hD using P.centered
  let Δ := G.F k b - G.F k b'
  have hdiff (x : ι → ℝ) :
      G.action k b x - G.action k b' x =
        ∑ i, G.w i * (b i - b' i) * wick (G.C i i) (x i) false := by
    unfold action single
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hm := HasMean.sum (fun i => (hv i).mul (G.w i * (b i - b' i)))
  have hL := hm.add (P.total.mul (1 + Δ))
  have hint : Integrable (G.weightFn k b') G.μ := by
    by_contra h
    exact hp.ne (integral_undef h).symm
  have hle := integral_mono hL.1 (hint.const_mul (Real.exp Δ)) (fun x => by
    change (∑ i, G.w i * (b i - b' i) * (G.weightFn k b x * wick (G.C i i) (x i) false))
      + (1 + Δ) * G.weightFn k b x ≤ Real.exp Δ * G.weightFn k b' x
    have he := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (G.action k b x - G.action k b' x + Δ))
      (Real.exp_pos (-G.action k b x)).le
    rw [← Real.exp_add, show G.action k b x - G.action k b' x + Δ + -G.action k b x =
      Δ + -G.action k b' x by ring, Real.exp_add, hdiff] at he
    unfold weightFn
    refine le_trans (le_of_eq ?_) he
    rw [show (∑ i, G.w i * (b i - b' i) * wick (G.C i i) (x i) false) + Δ + 1 =
      (∑ i, G.w i * (b i - b' i) * wick (G.C i i) (x i) false) + (1 + Δ) by ring,
      add_mul _ (1 + Δ), Finset.sum_mul]
    exact congrArg (· + (1 + Δ) * Real.exp (-G.action k b x))
      (Finset.sum_congr rfl fun i _ => by ring))
  rw [hL.2, integral_const_mul, show (∫ x, G.weightFn k b' x ∂G.μ) = G.Z k b' from rfl,
    show Real.exp Δ = G.Z k b / G.Z k b' by
      unfold Δ F; rw [Real.exp_sub, Real.exp_log P.positive, Real.exp_log hp],
    div_mul_cancel₀ _ hp.ne'] at hle
  have hbnd : -(G.Z k b * (D * single G.w (fun i => |b i - b' i|))) ≤
      ∑ i, G.w i * (b i - b' i) * (G.Z k b * v i) := by
    unfold single
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : -(D * |b i - b' i|) ≤ (b i - b' i) * v i := by
      apply neg_le_of_abs_le
      rw [abs_mul, mul_comm D]
      exact mul_le_mul_of_nonneg_left (hD i) (abs_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hi (mul_nonneg (G.weight i) P.positive.le)]
  apply (mul_le_mul_iff_right₀ P.positive).mp
  change G.Z k b * Δ ≤ _
  linarith

theorem Spins.change (P : G.Spins k b D) {b' : ι → ℝ} (Q : G.Spins k b' D) :
    |G.compact k b - G.compact k b'| ≤ D * single G.w (fun i => |b i - b' i|) := by
  rw [compact_eq, compact_eq, add_sub_add_right_eq_sub]
  refine abs_sub_le_iff.mpr ⟨P.support Q.positive, ?_⟩
  simpa only [abs_sub_comm (b' _) (b _)] using Q.support P.positive

end Grid
namespace Grid

variable (G : Grid ι) (K : Rows ι) (k b : ι → ℝ)

def delta (i : ι) := G.C i i - K.γ i

def localAction (x : ι → ℝ) := single G.w fun i =>
  k i * wick (K.γ i) (x i) true + (b i + 48*k i^2*K.j i) * wick (K.γ i) (x i) false

def localPressure :=
  Real.log (∫ x, Real.exp (-G.localAction K k b x) ∂G.μ) +
    single G.w (fun i => vacuum (k i) (K.h i) (K.tri i))

/-- Local part of the residual in the compact convention. -/
def adjusted (i : ι) :=
  b i + 6*k i*G.delta K i + 48*k i^2*(K.j i - G.rows.j i)

/-- Correction for the second vertex. This can persist off the collar. -/
def correction (i : ι) := 48*k i*(k i * G.rows.j i - G.cube k i)

def residual (i : ι) := G.adjusted K k b i + G.correction k i

theorem correction_eq (i : ι) :
    G.correction k i = 48*k i*(∑ j, G.w j * ((k i-k j)*G.C i j^3)) := by
  simp only [correction,rows,cube,one_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

def offset (i : ι) :=
  3*k i*(G.delta K i)^2 + (b i+48*k i^2*K.j i)*G.delta K i

def rowScalar (i : ι) := scalar (k i) (b i) (G.delta K i) (K.j i)
  (G.rows.h i - K.h i) (K.tri i - G.rows.tri i)

theorem action_change (x : ι → ℝ) :
    G.localAction K k b x =
    G.action k (G.residual K k b) x + single G.w (G.offset K k b) := by
  unfold localAction action single
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [wick_change (G.C i i)]
  unfold residual adjusted correction offset delta
  ring

/-- (tr:scalar), including the full two-vertex residual. Normalization of
the underlying Gaussian cancels even if it depends on the grid. -/
theorem local_eq (hp : 0 < G.Z k (G.residual K k b)) :
    G.localPressure K k b =
      G.compact k (G.residual K k b) + single G.w (G.rowScalar K k b) := by
  have hz : (∫ x, Real.exp (-G.localAction K k b x) ∂G.μ) =
      Real.exp (-single G.w (G.offset K k b)) * G.Z k (G.residual K k b) := by
    unfold Z weightFn
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only
      rw [action_change, ← Real.exp_add]; congr 1; ring)
  rw [localPressure, hz, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp,
    compact_eq, F, add_comm (-single _ _), add_assoc, add_assoc, add_right_inj]
  unfold single
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold offset rowScalar scalar vacuum
  ring

end Grid

end Ordered.Collars
