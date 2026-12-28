-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairComparison
public import Ordered.Proofs.BulkMaximum

/-! Kernel comparison in graph volume. The comparison laws are genuine
Gibbs measures for the same bonds and onsite quartic coefficients.
The hypotheses on the positive-field endpoint are stated in the
normalization of Thermal.MassInterpolation. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk

variable {I : Type} [Fintype I]

def comp (w : I → ℝ) (A B : I → I → ℝ) (i j : I) := ∑ k, w k * A i k * B k j
def square (w f : I → ℝ) := ∑ i, w i * f i ^ 2
def row (w f : I → ℝ) := ∑ i, w i * f i

structure Model (I : Type) [Fintype I] where
  J : I → I → ℝ
  w : I → ℝ
  r : I → ℝ
  l : I → ℝ
  C : I → I → ℝ
  bonds : ∀ i j, 0 ≤ J i j
  sym : ∀ i j, J i j = J j i
  volume : ∀ i, 0 < w i
  quartic : ∀ i, 0 < l i
  free : Pair.Resolvent J w C
  symmetric : ∀ i j, C i j = C j i

namespace Model

variable (g : Model I)

def law := gibbsMeasure g.J 0 g.r g.l
instance prob : IsProbabilityMeasure g.law :=
  isProbabilityMeasure_gibbsMeasure _ _ _ _ g.quartic

def G := Pair.G g.J g.r g.l

theorem nonneg (i j : I) : 0 ≤ g.G i j := nonneg_pair g.bonds g.quartic _ _ _
theorem free_nonneg (i j : I) : 0 ≤ g.C i j := g.free.nonneg g.bonds g.volume i j

theorem symmetry (i j : I) : g.G i j = g.G j i :=
  integral_congr_ae (ae_of_all _ fun x => mul_comm (x i) (x j))

theorem rows (i : I) : row g.w (g.C i) = 1 := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ => g.free k i
  simp only [Finset.sum_sub_distrib,add_mul,Finset.sum_add_distrib,Pair.delta,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  have he : (∑ k, ∑ j, g.J k j * g.C j i) = ∑ k, (∑ j, g.J k j) * g.C k i := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [g.sym]
  rw [he,add_sub_cancel_right] at h
  unfold row
  simpa only [g.symmetric i] using h

def Close (D : ℝ) := ∀ i j, |g.G i j - g.C i j| ≤ D

end Model

theorem comp_le {w : I → ℝ} {B : ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : I → I → ℝ} (hs : ∀ i j, A i j = A j i) (hb : ∀ i, square w (A i) ≤ B)
    (i j : I) : comp w A A i j ≤ B := by
  have h : 2 * comp w A A i j ≤ square w (A i) + square w (A j) := by
    rw [comp,square,square,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hs k j]
    have := hw k
    linear_combination w k * sq_nonneg (A i k - A j k)
  linarith [hb i,hb j]

/-- Apply the total covariance inequality a second time under the
convolution. This uses only the first-power row bound for the connected
pair, and the second-power row bound for the reference. -/
theorem connected {w : I → ℝ} {Γ H : I → I → ℝ} {A B R : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hΓ : ∀ i j, 0 ≤ Γ i j) (hs : ∀ i j, Γ i j = Γ j i)
    (hb : ∀ i, square w (Γ i) ≤ B) (hb0 : 0 ≤ B) (ha : 0 ≤ A)
    (hp : ∀ i j, 0 ≤ H i j) (hs' : ∀ i j, H i j = H j i)
    (hr : ∀ i, row w (H i) ≤ R)
    (ht : ∀ i j, H i j ≤ Γ i j + A * comp w Γ H i j)
    (i j : I) : H i j ≤ Γ i j + A * (B + A * (B * R)) := by
  have hh : comp w Γ H i j ≤ comp w Γ Γ i j + A * comp w (comp w Γ Γ) H i j := by
    refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      mul_le_mul_of_nonneg_left (ht k j) (mul_nonneg (hw k) (hΓ i k))) ?_
    simp only [mul_add,Finset.sum_add_distrib]
    refine add_le_add le_rfl (le_of_eq ?_)
    unfold comp
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  have hhh : comp w (comp w Γ Γ) H i j ≤ B * row w (H j) := by
    rw [comp,row,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hs' k j]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (comp_le hw hs hb i k) (hw k)) (hp j k)).trans_eq (by ring)
  exact (ht i j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hh.trans (add_le_add (comp_le hw hs hb i j) (mul_le_mul_of_nonneg_left
      (hhh.trans (mul_le_mul_of_nonneg_left (hr j) hb0)) ha))) ha))

namespace Model

variable (g : Model I)

def refPair (r₀ : I → ℝ) := Pair.G g.J r₀ g.l

def lowLaw (r₀ : I → ℝ) (A h : ℝ) :=
  gibbsMeasure g.J (fun i => g.w i * h) (fun i => r₀ i - A * g.w i) g.l

def mean (r₀ : I → ℝ) (A h : ℝ) (i : I) := ∫ x, x i ∂g.lowLaw r₀ A h
def cov (r₀ : I → ℝ) (A h : ℝ) (i j : I) :=
  (∫ x, x i * x j ∂g.lowLaw r₀ A h) - g.mean r₀ A h i * g.mean r₀ A h j

theorem cov_sym (r₀ : I → ℝ) (A h : ℝ) (i j : I) :
    g.cov r₀ A h i j = g.cov r₀ A h j i := by
  unfold cov
  rw [mul_comm (g.mean _ _ _ i)]
  exact congrArg (· - _) (integral_congr_ae (ae_of_all _ fun x => mul_comm (x i) (x j)))

/-- Reference comparison and the positive-field endpoint of the thermal
interpolation. No assumption on any entry of g.G. -/
structure Endpoint (r₀ : I → ℝ) (A h B M R : ℝ) : Prop where
  decrement : 0 ≤ A
  span : ∀ i, g.r i ≤ r₀ i ∧ r₀ i ≤ g.r i + A*g.w i
  positive : 0 ≤ h
  sq : 0 ≤ B
  high : ∀ i, square g.w (g.refPair r₀ i) ≤ B
  magnet : ∀ i, |g.mean r₀ A h i| ≤ M
  connected_nonneg : ∀ i j, 0 ≤ g.cov r₀ A h i j
  susceptibility : ∀ i, row g.w (g.cov r₀ A h i) ≤ R
  observation : ∀ i j, g.cov r₀ A h i j ≤
    g.refPair r₀ i j + A * comp g.w (g.refPair r₀) (g.cov r₀ A h) i j

variable {g} {r₀ : I → ℝ} {A h B M R K : ℝ}

theorem Endpoint.sandwich (e : g.Endpoint r₀ A h B M R) (i j : I) :
    0 ≤ g.G i j - g.refPair r₀ i j ∧
    g.G i j - g.refPair r₀ i j ≤ M^2 + A * (B + A * (B * R)) := by
  have hs : ∀ i j, g.refPair r₀ i j = g.refPair r₀ j i :=
    fun i j => integral_congr_ae (ae_of_all _ fun x => mul_comm (x i) (x j))
  have ht := connected (fun k => (g.volume k).le)
    (nonneg_pair g.bonds g.quartic r₀) hs e.high e.sq e.decrement e.connected_nonneg
    (g.cov_sym r₀ A h) e.susceptibility e.observation i j
  have hw : g.G i j ≤ ∫ x, x i * x j ∂g.lowLaw r₀ A h :=
    monotone_pair g.bonds g.quartic (fun k => sub_le_iff_le_add.mpr (e.span k).2)
      (fun k => mul_nonneg (g.volume k).le e.positive) i j
  have hm : g.mean r₀ A h i * g.mean r₀ A h j ≤ M^2 := by
    rw [pow_two]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul (e.magnet i) (e.magnet j) (abs_nonneg _) ((abs_nonneg _).trans (e.magnet i))))
  refine ⟨sub_nonneg.mpr (monotone_pair g.bonds g.quartic (fun k => (e.span k).1)
    (h := 0) (fun _ => le_rfl) i j),?_⟩
  unfold cov at ht
  unfold refPair
  linarith only [ht,hw,hm]

theorem Endpoint.close (e : g.Endpoint r₀ A h B M R)
    (hd : ∀ i j, |g.refPair r₀ i j - g.C i j| ≤ K) :
    g.Close (M^2 + A * (B + A * (B * R)) + K) := by
  intro i j
  rw [← sub_add_sub_cancel (g.G i j) (g.refPair r₀ i j) (g.C i j)]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_of_nonneg (e.sandwich i j).1).le.trans (e.sandwich i j).2) (hd i j))

end Model
end Ordered.TruePair
end
