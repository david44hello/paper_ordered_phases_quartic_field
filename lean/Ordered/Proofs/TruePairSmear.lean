-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairModel
public import Ordered.Proofs.BulkDiagonal

/-! Schur bound and pullback of linear tests to a common normed space.
The field need only have the given Gibbs law, so an auxiliary independent
Brownian motion can be placed on the same probability space. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
open Four

variable {I : Type} [Fintype I] {D V₀ : ℝ}

def smear (w f x : I → ℝ) := ∑ i, w i * f i * x i
def form (w : I → ℝ) (A : I → I → ℝ) (f : I → ℝ) :=
  ∑ i, ∑ j, w i * f i * (w j * f j) * A i j

theorem measurable_smear (w f : I → ℝ) : Measurable (smear w f) := by
  unfold smear
  fun_prop

theorem power_integrable (g : Model I) (f : I → ℝ) (n : ℕ) :
    Integrable (fun x => smear g.w f x ^ n) g.law := by
  let p : MvPolynomial I ℝ := ∑ i, MvPolynomial.C (g.w i * f i) * MvPolynomial.X i
  have he (x : I → ℝ) : MvPolynomial.eval x (p^n) = smear g.w f x ^ n := by
    rw [map_pow]
    simp only [p,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,smear]
  simp_rw [← he]
  exact integrable_eval g.J 0 g.r g.l g.quartic _

namespace Model

variable (g : Model I)

theorem second (f : I → ℝ) :
    (∫ x, (smear g.w f x)^2 ∂g.law) = form g.w g.G f := by
  have he (x : I → ℝ) : smear g.w f x ^ 2 =
      ∑ i, ∑ j, g.w i * f i * (g.w j * f j) * (x i * x j) := by
    rw [smear,sq,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hi (i j) : Integrable (fun x => g.w i * f i * (g.w j * f j) * (x i * x j)) g.law :=
    (integrable_pair _ _ _ _ g.quartic i j).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

variable {g}

theorem Close.rows (h : g.Close D) (hd : 0 ≤ D) (hv : ∑ i, g.w i ≤ V₀) (i : I) :
    row g.w (g.G i) ≤ 1 + D*V₀ := by
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mp (abs_le.mp (h i j)).2) (g.volume j).le).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [← g.rows i,mul_comm D]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hv hd)

theorem schur (g : Model I) {B : ℝ} (hr : ∀ i, row g.w (g.G i) ≤ B) (f : I → ℝ) :
    form g.w g.G f ≤ B * square g.w f := by
  let A (i j : I) := g.w i * f i ^ 2 * (g.w j * g.G i j)
  have he : form g.w g.G f ≤ (∑ i, ∑ j, (A i j + A j i)) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),form,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold A
    rw [g.symmetry j i]
    have := g.volume i
    have := g.volume j
    have := g.nonneg i j
    linear_combination g.w i * g.w j * g.G i j * sq_nonneg (f i - f j)
  have ht : (∑ i, ∑ j, A i j) ≤ B * square g.w f := by
    rw [square,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold A
    rw [← Finset.mul_sum,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hr i) (mul_nonneg (g.volume i).le (sq_nonneg _))
  simp only [Finset.sum_add_distrib] at he
  rw [Finset.sum_comm (f := fun i j => A j i)] at he
  linarith only [he,ht]

theorem Close.bound (h : g.Close D) (hd : 0 ≤ D) (hv : ∑ i, g.w i ≤ V₀) (f : I → ℝ) :
    (∫ x, (smear g.w f x)^2 ∂g.law) ≤ (1+D*V₀) * square g.w f := by
  rw [g.second]
  exact g.schur (h.rows hd hv) f

section Pullback
variable {Ω V : Type} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {μ : Measure Ω} {X : Ω → I → ℝ}

def linearField (g : Model I) (test : V →ₗ[ℝ] (I → ℝ)) (X : Ω → I → ℝ) :
    V →ₗ[ℝ] (Ω → ℝ) where
  toFun f ω := smear g.w (test f) (X ω)
  map_add' f k := by
    ext ω
    simp [smear,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by
    ext ω
    simp only [map_smul,smear,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

/-- These are the two field conditions of ScaleMatching.Regression.
The contraction can for example be conditional averaging onto graph cells. -/
theorem Close.regression (h : g.Close D) (hd : 0 ≤ D) (hv : ∑ i, g.w i ≤ V₀)
    (hX : Measurable X) (hlaw : μ.map X = g.law)
    (test : V →ₗ[ℝ] (I → ℝ)) (ht : ∀ f, square g.w (test f) ≤ ‖f‖^2) :
    let Φ := g.linearField test X
    (∀ f, MemLp (Φ f) 2 μ) ∧ (∀ f, (∫ ω, Φ f ω ^ 2 ∂μ) ≤ (1+D*V₀)*‖f‖^2) := by
  have hv0 := (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => (g.volume i).le)).trans hv
  have hm (f : V) := measurable_smear g.w (test f)
  constructor
  · intro f
    refine (memLp_two_iff_integrable_sq ((hm f).comp hX).aestronglyMeasurable).mpr ?_
    have hi := power_integrable g (test f) 2
    rw [← hlaw] at hi
    exact hi.comp_measurable hX
  · intro f
    have he := h.bound hd hv (test f)
    rw [← hlaw,integral_map hX.aemeasurable ((hm f).pow_const 2).aestronglyMeasurable] at he
    exact he.trans (mul_le_mul_of_nonneg_left (ht f) (by positivity))

end Pullback
end Model

/-- Realize this model on exactly the graph used by Bulk. -/
def ofScale {p : Parameters} {n : ℕ} {D : Finset Site} {g : Bulk.Graph p n D}
    {d v z : ℝ} (a : Bulk.ScaleData g d v z) (hv : 1 ≤ v) : Model g.I where
  J := g.J
  w := a.ref.w
  r := g.r
  l := g.l
  C := a.ref.C
  bonds := a.ferro.2
  sym := g.sym
  volume := a.weight hv
  quartic := g.pos
  free := a.resolvent
  symmetric i j := a.ref.symC j i

theorem law_ofScale {p : Parameters} {n : ℕ} {D : Finset Site} {g : Bulk.Graph p n D}
    {d v z : ℝ} (a : Bulk.ScaleData g d v z) (hv : 1 ≤ v) :
    (ofScale a hv).law = g.law.toMeasure := by
  change gibbsMeasure g.J 0 g.r g.l = gibbsMeasure g.J g.h g.r g.l
  rw [a.ferro.1]

end Ordered.TruePair
end
