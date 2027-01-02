-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonMoments
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Uniform moment bounds as the counting masses increase

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

open Ordered.Parity LatticeGibbs

namespace Gas

variable {ι : Type} [Fintype ι] (A : Gas ι) (m : ι → ℝ)

/-- Griffiths II for the mass derivative. The two-copy proof treats
repeated sites without any exceptions. -/
theorem cov_nonneg (i j k : ι) : 0 ≤ A.cov m i j k := by
  classical
  let μ := A.ν m
  have hμ : IsProbabilityMeasure μ := A.prob m
  let p := fun X : ι → ℝ => X i * X i
  let q := fun X : ι → ℝ => X j * X k
  have hp : Integrable p μ := A.integrable m ((Obs.coord _).mul (Obs.coord _))
  have hq : Integrable q μ := A.integrable m ((Obs.coord _).mul (Obs.coord _))
  have hpq : Integrable (fun X => p X * q X) μ :=
    A.integrable m (((Obs.coord i).mul (Obs.coord i)).mul ((Obs.coord j).mul (Obs.coord k)))
  let f := fun a b (z : Config ι) => U i z * V i z * (U a z * V b z)
  have h (a b : ι) : Integrable (f a b) (μ.prod μ) ∧ 0 ≤ ∫ z, f a b z ∂μ.prod μ := by
    have ht := mixed_marks A.J m A.l A.fer A.pos
      (fun t : Bool => if t then (i,i) else (a,b))
    simpa only [Fintype.prod_bool,ite_true,Bool.false_eq_true,ite_false] using! ht
  have he (z : Config ι) :
      ((p z.1*q z.1 + p z.2*q z.2) - p z.1*q z.2) - q z.1*p z.2 =
        2*(f j k z + f k j z) := by
    simp only [f,U_eq,V_eq,p,q,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have h1 : Integrable (fun z => p z.1*q z.1) (μ.prod μ) := hpq.comp_fst μ
  have h2 : Integrable (fun z => p z.2*q z.2) (μ.prod μ) := hpq.comp_snd μ
  have h3 : Integrable (fun z => p z.1*q z.2) (μ.prod μ) := hp.mul_prod hq
  have h4 : Integrable (fun z => q z.1*p z.2) (μ.prod μ) := hq.mul_prod hp
  have hab : Integrable (fun z => p z.1*q z.1 + p z.2*q z.2) (μ.prod μ) := h1.add h2
  have hab' : Integrable (fun z => p z.1*q z.1 + p z.2*q z.2 - p z.1*q z.2) (μ.prod μ) :=
    hab.sub h3
  have H₀ := integral_congr_ae (μ := μ.prod μ) (Eventually.of_forall he)
  rw [integral_sub hab' h4,integral_sub hab h3,integral_add h1 h2,
    integral_prod_mul p q,integral_prod_mul q p,
    integral_const_mul,integral_add (h j k).1 (h k j).1] at H₀
  have hfst : (∫ z : (ι → ℝ) × (ι → ℝ), p z.1*q z.1 ∂μ.prod μ) =
      ∫ X, p X*q X ∂μ := by rw [integral_prod _ h1]; simp
  have hsnd : (∫ z : (ι → ℝ) × (ι → ℝ), p z.2*q z.2 ∂μ.prod μ) =
      ∫ X, p X*q X ∂μ := by rw [integral_prod _ h2]; simp
  rw [hfst,hsnd] at H₀
  have hval : A.H m i i j k = ∫ X, p X*q X ∂μ := by
    unfold H E
    exact integral_congr_ae (Eventually.of_forall fun X => by unfold p q; ring)
  rw [cov,hval]
  change 0 ≤ (∫ X, p X*q X ∂μ) - (∫ X, p X ∂μ)*(∫ X, q X ∂μ)
  linarith only [H₀,(h j k).2,(h k j).2]

theorem two_le (i j : ι) : 2*A.G m i j ≤ A.G m i i + A.G m j j := by
  have h (x y) := A.integrable m ((Obs.coord x).mul (Obs.coord y))
  unfold G E
  rw [← integral_const_mul,← integral_add (h i i) (h j j)]
  exact integral_mono ((h i j).const_mul _) ((h i i).add (h j j))
    (fun X => by dsimp; linarith [sq_nonneg (X i-X j)])

theorem equation [DecidableEq ι] (i j : ι) :
    m i * A.G m i j + 4*A.l i * A.H m i i i j - ∑ k, A.J i k * A.G m k j =
      if i = j then (1:ℝ) else 0 := by
  have he := Skeleton.equation (fun _ : ι => one_pos)
    (L := fun x y => -A.J x y)
    (fun x y => by rw [A.sym x y]) (regular_quartic (fun _ => one_pos) A.pos _ m) i j
  simp only [matAct,neg_mul,Finset.sum_neg_distrib,inv_one,← A.G_eq,← A.H_eq] at he
  linarith only [he]

/-- Uniformity is required only on the orthant m ≥ r of this one fixed
finite graph. M can depend on every edge, mass and quartic. -/
theorem bounds (r : ι → ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ m ≥ r, (∀ i j, A.G m i j ≤ B) ∧
      ∀ i j k l, |A.H m i j k l| ≤ B := by
  classical
  let F := fun i => 1 + |r i| + (A.l i)⁻¹ + ∑ j, A.J i j
  let N := 1 + ∑ i, F i
  have hF (i) : 0 ≤ F i := by
    have := A.pos i
    have h := Finset.sum_nonneg (s := Finset.univ) fun j _ => A.fer i j
    unfold F
    positivity
  have hN : 1 ≤ N := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hF i)
  have hfi (i) : F i ≤ N :=
    (Finset.single_le_sum (fun i _ => hF i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hl (i) : 1 ≤ N*A.l i := by
    have hu := hfi i
    have hr := Finset.sum_nonneg (s := Finset.univ) fun j _ => A.fer i j
    unfold F at hu
    rw [← div_le_iff₀ (A.pos i),one_div]
    linarith [abs_nonneg (r i)]
  have hm (i) : (∑ j, A.J i j) - r i ≤ N := by
    have h := hfi i
    unfold F at h
    linarith [neg_le_abs (r i), inv_pos.mpr (A.pos i)]
  let R := 1+N+N^4
  let B := R + 4*(N+N^2*R)
  have hn : 0 < N := by linarith
  have hr : 1 ≤ R := by unfold R; linarith [show 0 ≤ N^4 by positivity]
  have hb : R ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B,hr.trans hb,fun u hu => ?_⟩
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun i => A.G u i i) Finset.univ_nonempty
    have hg (i j) : A.G u i j ≤ A.G u x x := by
      linarith only [A.two_le u i j,hx i (Finset.mem_univ _),hx j (Finset.mem_univ _)]
    have hh (i) : 4*A.H u i i i i ≤ N + N^2 * A.G u x x := by
      have he := A.equation u i i
      rw [ite_eq_left rfl] at he
      have hm' : (-u i) * A.G u i i ≤
          (N - ∑ j, A.J i j)*A.G u x x :=
        (mul_le_mul_of_nonneg_right (by linarith [hu i,hm i] : -u i ≤ N-∑ j, A.J i j)
          (A.positive u i i)).trans (mul_le_mul_of_nonneg_left (hg i i) (by
            have hi := hfi i; unfold F at hi
            linarith [inv_pos.mpr (A.pos i),abs_nonneg (r i)]))
      have hs : ∑ j, A.J i j * A.G u j i ≤ (∑ j, A.J i j) * A.G u x x := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hg j i) (A.fer i j)
      have hh : 0 ≤ A.H u i i i i := by
        have hc := A.cov_nonneg u i i i
        unfold cov at hc
        nlinarith
      have h₁ : 4*A.l i * A.H u i i i i ≤ 1 + N*A.G u x x := by
        linarith only [he,hm',hs]
      linarith only [mul_le_mul_of_nonneg_left h₁ hn.le,mul_le_mul_of_nonneg_right (hl i) hh]
    have hmx : A.G u x x ≤ R := by
      have h₁ := A.cov_nonneg u x x x
      unfold cov at h₁
      have h₂ : (A.G u x x)^2 ≤ N+N^4 := by
        linarith only [h₁,hh x,sq_nonneg (A.G u x x - N^2),show 0 ≤ N^4 by positivity,hn]
      unfold R
      linarith only [h₂,sq_nonneg (A.G u x x - 1/2)]
    have h₄ (i) : A.H u i i i i ≤ N + N^2*R := by
      have h := mul_le_mul_of_nonneg_left hmx (sq_nonneg N)
      linarith [hh i,show 0 ≤ N^2*R by positivity]
    refine ⟨fun i j => (hg i j).trans (hmx.trans hb),fun i j k l => ?_⟩
    have hi (i) : Integrable (fun X => X i * X i * X i * X i) (A.ν u) :=
      A.integrable u (Obs.quad ..)
    have hsum : Integrable (fun X => X i*X i*X i*X i + X j*X j*X j*X j +
        (X k*X k*X k*X k + X l*X l*X l*X l)) (A.ν u) :=
      ((hi i).add (hi j)).add ((hi k).add (hi l))
    have hu₄ : |A.H u i j k l| ≤ A.H u i i i i + A.H u j j j j +
        (A.H u k k k k + A.H u l l l l) := by
      unfold H E
      rw [← Real.norm_eq_abs, ← integral_add (hi i) (hi j), ← integral_add (hi k) (hi l),
        ← integral_add (by exact (hi i).add (hi j)) (by exact (hi k).add (hi l))]
      apply norm_integral_le_of_norm_le hsum
      filter_upwards with X
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith only [sq_nonneg (X i^2-X j^2),sq_nonneg (X k^2-X l^2),
        sq_nonneg (X i*X j + X k*X l),sq_nonneg (X i*X j - X k*X l),
        sq_nonneg (X i*X j),sq_nonneg (X k*X l)]
    unfold B
    linarith only [hu₄,h₄ i,h₄ j,h₄ k,h₄ l,hr]

end Gas
end Ordered.Skeleton
