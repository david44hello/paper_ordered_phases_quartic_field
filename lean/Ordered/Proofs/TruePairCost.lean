-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairHeat

/-! The 128th power of the scale norm as a nonnegative finite sum.
The fixed-scale estimate uses the actual Gibbs pushforward. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Block
open Four

variable {I : Type} [Fintype I] {g : Model I} {a s P D V : ℝ}
  {T A : I → I → ℝ}

abbrev Index (I : Type) := I ⊕ (I × I)

def coord (k : Index I) : (I → ℝ) →ₗ[ℝ] ℝ :=
  match k with
  | .inl i => LinearMap.proj i
  | .inr (i,j) => (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j

omit [Fintype I] in
lemma coord_apply (x : I → ℝ) (i j : I) : coord (.inr (i,j)) x = x i - x j := rfl

lemma coord_cont (k : Index I) : Continuous (coord k) :=
  (coord k).continuous_of_finiteDimensional

def act (g : Model I) (T : I → I → ℝ) (x : I → ℝ) (i : I) := smear g.w (T i) x

def costConst (P D V : ℝ) := V * (Moments.constant 63 * P^64) + 4 * inc P D V

namespace Heat

variable (p : Heat g)

def weight (a : ℝ) : Index I → ℝ :=
  Sum.elim g.w (fun (i,j) => g.w i * g.w j * p.W a i j)

def cost (a : ℝ) (x : I → ℝ) :=
  ∑ k : Index I, p.weight a k * (coord k x)^128

def size (a : ℝ) (x : I → ℝ) := p.cost a x ^ ((1:ℝ)/128)

lemma weight_pos (ha : 0 < a) (k : Index I) : 0 ≤ p.weight a k := by
  rcases k with i | ⟨i,j⟩
  · exact (g.volume i).le
  · exact mul_nonneg (mul_nonneg (g.volume i).le (g.volume j).le) (p.w_nonneg ha i j)

lemma cost_pos (ha : 0 < a) (x : I → ℝ) : 0 ≤ p.cost a x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (p.weight_pos ha k) (by positivity)

theorem size_pow (ha : 0 < a) (x : I → ℝ) : p.size a x ^ 128 = p.cost a x := by
  rw [size,← Real.rpow_mul_natCast (p.cost_pos ha x)]
  norm_num

theorem cost_cont (a : ℝ) : Continuous (p.cost a) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul ((coord_cont k).pow _)

theorem cost_convex (ha : 0 < a) : ConvexOn ℝ univ (p.cost a) := by
  refine ⟨convex_univ,fun x _ y _ u v hu hv huv => ?_⟩
  simp only [cost,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [map_add,map_smul,map_smul]
  have h := (show Even 128 by decide).convexOn_pow (𝕜 := ℝ)
  exact (mul_le_mul_of_nonneg_left
    (h.2 (mem_univ (coord k x)) (mem_univ (coord k y)) hu hv huv)
    (p.weight_pos ha k)).trans_eq (by simp only [smul_eq_mul]; ring)

theorem cost_add (ha : 0 < a) (x y : I → ℝ) :
    p.cost a (x+y) ≤ 2^128 * (p.cost a x + p.cost a y) := by
  simp only [cost,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [map_add]
  have hp := (show Even 128 by decide).convexOn_pow (𝕜 := ℝ)
  have h := hp.2 (mem_univ (coord k x)) (mem_univ (coord k y))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,← mul_add,mul_pow] at h
  have h' : (coord k x + coord k y)^128 ≤ 2^128 * ((coord k x)^128 + (coord k y)^128) := by
    linarith only [h,show 0 ≤ (coord k x)^128 by positivity,show 0 ≤ (coord k y)^128 by positivity]
  exact (mul_le_mul_of_nonneg_left h' (p.weight_pos ha k)).trans_eq (by ring)

theorem exact_cost (a : ℝ) (x : I → ℝ) :
    p.cost a x = (∑ i, g.w i * x i^128) +
      avg g.w (p.W a) (fun i j => (x i - x j)^128) := by
  rw [cost,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [weight,coord,avg]

theorem decreasing (ha : 0 < a) (hs : a ≤ s) (x : I → ℝ) :
    p.cost s x ≤ p.cost a x := by
  rw [p.exact_cost, p.exact_cost]
  refine add_le_add le_rfl ?_
  unfold avg
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (p.w_mono ha hs i j)
      (mul_nonneg (g.volume i).le (g.volume j).le)) (by positivity)

theorem fixed_integral (a : ℝ) (T : I → I → ℝ) :
    Value g.law (fun x => p.cost a (act g T x))
      ((∑ i, g.w i * ∫ x, smear g.w (T i) x ^ 128 ∂g.law) +
        avg g.w (p.W a) (jump g T 128)) := by
  have he (x : I → ℝ) (i j : I) :
      act g T x i - act g T x j = smear g.w (fun k => T i k - T j k) x := by
    simp only [act,smear,mul_sub,sub_mul,Finset.sum_sub_distrib]
  have aux {α : Type} [Fintype α] (F : α → (I → ℝ) → ℝ) (c : α → ℝ)
      (h : ∀ k, Value g.law (F k) (c k)) :
      Value g.law (fun x => ∑ k, F k x) (∑ k, c k) := by
    refine ⟨integrable_finsetSum _ fun k _ => (h k).1, ?_⟩
    rw [integral_finsetSum _ (fun k _ => (h k).1)]
    exact Finset.sum_congr rfl fun k _ => (h k).2
  have hv (f : I → ℝ) : Value g.law (fun x => smear g.w f x ^ 128)
      (∫ x, smear g.w f x ^ 128 ∂g.law) := ⟨power_integrable g f _,rfl⟩
  simp_rw [exact_cost,avg,he]
  exact (aux _ _ (fun i => (hv (T i)).scale _)).add
    (aux _ _ (fun i => aux _ _ (fun j => (hv (fun k => T i k - T j k)).scale _)))

theorem fixed (ha : 1 ≤ a) (hP : 0 ≤ P) (ht : Rows g T A (P * Real.sqrt a))
    (hv : ∑ i, g.w i ≤ V)
    (hsecond : ∀ u ∈ Ioc 0 a⁻¹, spread g T (p.H u) 2 ≤ D * Real.sqrt a * (a*u)) :
    (∫ x, p.cost a (act g T x) ∂g.law) ≤ costConst P D V * a^32 := by
  have hd (i) : jump g T 128 i i = 0 := by simp [jump,smear]
  have hh := p.integrate (by linarith : 0 < a) hd (K := inc P D V * a^32)
    (fun u hu => spread_bound ha hu.1 hP ht hv (p.nonneg _ hu.1.le)
      (p.stochastic _ hu.1.le) (hsecond u hu))
  rw [(p.fixed_integral a T).2]
  exact (add_le_add (base_bound ha hP ht hv) hh).trans_eq (by unfold costConst; ring)

end Heat
end Block
end Ordered.TruePair
end
