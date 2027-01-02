-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.TruePairFlow
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Lemma
public import Std.Internal.Order.Automation

/-! A common directional derivative for first and second moments with
a linear change in the field or the bare mass. -/

@[expose] public section
noncomputable section
open MeasureTheory QuarticField Filter Set
open scoped Classical ENNReal Topology
namespace Ordered.TruePair

open LatticeGibbs.Quartic Bulk
namespace Tilt
variable {I : Type} [Fintype I]

def Poly (f : (I → ℝ) → ℝ) := ∃ p : MvPolynomial I ℝ, ∀ x, MvPolynomial.eval x p = f x

omit [Fintype I] in
theorem Poly.const (c : ℝ) : Poly (I := I) (fun _ => c) := ⟨MvPolynomial.C c,fun _ => by simp⟩
omit [Fintype I] in
theorem Poly.x (i : I) : Poly (fun y => y i) := ⟨MvPolynomial.X i,fun _ => by simp⟩

omit [Fintype I] in
theorem Poly.mul {f g : (I → ℝ) → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun y => f y * g y) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩

theorem Poly.sum {f : I → (I → ℝ) → ℝ} (hf : ∀ i, Poly (f i)) :
    Poly (fun x => ∑ i, f i x) := by
  choose p h using hf
  exact ⟨∑ i, p i,fun x => by rw [map_sum]; simp only [h]⟩

theorem Poly.integrable {f : (I → ℝ) → ℝ} (hf : Poly f)
    (J : I → I → ℝ) (h r l : I → ℝ) (hl : ∀ i, 0 < l i) :
    Integrable (fun x => weight J h r l x * f x) := by
  obtain ⟨p,hp⟩ := hf
  simp_rw [← hp]
  exact integrable_weight_mul_eval J h r l hl p

structure Family (I : Type) [Fintype I] where
  J : I → I → ℝ
  h : ℝ → I → ℝ
  r : ℝ → I → ℝ
  l : I → ℝ
  pos : ∀ i, 0 < l i
  L : (I → ℝ) → ℝ
  poly : Poly L
  affine : ∀ t x, logWeight J (h t) (r t) l x =
    t * L x + logWeight J (h 0) (r 0) l x

namespace Family
variable (a : Family I)

def W (t : ℝ) := weight a.J (a.h t) (a.r t) a.l
def Z (t : ℝ) := partitionFn a.J (a.h t) (a.r t) a.l
def law (t : ℝ) := gibbsMeasure a.J (a.h t) (a.r t) a.l
def raw (f : (I → ℝ) → ℝ) (s : ℝ) := ∫ x, a.W s x * f x
def mean (f : (I → ℝ) → ℝ) (s : ℝ) := ∫ x, f x ∂a.law s

lemma rearrange (s : ℝ) (x : I → ℝ) :
    a.W s x = Real.exp (s * a.L x + logWeight a.J (a.h 0) (a.r 0) a.l x) := by
  rw [W,weight,a.affine s]

lemma W_deriv (s : ℝ) (x : I → ℝ) :
    HasDerivAt (fun t => a.W t x) (a.W s x * a.L x) s := by
  simp_rw [rearrange]
  simpa using (((hasDerivAt_id' s).mul_const (a.L x)).add_const
    (logWeight a.J (a.h 0) (a.r 0) a.l x)).exp

lemma between (s : ℝ) (x : I → ℝ) {t : ℝ} (ht : t ∈ Ioo (s-1) (s+1)) :
    a.W t x ≤ a.W (s-1) x + a.W (s+1) x := by
  simp_rw [rearrange]
  rcases le_total (a.L x) 0 with hu | hu
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonpos_right ht.1.le hu) le_rfl)) (Real.exp_pos _).le
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_right ht.2.le hu) le_rfl))

lemma raw_deriv {f : (I → ℝ) → ℝ} (hf : Poly f) (s : ℝ) :
    HasDerivAt (a.raw f) (a.raw (fun x => a.L x * f x) s) s := by
  let d (t : ℝ) (x : I → ℝ) := a.W t x * (a.L x * f x)
  have hd (t) : Integrable (d t) :=
    (a.poly.mul hf).integrable a.J (a.h t) (a.r t) _ a.pos
  have hi (t) : Integrable (fun x => a.W t x * f x) :=
    hf.integrable a.J (a.h t) (a.r t) _ a.pos
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun t x => a.W t x * f x) (F' := d)
    (Ioo_mem_nhds (by linarith : s-1 < s) (by linarith : s < s+1))
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi s)
    (hd s).aestronglyMeasurable (bound := fun x => |d (s-1) x| + |d (s+1) x|)
    (ae_of_all _ fun x t ht => by
      have hp (u) : 0 < a.W u x := weight_pos _ _ _ _ _
      simp only [Real.norm_eq_abs,d,abs_mul,abs_of_pos (hp _),← add_mul]
      exact mul_le_mul_of_nonneg_right (a.between s x ht)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    ((hd _).abs.add (hd _).abs)
    (ae_of_all _ fun x t _ => by
      unfold d
      rw [← mul_assoc]
      exact (a.W_deriv t x).mul_const _)).2

lemma deriv {f : (I → ℝ) → ℝ} (hf : Poly f) (s : ℝ) :
    HasDerivAt (a.mean f)
      (a.mean (fun x => a.L x * f x) s - a.mean a.L s * a.mean f s) s := by
  have hz : a.raw (fun _ => 1) = a.Z := by funext t; simp only [raw,mul_one]; rfl
  have he : ∀ u, a.mean u = fun t => a.raw u t / a.Z t :=
    fun u => funext fun t => integral_gibbsMeasure _ _ _ _ a.pos u
  have h₀ := a.raw_deriv (Poly.const 1) s
  rw [hz] at h₀
  simp only [mul_one] at h₀
  have hp : a.Z s ≠ 0 := (partitionFn_pos _ _ _ _ a.pos).ne'
  simp_rw [he]
  convert! (a.raw_deriv hf s).div h₀ hp using 1
  field_simp

end Family
end Tilt
end Ordered.TruePair
end
