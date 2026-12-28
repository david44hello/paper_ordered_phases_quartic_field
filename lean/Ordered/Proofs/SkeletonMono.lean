-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonMoments
public import Ordered.Proofs.Parity

/-!
# Deleting ferromagnetic bonds decreases the zero-field pair

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

open Ordered.Parity LatticeGibbs.Quartic
open scoped Classical

namespace Monotonicity

variable {ι : Type} [Fintype ι] (J K : ι → ι → ℝ) (m n l : ι → ℝ)

def mixed (z : Config ι) := LatticeGibbs.Quartic.weight J 0 m l z.1 *
  LatticeGibbs.Quartic.weight K 0 n l z.2

omit [Fintype ι] in
theorem edge (i j : ι) (z : Config ι) :
    (1/2 : ℝ) * (J i j*z.1 i*z.1 j + K i j*z.2 i*z.2 j) =
    ((J i j+K i j)/4 * (U i z*U j z) + (J i j+K i j)/4 * (V i z*V j z)) +
    ((J i j-K i j)/4 * (U i z*V j z) + (J i j-K i j)/4 * (V i z*U j z)) := by
  simp only [U_eq,V_eq,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem factor (z : Config ι) :
    mixed J K m n l z =
      (Real.exp (onsite (fun i => (m i+n i)/2) l z) *
        ∏ i, Real.exp ((n i-m i)/2 * (U i z*V i z))) *
        ∏ i, ∏ j, (Real.exp ((J i j+K i j)/4 * (U i z*U j z)) *
            Real.exp ((J i j+K i j)/4 * (V i z*V j z))) *
          (Real.exp ((J i j-K i j)/4 * (U i z*V j z)) *
            Real.exp ((J i j-K i j)/4 * (V i z*U j z))) := by
  unfold mixed LatticeGibbs.Quartic.weight
  simp only [← Real.exp_sum,← Real.exp_add]
  unfold logWeight onsite
  rw [add_add_add_comm]
  apply congrArg Real.exp
  apply congrArg₂ (· + ·)
  · rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply,U_eq,V_eq,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [← mul_add]
  simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, edge]

variable {J K m n}

theorem positive (hj : ∀ i j, K i j ≤ J i j) (hk : ∀ i j, 0 ≤ K i j)
    (hm : m ≤ n) (z : Config ι) :
    SignPositive (fun s => mixed J K m n l (orbit z s)) := by
  have ho (s : ι × Bool → Bool) : onsite (fun i => (m i+n i)/2) l (orbit z s) =
      onsite (fun i => (m i+n i)/2) l z := onsite_swapSigns _ _ _ _
  simp_rw [factor, ho]
  refine .mul (.mul (.const (Real.exp_pos _).le) ?_) ?_
  · apply SignPositive.prod
    intro i _
    exact orbit_edge z (i,false) (i,true)
      (div_nonneg (sub_nonneg.mpr (hm i)) (by norm_num))
  apply SignPositive.prod
  intro i _
  apply SignPositive.prod
  intro j _
  have hs := div_nonneg (add_nonneg ((hk i j).trans (hj i j)) (hk i j))
    (by norm_num : (0:ℝ) ≤ 4)
  have hd := div_nonneg (sub_nonneg.mpr (hj i j)) (by norm_num : (0:ℝ) ≤ 4)
  exact .mul (.mul (orbit_edge z (i,false) (j,false) hs) (orbit_edge z (i,true) (j,true) hs))
    (.mul (orbit_edge z (i,false) (j,true) hd) (orbit_edge z (i,true) (j,false) hd))

theorem sum_nonneg (hj : ∀ i j, K i j ≤ J i j) (hk : ∀ i j, 0 ≤ K i j)
    (hm : m ≤ n) (i j : ι) (z : Config ι) :
    0 ≤ ∑ s : ι × Bool → Bool, mixed J K m n l (swapSigns s z) *
      ((swapSigns s z).1 i*(swapSigns s z).1 j - (swapSigns s z).2 i*(swapSigns s z).2 j) := by
  have h (a b : ι) : SignPositive (fun s => U a (orbit z s) * V b (orbit z s)) := by
    simp only [U,V,rot_orbit]
    exact .mul (.mul (.const (abs_nonneg _)) (.coord _)) (.mul (.const (abs_nonneg _)) (.coord _))
  have he (x : Config ι) : x.1 i*x.1 j - x.2 i*x.2 j = U i x*V j x + U j x*V i x := by
    simp only [U_eq,V_eq,div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  classical
  rw [← Equiv.sum_comp (shift (orientation z))]
  simp_rw [he]
  exact ((positive l hj hk hm z).mul ((h i j).add (h j i))).sum_nonneg

/-- Increasing edge weights, or decreasing onsite quadratic coefficients,
increases every zero-field pair. No sign requirement on m,n. -/
theorem pair (hj : ∀ i j, K i j ≤ J i j) (hk : ∀ i j, 0 ≤ K i j)
    (hm : m ≤ n) (hl : ∀ i, 0 < l i) (i j : ι) :
    pairMean K 0 n l i j ≤ pairMean J 0 m l i j := by
  classical
  let f := LatticeGibbs.Quartic.weight J 0 m l
  let g := LatticeGibbs.Quartic.weight K 0 n l
  let p := fun x : ι → ℝ => x i*x j
  let u := fun x => f x * p x
  let v := fun x => g x * p x
  have hu : Integrable u := (integrable_weight_mul_eval J 0 m l hl
    (MvPolynomial.X i * MvPolynomial.X j)).congr (Eventually.of_forall fun x => by
      unfold u f p
      dsimp only
      erw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_X])
  have hv : Integrable v := (integrable_weight_mul_eval K 0 n l hl
    (MvPolynomial.X i * MvPolynomial.X j)).congr (Eventually.of_forall fun x => by
      unfold v g p
      dsimp only
      erw [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_X])
  have ha := hu.mul_prod (integrable_weight K 0 n l hl)
  have hb := (integrable_weight J 0 m l hl).mul_prod hv
  let W := fun z : Config ι => mixed J K m n l z * (p z.1 - p z.2)
  have hw : W = fun z => u z.1*g z.2 - f z.1*v z.2 := by
    funext z
    unfold W u v mixed f g
    ring
  have hi : Integrable W := by
    rw [hw,Measure.volume_eq_prod]
    exact ha.sub hb
  have he := integral_nonneg_of_sign_sum hi (sum_nonneg l hj hk hm i j)
  rw [hw,Measure.volume_eq_prod,integral_sub ha hb,integral_prod_mul u g,
    integral_prod_mul f v] at he
  rw [pairMean_eq,pairMean_eq,div_le_div_iff₀
    (partitionFn_pos K 0 n l hl) (partitionFn_pos J 0 m l hl)]
  exact (mul_comm _ _).le.trans (sub_nonneg.mp he)

end Monotonicity
end Ordered.Skeleton
