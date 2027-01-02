-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.SkeletonIBP
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# First Griffiths inequality for the zero-field integrals

The finite graph in §§5 and 7 of the paper.
-/

@[expose] public section
noncomputable section

namespace Ordered.Skeleton

open MeasureTheory Filter Set Topology Ordered.Thermal

open Ordered.Parity LatticeGibbs
open scoped Classical

variable {ι : Type}

def flip (s : ι → Bool) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun X i := spin (s i) * X i
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp; ring

theorem flip_twice (s : ι → Bool) : Function.Involutive (flip s) := by
  intro X
  funext i
  change spin (s i) * (spin (s i) * X i) = X i
  cases s i <;> simp [spin]

variable [Fintype ι]

theorem flip_volume (s : ι → Bool) : MeasurePreserving (flip s) volume volume := by
  have hi : flip s * flip s = 1 := LinearMap.ext (flip_twice s)
  have hd : LinearMap.det (flip s) * LinearMap.det (flip s) = 1 := by
    rw [← map_mul,hi,map_one]
  have ha : |LinearMap.det (flip s)| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,pow_two,hd,Real.sqrt_one]
  have hn : LinearMap.det (flip s) ≠ 0 := abs_pos.mp (by rw [ha]; norm_num)
  refine ⟨(flip s).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,ha,inv_one,
    ENNReal.ofReal_one,one_smul]

def signed (X : ι → ℝ) (s : ι → Bool) (i : ι) := spin (s i) * |X i|

omit [Fintype ι] in
theorem orient (X : ι → ℝ) (s : ι → Bool) :
    flip (Parity.shift (fun i => decide (X i < 0)) s) X = signed X s := by
  funext i
  change spin (Parity.shift _ s i) * X i = _
  rw [signed,spin_shift,mul_assoc]
  by_cases h : X i < 0
  · simp [spin,h,abs_of_neg h]
  · simp [spin,h,abs_of_nonneg (le_of_not_gt h)]

theorem signed_factor (J : ι → ι → ℝ) (m l X : ι → ℝ) (s : ι → Bool) :
    Quartic.weight J 0 m l (signed X s) =
      Real.exp (∑ i, (-(m i/2) * X i^2 - l i * X i^4)) *
        ∏ i, ∏ j, Real.exp ((J i j * |X i| * |X j| / 2) * (spin (s i) * spin (s j))) := by
  unfold Quartic.weight Quartic.logWeight
  simp only [← Real.exp_sum, ← Real.exp_add]
  congr 1
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : |X i|^4 = X i^4 := by rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,pow_mul]
    unfold signed
    have hn : (-|X i|)^4 = X i^4 := by rw [show 4 = 2*2 from rfl,pow_mul,neg_sq,sq_abs,pow_mul]
    cases s i <;> simp [spin,h4,hn]
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold signed
      ring

theorem signed_nonneg (J : ι → ι → ℝ) (m l X : ι → ℝ)
    (hj : ∀ i j, 0 ≤ J i j) (u v : ι) :
    0 ≤ ∑ s : ι → Bool, Quartic.weight J 0 m l (flip s X) *
      (flip s X u * flip s X v) := by
  rw [← Equiv.sum_comp (Parity.shift (fun i => decide (X i < 0)))
    (fun s => Quartic.weight J 0 m l (flip s X) * (flip s X u * flip s X v))]
  simp_rw [orient,signed_factor]
  apply SignPositive.sum_nonneg
  refine .mul (.mul (.const (Real.exp_pos _).le) ?_)
    (.mul (.mul (.coord u) (.const (abs_nonneg (X u))))
      (.mul (.coord v) (.const (abs_nonneg (X v)))))
  apply SignPositive.prod
  intro i _
  apply SignPositive.prod
  intro j _
  exact SignPositive.edge i j (by have := hj i j; positivity)

variable {w : ι → ℝ} {L : ι → ι → ℝ} {r k : ι → ℝ}

/-- Integrate the sign inequality over the entire space. Onsite masses
are unrestricted and only integrability is used for the spin product. -/
theorem pair_nonneg (hw : ∀ i, 0 < w i) (hf : ∀ i j, i ≠ j → L i j ≤ 0)
    (h : Regular w L r k) (u v : ι) : 0 ≤ pair w L r k u v := by
  refine div_nonneg ?_ h.pos.le
  let F := fun X => weight w L r k X * (X u * X v)
  have hF : Integrable F := h.two u v
  have hi (s : ι → Bool) : Integrable (fun X => F (flip s X)) :=
    (flip_volume s).integrable_comp_of_integrable hF
  have he (s : ι → Bool) : (∫ X, F (flip s X)) = ∫ X, F X := by
    have hp := flip_volume s
    have hm : AEStronglyMeasurable F (Measure.map (flip s) volume) := by
      rw [hp.map_eq]; exact hF.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hm,hp.map_eq]
  have hs : 0 ≤ ∫ X, ∑ s : ι → Bool, F (flip s X) := by
    apply integral_nonneg
    intro X
    unfold F
    rw [counting_weight]
    exact signed_nonneg _ _ _ X (edges_nonneg w L hw hf) u v
  rw [integral_finsetSum _ (fun s _ => hi s)] at hs
  simp only [he,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hs
  exact nonneg_of_mul_nonneg_right hs (by positivity)

end Ordered.Skeleton
