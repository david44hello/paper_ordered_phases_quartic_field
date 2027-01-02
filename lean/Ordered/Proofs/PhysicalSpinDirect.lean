-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.PhysicalSpinEnvelope

/-! The physical diagonal conclusion of PositiveField.reference via
a differential estimate on connected rows. Unlike the Gaussian channel
constructor, this argument never evaluates a signed-field gas. -/

@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.TruePair

namespace Flow

variable {I : Type} [Fintype I] {w k r u : I → ℝ} {L : I → I → ℝ}
  {B k₀ k₁ A h H : ℝ}

lemma rows (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (hh : 0 < h) (r : I → ℝ) (a : ℝ) (i : I) :
    row w (connected w k r L h a i) ≤ mean w k r L h a i / h :=
  Field.susceptibility _ _ _ _ (bond_nonneg hw hL) (quart_pos hw hk)
    (fun j => (hw j).le) hh i

lemma maximum (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (hh : 0 < h) (r : I → ℝ)
    (i : I) (a U : ℝ) (hu : ∀ j, mean w k r L h a j ≤ U) :
    dmean w k r L h a i ≤ U^2/h := by
  have h₀ := (mean_nonneg hw hL hk hh r a i).trans (hu i)
  have hc : ∀ j, 0 ≤ connected w k r L h a i j :=
    fkg (bond_nonneg hw hL) (quart_pos hw hk) (field_pos hw hh.le) _ i
  have hr := (rows hw hL hk hh r a i).trans (div_le_div_of_nonneg_right (hu i) hh.le)
  refine (mean_ghs hw hL hk hh.le i).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_right hr h₀).trans_eq (by ring : U/h*U = U^2/h)))
  rw [row,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j)
    (mul_nonneg (hw j).le (hc j))

lemma mean_zero (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk₀ : 0 < k₀) (hk : ∀ i, k₀ ≤ k i) (hu : ∀ i, k i ≤ k₁)
    (hh : 0 < h) (he : H^3 = h/(2*k₀))
    (hr : ∀ i, wL2Sq w (pair w k r L i) ≤ B)
    (hs : 1/2 ≤ 1 - 36*k₁*B)
    (hv : ∀ i, 0 ≤ r i + 12 * k i * pair w k r L i i -
      96*k i * ∑ j, w j*k j*pair w k r L i j ^ 3)
    (i : I) : mean w k r L h 0 i ≤ H := by
  obtain ⟨x,_,hx⟩ := Finset.univ.exists_max_image (mean w k r L h 0) ⟨i,Finset.mem_univ _⟩
  have hi := fun j => hx j (Finset.mem_univ j)
  have hp (j) := hk₀.trans_le (hk j)
  have h₀ := mean_nonneg hw hL hp hh r 0 x
  have h₁ := hL.nonneg_at_max (mean w k r L h 0) hi
  have h₂ := mul_le_mul_of_nonneg_left (third_lower hw hL hp hu hh.le r x hi)
    (show 0 ≤ 4 * k x from mul_nonneg (by norm_num) (hp x).le)
  have h₃ := mul_nonneg (show 0 ≤ 144*k x*k₁*mean w k r L h 0 x ^ 3 by
    have := hp x; have := (hp x).trans_le (hu x); positivity)
    (sub_nonneg.mpr (hr x))
  have hh' := mul_nonneg (hv x) h₀
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul (hk x) hs (by norm_num) (hp x).le) (pow_nonneg h₀ 3)
  have h₅ : 2*k₀*(mean w k r L h 0 x)^3 ≤ h := by
    linarith only [h₁,h₂,h₃,hh',h₄,eom hw hL hp r h x]
  refine (hi i).trans ((show Odd 3 by decide).strictMono_pow.le_iff_le.mp ?_)
  rw [he,le_div_iff₀' (by positivity)]
  exact h₅

lemma initial_energy (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk : ∀ i, 0 < k i) (hh : 0 < h)
    (hr : ∀ i, wL2Sq w (pair w k r L i) ≤ B) (i : I) :
    energy w k r L h i 0 ≤ B := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hr i)
  have hc : 0 ≤ connected w k r L h 0 i j :=
    fkg (bond_nonneg hw hL) (quart_pos hw hk) (field_pos hw hh.le) _ i j
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc ?_ 2) (hw j).le
  let g : Mass.System I := ⟨bond w L,quart w k,bond_nonneg hw hL,bond_symm hL,quart_pos hw hk⟩
  rw [connected,coeff_zero]
  exact (Mass.System.cov_le (g := g) (q := quad w r L) (field_pos hw hh.le) j i).2

/-- Use the average of the two squared rows as integrating variable.
Each row obeys the same affine differential inequality. -/
theorem pair_gain (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L) (hk : ∀ i, 0 < k i)
    (ha : 0 ≤ A) (hh : 0 < h) (hp : 0 < H) (hB : 0 ≤ B) (hsmall : A*H/h ≤ 1/2)
    (hm : ∀ i, mean w k r L h 0 i ≤ H) (hr : ∀ i, wL2Sq w (pair w k r L i) ≤ B) (i j : I) :
    raw w k r L h A i j - raw w k r L h 0 i j ≤ 2*A*(B + 8*(H/h)*H^2) := by
  refine scalar ha hp hh hB hsmall
    (F := fun t => (energy w k r L h i t + energy w k r L h j t)/2)
    (F' := fun t => (speed w k r L h i t + speed w k r L h j t)/2)
    (E := fun t => raw w k r L h t i j) (E' := fun t => rate w k r L h t i j)
    (fun t => ((energy_deriv hw hk i t).add (energy_deriv hw hk j t)).div_const 2)
    (raw_deriv hw hk i j) ?_ ?_
  · linarith only [initial_energy hw hL hk hh hr i,initial_energy hw hL hk hh hr j]
  intro t ht
  let W := 1-t*(H/h)
  have ht' : t*H/h ≤ 1/2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hp.le) hh.le).trans hsmall
  have hw' : 0 < W := by unfold W; rw [← mul_div_assoc]; linarith
  have hb (j : I) : mean w k r L h t j ≤ H/W :=
    envelope (fun j t => mean w k r L h t j) (fun j t => dmean w k r L h t j)
      (fun j t => derivative_mean hw hk j t) ht.1 hh hp ht'
      (fun j t => mean_nonneg hw hL hk hh r t j) hm (maximum hw hL hk hh r) j
  have hs (j : I) : row w (connected w k r L h t j) ≤ (H/h)/W :=
    (rows hw hL hk hh r t j).trans
      ((div_le_div_of_nonneg_right (hb j) hh.le).trans_eq (by ring))
  have hs' := speed_upper hw hL hk hh (by positivity : 0 ≤ (H/h)/W) hb hs
  constructor
  · change _ ≤ 2*((H/h)/W)*((energy w k r L h i t + energy w k r L h j t)/2) +
      4*(H/W)^2*((H/h)/W)^2
    linarith only [hs' i,hs' j]
  · refine (rate_upper hw hL hk hh hb hs i j).trans (add_le_add_left ?_ _)
    rw [energy,energy,wL2Sq,wL2Sq,← Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_le_sum fun z _ => ?_
    linarith only [mul_nonneg (hw z).le
      (sq_nonneg (connected w k r L h t i z - connected w k r L h t j z))]


/-- Entrywise control of the entire zero-field pair from the hypotheses at the reference
alone. This uses the mixed Lebowitz estimate along the positive ray. -/
theorem all_pairs (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk₀ : 0 < k₀) (hk : ∀ i, k₀ ≤ k i) (hu : ∀ i, k i ≤ k₁)
    (hB : 0 ≤ B) (hr : ∀ i, wL2Sq w (pair w k r L i) ≤ B)
    (hs : 1/2 ≤ 1 - 36*k₁*B)
    (hv : ∀ i, 0 ≤ r i + 12*k i*pair w k r L i i -
      96*k i * ∑ j, w j*k j*pair w k r L i j ^ 3)
    (ht : ∀ i, r i - u i ∈ Icc 0 A) (i j : I) :
    |pair w k u L i j - pair w k r L i j| ≤ lowMassDiagConst k₀ B A := by
  let h := lowMassField k₀ A
  have hh : 0 < h := field_positive _ _
  have ha := (ht i).1.trans (ht i).2
  obtain ⟨H,hH,he,hs'⟩ := mean_start hk₀ A
  have hp (j) := hk₀.trans_le (hk j)
  have hm := mean_zero hw hL hk₀ hk hu hh he hr hs hv
  have h₁ := pair_gain hw hL hp ha hh hH hB hs' hm hr i j
  have h₂ : raw w k r L h 0 i j - mean w k r L h 0 i * mean w k r L h 0 j ≤
      pair w k r L i j := by
    let g : Mass.System I := ⟨bond w L,quart w k,bond_nonneg hw hL,bond_symm hL,quart_pos hw hp⟩
    unfold raw mean
    rw [coeff_zero]
    exact (Mass.System.cov_le (g := g) (q := quad w r L) (field_pos hw hh.le) j i).2
  have h₃ : mean w k r L h 0 i * mean w k r L h 0 j ≤ H^2 :=
    (mul_le_mul (hm i) (hm j) (mean_nonneg hw hL hp hh r 0 j) hH.le).trans_eq (by ring)
  have h₄ : pair w k u L i j ≤ raw w k r L h A i j := upper hw hL hp ht hh.le i j
  have h₅ : H^2 ≤ 1 + h/(2*k₀) := by
    rw [← he]
    nlinarith [mul_nonneg hH.le (sq_nonneg (H-1)),sq_nonneg (H-1)]
  have h₆ : 8*(H/h)*H^2 = 4/k₀ := by
    change H^3 = h/(2*k₀) at he
    field_simp at he ⊢
    linarith
  rw [h₆] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr (lower hw hL hp ht i j)),lowMassDiagConst,max_eq_right hB]
  change _ ≤ 1 + h/(2*k₀) + A * (4*B + 8/k₀)
  rw [show 8/k₀ = 2*(4/k₀) by ring]
  linarith only [h₁,h₂,h₃,h₄,h₅,mul_nonneg ha hB]

theorem diagonal (hw : ∀ i, 0 < w i) (hL : GraphLaplacian w L)
    (hk₀ : 0 < k₀) (hk : ∀ i, k₀ ≤ k i) (hu : ∀ i, k i ≤ k₁)
    (hB : 0 ≤ B) (hr : ∀ i, wL2Sq w (pair w k r L i) ≤ B)
    (hs : 1/2 ≤ 1 - 36*k₁*B)
    (hv : ∀ i, 0 ≤ r i + 12*k i*pair w k r L i i -
      96*k i * ∑ j, w j*k j*pair w k r L i j ^ 3)
    (ht : ∀ i, r i - u i ∈ Icc 0 A) (i : I) :
    |pair w k u L i i - pair w k r L i i| ≤ lowMassDiagConst k₀ B A :=
  all_pairs hw hL hk₀ hk hu hB hr hs hv ht i i

/-- Direct version of DSS.reference with the same thermal constants.
All nonzero field evaluations in the proof have a nonnegative source. -/
theorem pair_reference [DecidableEq I] {p : ℝ → I → I → ℝ} {A v c a₀ : ℝ}
    {U : ℝ → I → I → ℝ} (hp : MarkovHeatSemigroup w L p A)
    (hk₀ : 0 < k₀) (hk : ∀ x, k₀ ≤ k x) (hk₁ : ∀ x, k x ≤ k₁) (hc : 0 ≤ c)
    (hv : max (hmThreshold A k₁ 0 c) (lowMassRefThreshold A k₁) ≤ v)
    (hu : ∀ x y, U 0 x y = freeResolvent p v x y)
    (ht : ∀ x y, ContinuousOn (fun t => U t x y) (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation w L
      (refBareMass w (freeResolvent p v) v (fun z => t*k z) (fun _ => 0))
      (fun z => t*k z) c (U t))
    (htarget : ∀ i, refBareMass w (freeResolvent p v) v k (fun _ => 0) i - u i ∈ Icc 0 a₀)
    (hΓ : U 1 = pair w k (refBareMass w (freeResolvent p v) v k (fun _ => 0)) L)
    (i j : I) :
    let C := lowMassDiagConst k₀ ((28 * A + 4) * (Real.sqrt v)⁻¹) a₀
    |pair w k u L i j - U 1 i j| ≤ C ∧
    |pair w k u L i j - freeResolvent p 1 i j| ≤ C + 1 + A * (1 + 4 * Real.sqrt v) := by
  have hk' (x) := hk₀.le.trans (hk x)
  have h₁ := (hk' i).trans (hk₁ i)
  have htk : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 ≤ t*k x ∧ t*k x ≤ k₁ := by
    intro t ht x
    exact ⟨mul_nonneg ht.1 (hk' x),
      (mul_le_of_le_one_left (hk' x) ht.2).trans (hk₁ x)⟩
  have hb := hm_pair_bootstrap hp htk h₁ (d_fam := fun _ _ => 0)
    (fun _ _ _ => by simp) le_rfl hc ((le_max_left _ _).trans hv) hu ht hs
  have hnn := (hs 1 ⟨zero_le_one,le_rfl⟩).nonneg
  obtain ⟨hB,hr,hsm,hV⟩ := fr_low_reference_setup hp hk' hk₁ h₁ hnn
    hb.2.1 hb.2.2.1 ((le_max_right _ _).trans hv)
  have h : |pair w k u L i j - U 1 i j| ≤
      lowMassDiagConst k₀ ((28 * A + 4) * (Real.sqrt v)⁻¹) a₀ := by
    rw [hΓ] at hr hV ⊢
    exact all_pairs hp.hω hp.hL hk₀ hk hk₁ hB hr hsm hV htarget i j
  have hv' : 1 ≤ v := (le_max_left _ _).trans ((le_max_right _ _).trans hv :
    lowMassRefThreshold A k₁ ≤ v)
  have he := freeResolvent_mass_diff hp le_rfl hv' i j
  refine ⟨h,(abs_sub_le _ (freeResolvent p v i j) _).trans (add_le_add
    ((abs_sub_le _ (U 1 i j) _).trans (add_le_add h (hb.2.1 i j))) ?_)⟩
  rw [abs_sub_comm,abs_of_nonneg he.1]
  exact he.2

theorem reference [DecidableEq I] {p : ℝ → I → I → ℝ} {A v c a₀ : ℝ}
    {U : ℝ → I → I → ℝ} (hp : MarkovHeatSemigroup w L p A)
    (hk₀ : 0 < k₀) (hk : ∀ x, k₀ ≤ k x) (hk₁ : ∀ x, k x ≤ k₁) (hc : 0 ≤ c)
    (hv : max (hmThreshold A k₁ 0 c) (lowMassRefThreshold A k₁) ≤ v)
    (hu : ∀ x y, U 0 x y = freeResolvent p v x y)
    (ht : ∀ x y, ContinuousOn (fun t => U t x y) (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, SkeletonPairEquation w L
      (refBareMass w (freeResolvent p v) v (fun z => t*k z) (fun _ => 0))
      (fun z => t*k z) c (U t))
    (htarget : ∀ i, refBareMass w (freeResolvent p v) v k (fun _ => 0) i - u i ∈ Icc 0 a₀)
    (hΓ : U 1 = pair w k (refBareMass w (freeResolvent p v) v k (fun _ => 0)) L)
    (i : I) : |pair w k u L i i - U 1 i i| ≤
      lowMassDiagConst k₀ ((28 * A + 4) * (Real.sqrt v)⁻¹) a₀ :=
  (pair_reference hp hk₀ hk hk₁ hc hv hu ht hs htarget hΓ i i).1

end Flow
end Ordered.PhysicalSpin
end
