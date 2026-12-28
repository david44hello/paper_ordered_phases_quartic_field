-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.Thermal.ReplicaTrace
public import Ordered.Proofs.TruePairConcavity

/-! Association with one coordinate, for a monotone test of the full
spin configuration. In particular this works under a nonzero field.
Only the product with the centered spin must be integrable. -/
@[expose] public section
noncomputable section
namespace Ordered.PhysicalSpin
open MeasureTheory Set LatticeGibbs.Quartic Ordered.Thermal
open scoped Classical ENNReal Topology
open Ordered.Parity
open Filter
namespace Association
variable {I : Type} [Fintype I]

def swaps {N : ℕ} (e : Fin N ≃ I) (t : Fin N → Bool) (i : I × Bool) :=
  if i.2 then !(t (e.symm i.1)) else false

variable (J : I → I → ℝ) (h r l : I → ℝ)

lemma boltzmann {N : ℕ} (e : Fin N ≃ I) (x : Fin N → ℝ) :
    ferroBoltzmann (fun a b => J (e a) (e b))
      (fun a t => -(h (e a)*t - r (e a)/2*t^2 - l (e a)*t^4)) x =
    weight J h r l (x ∘ e.symm) := by
  rw [ferroBoltzmann,Fintype.sum_prod_type,weight,logWeight]
  simp only [Finset.sum_neg_distrib,sub_neg_eq_add]
  have he (f : I → ℝ) : (∑ i, f i) = ∑ i, f (e i) := (e.sum_comp f).symm
  congr 1
  rw [add_comm]
  congr 1
  · rw [he]; simp
  · congr 1
    rw [he]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he]; simp

lemma signs {N : ℕ} (e : Fin N ≃ I) (hj : ∀ i j, 0 ≤ J i j)
    (F : (I → ℝ) → ℝ) (hf : Monotone F) (i : I) (z : Config I) :
    0 ≤ ∑ t : Fin N → Bool, let u := swapSigns (swaps e t) z
      TruePair.Field.pd J r l h h u * (F u.1 * (u.1 i - u.2 i)) := by
  let g := fun x y : Fin N → ℝ => F (x ∘ e.symm) * y (e.symm i)
  have hs : ∀ x y u v, (∀ j, x j ≤ y j) → (∀ j, u j ≤ v j) →
      g y u + g x v ≤ g y v + g x u := by
    intro x y u v hx hy
    have hm : F (x ∘ e.symm) ≤ F (y ∘ e.symm) := hf fun j => hx _
    unfold g
    linarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (hy (e.symm i)))]
  let W := fun a b => J (e a) (e b)
  let U := fun a t => -(h (e a)*t - r (e a)/2*t^2 - l (e a)*t^4)
  let x := z.1 ∘ e
  let y := z.2 ∘ e
  have hb := two_copy_ferromagnetic_orbit_nonneg (W := W) (fun _ _ _ => hj _ _) U
    (Y := id) (Z := id) (fun _ _ h => h) (fun _ _ h => h) (f := g) hs x y
  have hc : 0 ≤ (partitionFn J h r l)⁻¹ ^ 2 := sq_nonneg _
  refine (mul_nonneg hc hb).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h₁ : replicaSwap1 t x y ∘ e.symm = (swapSigns (swaps e t) z).1 := by
    funext j
    cases he : t (e.symm j) <;> simp [replicaSwap1,x,y,swaps,swapSigns,spin,he]
  have h₂ : replicaSwap2 t x y ∘ e.symm = (swapSigns (swaps e t) z).2 := by
    funext j
    cases he : t (e.symm j) <;> simp [replicaSwap2,x,y,swaps,swapSigns,spin,he]
  simp only [g,W,U,id_eq,boltzmann J h r l e,TruePair.Field.pd,density,h₁,h₂]
  rw [show replicaSwap1 t x y (e.symm i) = (swapSigns (swaps e t) z).1 i from congrFun h₁ i,
    show replicaSwap2 t x y (e.symm i) = (swapSigns (swaps e t) z).2 i from congrFun h₂ i]
  ring

lemma integral_signs (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (F : (I → ℝ) → ℝ) (hf : Monotone F) (i : I)
    (hi : Integrable (fun z : Config I => F z.1 * (z.1 i - z.2 i)) (TruePair.Field.μ J r l h h)) :
    0 ≤ ∫ z : Config I, F z.1 * (z.1 i - z.2 i) ∂TruePair.Field.μ J r l h h := by
  let D := TruePair.Field.pd J r l h h
  have hm := (TruePair.Field.pd_cont J r l h h).measurable.ennreal_ofReal
  have hr (z : Config I) : (ENNReal.ofReal (D z)).toReal = D z :=
    ENNReal.toReal_ofReal (TruePair.Field.pd_pos J r l hl h h z)
  rw [TruePair.Field.pd_law J r l hl,integrable_withDensity_iff_integrable_smul' hm (by simp)] at hi
  rw [TruePair.Field.pd_law J r l hl,integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  change Integrable (fun z : Config I => (ENNReal.ofReal (D z)).toReal •
    (F z.1 * (z.1 i - z.2 i))) at hi
  change 0 ≤ ∫ z : Config I, (ENNReal.ofReal (D z)).toReal • (F z.1 * (z.1 i - z.2 i))
  simp only [hr,smul_eq_mul] at hi ⊢
  let P := fun z : Config I => D z * (F z.1 * (z.1 i - z.2 i))
  let e := (Fintype.equivFin I).symm
  let T := fun t => swapSigns (swaps e t)
  have ht (t) : MeasurePreserving (T t) volume volume := swapSigns_preserving _
  have hu (t) : (∫ z, P (T t z)) = ∫ z, P z := by
    have hv : AEStronglyMeasurable P (volume.map (T t)) := by
      rw [(ht t).map_eq]
      exact hi.aestronglyMeasurable
    rw [← integral_map (ht t).measurable.aemeasurable hv,(ht t).map_eq]
  have hs : 0 ≤ ∫ z, ∑ t : Fin (Fintype.card I) → Bool, P (T t z) :=
    integral_nonneg (signs J h r l e hj F hf i)
  have hi' (t) : Integrable (fun z => P (T t z)) :=
    (ht t).integrable_comp_of_integrable hi
  rw [integral_finsetSum _ (fun t _ => hi' t)] at hs
  simp only [hu,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  exact nonneg_of_mul_nonneg_right hs (by positivity)

lemma bounded (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (F : (I → ℝ) → ℝ) (hf : Monotone F) (i : I) (c : ℝ)
    (hc : (∫ x, x i - c ∂gibbsMeasure J h r l) = 0)
    (hi : Integrable F (gibbsMeasure J h r l))
    (hint : Integrable (fun x => F x * (x i - c)) (gibbsMeasure J h r l)) :
    0 ≤ ∫ x, F x * (x i - c) ∂gibbsMeasure J h r l := by
  let μ := gibbsMeasure J h r l
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have hxi : Integrable (fun x => x i) μ := by
    simpa using integrable_eval J h r l hl (MvPolynomial.X i)
  have ht := hi.mul_prod (hxi.sub (integrable_const c))
  have hs := hint.comp_fst μ
  have he : (fun z : Config I => F z.1 * (z.1 i - z.2 i)) =
      (fun z => F z.1 * (z.1 i - c)) - (fun z => F z.1 * (z.2 i - c)) := by
    funext z; simp only [Pi.sub_apply]; ring
  have ha := integral_signs J h r l hj hl F hf i (he.symm ▸ (hs.sub ht))
  change 0 ≤ ∫ z : Config I, F z.1 * (z.1 i - z.2 i) ∂μ.prod μ at ha
  have ht' : Integrable (fun z : Config I => F z.1 * (z.2 i - c)) (μ.prod μ) := ht
  have hs' : Integrable (fun z : Config I => F z.1 * (z.1 i - c)) (μ.prod μ) := hs
  rw [he] at ha
  change 0 ≤ ∫ z : Config I, F z.1 * (z.1 i - c) - F z.1 * (z.2 i - c) ∂μ.prod μ at ha
  rw [integral_sub hs' ht',integral_fun_fst (fun x : I → ℝ => F x * (x i - c)),probReal_univ,
    one_smul,integral_prod_mul F (fun x : I → ℝ => x i - c)] at ha
  change (∫ x, x i - c ∂μ) = 0 at hc
  rwa [hc,mul_zero,sub_zero] at ha

/-- The physical Gibbs law is absolutely continuous in the individual
spin, so measurability of the product suffices for truncation. -/
lemma full (hj : ∀ i j, 0 ≤ J i j) (hl : ∀ i, 0 < l i)
    (F : (I → ℝ) → ℝ) (hf : Monotone F) (i : I) (c : ℝ)
    (hc : (∫ x, x i - c ∂gibbsMeasure J h r l) = 0)
    (hint : Integrable (fun x => F x * (x i - c)) (gibbsMeasure J h r l)) :
    0 ≤ ∫ x, F x * (x i - c) ∂gibbsMeasure J h r l := by
  let μ := gibbsMeasure J h r l
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure _ _ _ _ hl
  have hnull : μ {x | x i = c} = 0 := by
    have hac : μ ≪ volume := withDensity_absolutelyContinuous _ _
    exact hac (Measure.pi_eval_preimage_null (fun _ : I => (volume : Measure ℝ)) (i := i)
      (measure_singleton c))
  have hm : AEMeasurable F μ := by
    refine (hint.aemeasurable.div
      (((measurable_pi_apply i).sub measurable_const).aemeasurable :
        AEMeasurable (fun x : I → ℝ => x i - c) μ)).congr ?_
    have ha : ∀ᵐ x ∂μ, x i ≠ c := ae_iff.mpr (by simpa using hnull)
    filter_upwards [ha] with x hx
    exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx)
  let f := fun (n : ℕ) x => max (-(n:ℝ)) (min (n:ℝ) (F x))
  have hn (n : ℕ) (x) : |f n x| ≤ n := by
    have hpos : 0 ≤ (n:ℝ) := by positivity
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hpos) (min_le_left _ _)⟩
  have hle (n : ℕ) (x) : |f n x| ≤ |F x| := by
    have hpos : 0 ≤ (n:ℝ) := by positivity
    obtain ⟨h₁,h₂⟩ := abs_le.mp (le_refl |F x|)
    exact abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (F x)]) h₁),
      max_le (by linarith [abs_nonneg (F x)]) (min_le_of_right_le h₂)⟩
  have hmeas (n) : AEMeasurable (f n) μ :=
    aemeasurable_const.max (aemeasurable_const.min hm)
  let u := fun n x => f n x * (x i - c)
  have hi (n) : Integrable (u n) μ := by
    refine hint.norm.mono' ((hmeas n).mul
      ((measurable_pi_apply i).sub measurable_const).aemeasurable).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    unfold u
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (hle _ _) (abs_nonneg _)
  have hp (n) : 0 ≤ ∫ x, u n x ∂μ := by
    refine bounded J h r l hj hl (f n)
      (fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (hf h))) i c hc ?_ (hi n)
    exact Integrable.of_bound (hmeas n).aestronglyMeasurable n
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hn _ _))
  refine ge_of_tendsto' (show Tendsto (fun n => ∫ x, u n x ∂μ) atTop
    (𝓝 (∫ x, F x * (x i-c) ∂μ)) from ?_) hp
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x * (x i - c)‖)
    (fun n => (hi n).aestronglyMeasurable) hint.norm ?_ ?_
  · intro n
    filter_upwards with x
    simp only [u,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hle n x) (abs_nonneg _)
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |F x|)] with n h
    rw [show u n x = f n x * (x i-c) from rfl]
    unfold f
    rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]


end Association
end Ordered.PhysicalSpin
end
