-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ThermalTrace
public import Ordered.Proofs.Thermal.ReplicaTrace
public import Ordered.Proofs.ThermalTraceAction

/-! Section 8. Integrate the pointwise two-copy inequality using
the actual coordinate permutations of the Lebesgue variables. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Ordered.ThermalInfo
open Thermal FiniteParts ThermalTrace

variable {S I : Type} [Fintype S]

abbrev Spin (S : Type) := S → ℝ

def swap (τ : S → Bool) (p : Spin S × Spin S) :=
  (fun a => if τ a then p.1 a else p.2 a, fun a => if τ a then p.2 a else p.1 a)

theorem swap_mp (τ : S → Bool) : MeasurePreserving (swap τ) volume volume := by
  let f := fun a (q : ℝ × ℝ) => if τ a then q else q.swap
  have hf : ∀ a, MeasurePreserving (f a) volume volume := by
    intro a
    unfold f
    cases h : τ a
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have h := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ S
  have he := h.comp ((volume_preserving_pi (α' := fun _ => ℝ × ℝ)
    (β' := fun _ => ℝ × ℝ) hf).comp h.symm)
  convert he using 1
  funext p
  apply Prod.ext <;> funext a
  · change (if τ a then p.1 a else p.2 a) = (f a (p.1 a,p.2 a)).1
    cases h : τ a <;> simp [f,h]
  · change (if τ a then p.2 a else p.1 a) = (f a (p.1 a,p.2 a)).2
    cases h : τ a <;> simp [f,h]

variable [DecidableEq S]

/-- A test may majorize the supermodular difference. This allows the
crossed logarithm to be truncated from above by its likelihood minus one. -/
theorem orbit_pointwise {W : S → S → ℝ} (hw : ∀ i j, i ≠ j → 0 ≤ W i j)
    (U : S → ℝ → ℝ) {d : Spin S → ℝ} (hd : ∀ x, 0 ≤ d x)
    {c : ℝ}
    (he : ∀ x, d x = c * Real.exp ((1/2) * (∑ p : S × S, W p.1 p.2 * x p.1 * x p.2) -
      ∑ a, U a (x a)))
    (Y Z : I → S) {f : Slice I → Slice I → ℝ}
    (hs : ∀ y₀ y₁ z₀ z₁, (∀ i, y₀ i ≤ y₁ i) → (∀ j, z₀ j ≤ z₁ j) →
      f y₁ z₀ + f y₀ z₁ ≤ f y₁ z₁ + f y₀ z₀)
    {g : Spin S × Spin S → ℝ}
    (hg : ∀ p, f (p.1 ∘ Y) (p.1 ∘ Z) - f (p.1 ∘ Y) (p.2 ∘ Z) ≤ g p)
    (p : Spin S × Spin S) :
    0 ≤ ∑ τ : S → Bool, d (swap τ p).1 * d (swap τ p).2 * g (swap τ p) := by
  let e := Fintype.equivFin S
  let R := fun a b => W (e.symm a) (e.symm b)
  let V := fun a => U (e.symm a)
  have hR : ∀ a b, a ≠ b → 0 ≤ R a b := fun a b h => hw _ _ (e.symm.injective.ne h)
  have h₀ (x : Spin S) : d x = c * ferroBoltzmann R V (x ∘ e.symm) := by
    rw [he,ferroBoltzmann]
    congr 3
    · rw [← Equiv.sum_comp (Equiv.prodCongr e.symm e.symm)
        (fun q : S × S => W q.1 q.2 * x q.1 * x q.2)]
      rfl
    · exact (Equiv.sum_comp e.symm (fun i => U i (x i))).symm
  let T : (S → Bool) ≃ (Fin (Fintype.card S) → Bool) := Equiv.arrowCongr e (Equiv.refl _)
  let a := fun x : Fin (Fintype.card S) → ℝ => x ∘ e ∘ Y
  let b := fun x : Fin (Fintype.card S) → ℝ => x ∘ e ∘ Z
  have ho := two_copy_ferromagnetic_orbit_nonneg hR V (Y := a) (Z := b)
    (fun _ _ h i => h _) (fun _ _ h i => h _) hs (p.1 ∘ e.symm) (p.2 ∘ e.symm)
  refine le_trans (mul_nonneg (sq_nonneg c) ho) ?_
  rw [← Equiv.sum_comp T,Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg (swap τ p)) (mul_nonneg (hd _) (hd _)))
  have h₁ : replicaSwap1 (T τ) (p.1 ∘ e.symm) (p.2 ∘ e.symm) = (swap τ p).1 ∘ e.symm := rfl
  have h₂ : replicaSwap2 (T τ) (p.1 ∘ e.symm) (p.2 ∘ e.symm) = (swap τ p).2 ∘ e.symm := rfl
  rw [h₁,h₂,h₀,h₀]
  simp only [a,b,Function.comp_def,Equiv.symm_apply_apply]
  exact le_of_eq (by ring)

/-- Integrate the finite sum of measure-preserving coordinate swaps. -/
theorem orbit_mean {d : Spin S → ℝ} (hd : ∀ x, 0 ≤ d x) (hm : Measurable d)
    {Q : Measure (Spin S)} (he : Q = volume.withDensity (fun x => ENNReal.ofReal (d x)))
    {g : Spin S × Spin S → ℝ} (hi : Integrable g (Q.prod Q))
    (ho : ∀ p, 0 ≤ ∑ τ : S → Bool, d (swap τ p).1 * d (swap τ p).2 * g (swap τ p)) :
    0 ≤ ∫ p, g p ∂Q.prod Q := by
  let F := fun p : Spin S × Spin S => d p.1 * d p.2 * g p
  have hm' : Measurable (fun p : Spin S × Spin S =>
      ENNReal.ofReal (d p.1) * ENNReal.ofReal (d p.2)) :=
    (hm.ennreal_ofReal.comp measurable_fst).mul (hm.ennreal_ofReal.comp measurable_snd)
  have hf : ∀ᵐ p : Spin S × Spin S ∂volume.prod volume,
      ENNReal.ofReal (d p.1) * ENNReal.ofReal (d p.2) < ∞ :=
    ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [he,prod_withDensity hm.ennreal_ofReal hm.ennreal_ofReal] at hi ⊢
  rw [integrable_withDensity_iff_integrable_smul' hm' hf] at hi
  rw [integral_withDensity_eq_integral_toReal_smul hm' hf]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hd _),smul_eq_mul] at hi ⊢
  have hi' : Integrable F volume := hi
  have hv (τ : S → Bool) : (∫ p, F (swap τ p)) = ∫ p, F p := by
    have hme : AEStronglyMeasurable F (volume.map (swap τ)) := by rw [(swap_mp τ).map_eq]; exact hi'.1
    rw [← integral_map (swap_mp τ).measurable.aemeasurable hme,(swap_mp τ).map_eq]
  have h : 0 ≤ ∫ p, ∑ τ : S → Bool, F (swap τ p) := integral_nonneg ho
  rw [integral_finsetSum _ (f := fun τ p => F (swap τ p))
    (fun τ _ => (swap_mp τ).integrable_comp_of_integrable hi')] at h
  simp_rw [hv] at h
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by simp)

end Ordered.ThermalInfo
end
