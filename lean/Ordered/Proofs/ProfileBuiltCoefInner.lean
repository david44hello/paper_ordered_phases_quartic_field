-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltFlow

/-! The localized inner product as a sum over the sites of expectations. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
namespace Ordered.Profile.Built.Coef

variable {k : ℕ} {G : Collars.Grid (Fin k)} {v : Fin k → ℝ} {M : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def siteMeasure (G : Collars.Grid (Fin k)) (v : Fin k → ℝ) (M : ℝ) : Measure (Fin k) :=
  Measure.count.withDensity fun i => ENNReal.ofReal (G.w i * v i / M)

theorem site_mass (i : Fin k) : siteMeasure G v M {i} = ENNReal.ofReal (G.w i * v i / M) := by
  unfold siteMeasure
  rw [withDensity_apply _ (measurableSet_singleton i),Measure.restrict_singleton,
    Measure.count_singleton,one_smul,lintegral_dirac]

instance : IsFiniteMeasure (siteMeasure G v M) := by
  constructor
  rw [← Finset.coe_univ,← MeasureTheory.sum_measure_singleton]
  exact ENNReal.sum_lt_top.mpr fun i _ => by rw [site_mass]; exact ENNReal.ofReal_lt_top

variable (hw : ∀ i, 0 < G.w i) (hv : ∀ i, 0 < v i) (hM : 0 < M)
include hw hv hM

theorem site_pos (i : Fin k) : siteMeasure G v M {i} ≠ 0 := by
  rw [site_mass]
  exact (ENNReal.ofReal_pos.mpr (div_pos (mul_pos (hw i) (hv i)) hM)).ne'

/-- Null sets of the localized measure are null at every site. -/
theorem ae_sites {Q : Fin k → Ω → Prop} (h : ∀ᵐ z ∂local' G v P M, Q z.1 z.2) (i : Fin k) :
    ∀ᵐ x ∂P, Q i x := by
  have h₁ : ∀ᵐ i ∂siteMeasure G v M, ∀ᵐ x ∂P, Q i x := Measure.ae_ae_of_ae_prod h
  exact (ae_iff_of_countable.mp h₁) i (site_pos hw hv hM i)

omit hw hv hM in
theorem sites_ae {Q : Fin k → Ω → Prop} (h : ∀ i, ∀ᵐ x ∂P, Q i x) :
    ∀ᵐ z ∂local' G v P M, Q z.1 z.2 := by
  change ((siteMeasure G v M).prod P) {z | ¬Q z.1 z.2} = 0
  refine measure_mono_null (t := ⋃ i, ({i} : Set (Fin k)) ×ˢ {x | ¬Q i x}) ?_ ?_
  · intro z hz
    exact mem_iUnion.mpr ⟨z.1,rfl,hz⟩
  · refine measure_iUnion_null fun i => ?_
    rw [Measure.prod_prod]
    have : P {x | ¬Q i x} = 0 := h i
    rw [this,mul_zero]

theorem inner_sites {f g : Lp ℝ 2 (local' G v P M)} {F H : Fin k → Ω → ℝ}
    (hf : f =ᵐ[local' G v P M] fun z => F z.1 z.2)
    (hg : g =ᵐ[local' G v P M] fun z => H z.1 z.2) :
    M * ⟪f,g⟫_ℝ = ∑ i, G.w i * v i * ∫ x, F i x * H i x ∂P := by
  have he : (fun z => ⟪f z,g z⟫_ℝ) =ᵐ[local' G v P M] fun z => F z.1 z.2 * H z.1 z.2 := by
    filter_upwards [hf,hg] with z h₁ h₂
    rw [h₁,h₂,Real.inner_apply]
  have hi : Integrable (fun z : Fin k × Ω => F z.1 z.2 * H z.1 z.2) ((siteMeasure G v M).prod P) :=
    (L2.integrable_inner (𝕜 := ℝ) f g).congr he
  rw [L2.inner_def,integral_congr_ae he]
  change M * ∫ z, F z.1 z.2 * H z.1 z.2 ∂((siteMeasure G v M).prod P) = _
  rw [integral_prod _ hi,integral_fintype hi.integral_prod_left,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : 0 ≤ G.w i * v i / M := (div_pos (mul_pos (hw i) (hv i)) hM).le
  rw [measureReal_def,site_mass,ENNReal.toReal_ofReal hp,smul_eq_mul]
  field_simp

theorem inner_total {f g : Lp ℝ 2 (local' G v P M)} {F H : Fin k → Ω → ℝ}
    (hf : f =ᵐ[local' G v P M] fun z => F z.1 z.2)
    (hg : g =ᵐ[local' G v P M] fun z => H z.1 z.2) :
    M * ⟪f,g⟫_ℝ = ∫ x, ∑ i, G.w i * v i * (F i x * H i x) ∂P := by
  have hi : Integrable (fun z : Fin k × Ω => F z.1 z.2 * H z.1 z.2) ((siteMeasure G v M).prod P) := by
    refine (L2.integrable_inner (𝕜 := ℝ) f g).congr ?_
    filter_upwards [hf,hg] with z h₁ h₂
    rw [h₁,h₂,Real.inner_apply]
  have hs (i : Fin k) : Integrable (fun x => F i x * H i x) P :=
    (ae_iff_of_countable.mp hi.prod_right_ae) i (site_pos hw hv hM i)
  rw [inner_sites hw hv hM hf hg,integral_finsetSum _ fun i _ => (hs i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm

end Ordered.Profile.Built.Coef
end
