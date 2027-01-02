-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltSepWindow

/-! The pinned law of the outer neighbours and the conditional insertion, as the input `PinLaw` of the separation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Ordered.Profile.Built
open Ordered.Surface Ordered.Surface.Split Ordered.Comparison

variable {n s : ℕ} {κ M H R : ℝ} {D : Finset QuarticField.Site} {p : QuarticField.Parameters}
  {S : QuarticField.Site → Prop} {F : (↥D → ℝ) → ℝ} {Ω : Type}

/-- Keep the spins of the outer neighbours only. -/
def sepMask (S : QuarticField.Site → Prop) (D : Finset QuarticField.Site) (x : ↥D → ℝ)
    (j : Fin (Fintype.card ↥D)) : ℝ :=
  if SepOuter S ((Fintype.equivFin ↥D).symm j).val then x ((Fintype.equivFin ↥D).symm j) else 0

theorem sepMask_measurable : Measurable (sepMask S D) := by
  refine Measurable.of_eval fun j => ?_
  unfold sepMask
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem sepMask_eq {x y : ↥D → ℝ} (h : ∀ i : ↥D, SepOuter S i.val → x i = y i) :
    sepMask S D x = sepMask S D y := by
  funext j
  unfold sepMask
  split
  · exact h _ ‹_›
  · rfl

theorem sepMask_value (x : ↥D → ℝ) (i : ↥D) (h : SepOuter S i.val) :
    sepMask S D x (Fintype.equivFin ↥D i) = x i := by
  unfold sepMask
  rw [Equiv.symm_apply_apply,ite_eq_left h]

/-- The conditional mean of the insertion as a function of the outer neighbours. -/
def sepInsert (p : QuarticField.Parameters) (n : ℕ) (S : QuarticField.Site → Prop)
    (D : Finset QuarticField.Site) (F : (↥D → ℝ) → ℝ) (M : ℝ)
    (y : Fin (Fintype.card ↥D) → ℝ) : ℝ :=
  M * sepRefresh p n S D 0 F (fun i => y (Fintype.equivFin ↥D i))

theorem sepInsert_measurable (w : SepInside S D) (hF : Surface.Reads D S F) :
    Measurable (sepInsert p n S D F M) :=
  ((sepRefresh_reads w p 0 hF).1.comp
    (Measurable.of_eval fun i => measurable_pi_apply _)).const_mul M

theorem sepInsert_mask (w : SepInside S D) (hF : Surface.Reads D S F) (η : QuarticField.Pins D)
    (x : ↥D → ℝ) : sepInsert p n S D F M (sepMask S D x) = M * sepRefresh p n S D η F x := by
  unfold sepInsert
  rw [sepRefresh_local w p 0 η hF _ x fun i hi => sepMask_value x i hi]

def sepPinned (p : QuarticField.Parameters) (n : ℕ) (S : QuarticField.Site → Prop)
    (D : Finset QuarticField.Site) (η : QuarticField.Pins D) :
    Measure (Fin (Fintype.card ↥D) → ℝ) :=
  if QuarticField.admissible n η then (cut p n D η).map (sepMask S D) else 0

theorem sepPinned_integral (w : SepInside S D) (hF : Surface.Reads D S F)
    {η : QuarticField.Pins D} (ha : QuarticField.admissible n η) :
    (∫ y, sepInsert p n S D F M y ∂sepPinned p n S D η) = M * ∫ x, F x ∂cut p n D η := by
  rw [sepPinned,ite_eq_left ha,integral_map sepMask_measurable.aemeasurable
    (sepInsert_measurable w hF).aestronglyMeasurable]
  simp only [sepInsert_mask w hF η]
  rw [integral_const_mul,← sepRefresh_integral p η hF]

/-- The box estimate on all separating layers gives the input of the separation. -/
def sepPin (w : SepInside S D) (fit : Periodic.Fits n s D) (hκ : 0 ≤ κ) (hd : AtQuarter p n s κ)
    (hcover : ∀ T : Finset Space, Covers H R (1/4) T →
      ∃ C : Finset QuarticField.Space, C.card ≤ T.card ∧ SepCenters n S D C)
    (hF : Surface.Reads D S F) (hM : 0 ≤ M) (pins : Ω → QuarticField.Pins D) {u : ℝ}
    (hu : M * (∫ φ, F ((Periodic.chart p fit).read φ) ∂cutLaw p n s) = u) :
    PinLaw Ω u H R (1/4) κ where
  n := Fintype.card ↥D
  torus := (cutLaw p n s).map (sepMask S D ∘ (Periodic.chart p fit).read)
  pinned ω := sepPinned p n S D (pins ω)
  insertion := sepInsert p n S D F M
  nonneg x := mul_nonneg hM ((sepRefresh_reads w p 0 hF).2.1 _).1
  finite := by
    have := cutLaw_prob p n s
    have : IsProbabilityMeasure ((cutLaw p n s).map (sepMask S D ∘ (Periodic.chart p fit).read)) :=
      inferInstance
    refine Integrable.of_bound (sepInsert_measurable w hF).aestronglyMeasurable (M*1)
      (ae_of_all _ fun x => ?_)
    have h := (sepRefresh_reads (n := n) w p 0 hF).2.1 fun i => x (Fintype.equivFin ↥D i)
    unfold sepInsert
    rw [Real.norm_of_nonneg (mul_nonneg hM h.1)]
    exact mul_le_mul_of_nonneg_left h.2 hM
  integral := by
    have hm := sepMask_measurable (S := S) (D := D) |>.comp (Periodic.chart p fit).measurable
    rw [integral_map hm.aemeasurable (sepInsert_measurable w hF).aestronglyMeasurable]
    simp only [Function.comp_apply,sepInsert_mask w hF 0]
    rw [integral_const_mul,← hu]
    congr 1
    have hr := sepRefresh_reads (n := n) w p 0 hF
    rw [(sep_torus_average (p := p) fit hr.1 hr.bound).1,
      (sep_torus_average (p := p) fit hF.1 hF.bound).1]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [sepRefresh_integral p _ hF]
    exact integral_congr_ae (ae_of_all _ fun x => sepRefresh_local w p _ _ hF x x fun _ _ => rfl)
  fixedDistance T hT ω t ht := by
    unfold sepPinned
    split
    · rename_i ha
      obtain ⟨C,hc,hC⟩ := hcover T hT
      have := cutLaw_prob p n s
      have := cut_prob p n D (pins ω)
      have hm := sepMask_measurable (S := S) (D := D) |>.comp (Periodic.chart p fit).measurable
      let g := (sepMask S D ⁻¹' t).indicator (1 : (↥D → ℝ) → ℝ)
      have hs : MeasurableSet (sepMask S D ⁻¹' t) := sepMask_measurable ht
      have hg : Surface.Reads D (SepOuter S) g := by
        refine ⟨measurable_one.indicator hs,fun x => ?_,fun x y h => ?_⟩
        · by_cases hx : x ∈ sepMask S D ⁻¹' t <;> simp [g,hx]
        · have he := sepMask_eq h
          simp only [g,Set.indicator,Set.mem_preimage,he,Pi.one_apply]
      have h := sep_compare fit hd hC hg ha
      have h1 : (∫ φ, g ((Periodic.chart p fit).read φ) ∂cutLaw p n s) =
          (cutLaw p n s).real ((sepMask S D ∘ (Periodic.chart p fit).read) ⁻¹' t) :=
        integral_indicator_one (hm ht)
      rw [integral_indicator_one hs,h1] at h
      rw [Measure.map_apply sepMask_measurable ht,Measure.map_apply hm ht,
        ← ofReal_measureReal (μ := cut p n D (pins ω)),← ofReal_measureReal (μ := cutLaw p n s),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hκ))
        measureReal_nonneg))
    · simp

end Ordered.Profile.Built
end
