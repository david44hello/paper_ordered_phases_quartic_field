-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.LatitudeGeoRingIdentity

/-! The resolvent identity between the limit resolvent and the transformed line kernel, and convergence of the transformed product resolvents to the transformed line kernel. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter QuarticField
open scoped Topology ENNReal ContDiff RealInnerProductSpace
namespace Ordered.Charts.Physical
open FiniteParts FiniteParts.Flux Curvature Singular Square

variable (P : Physical) {v : E} (a : Motion.Axes v) (K : Resolution P.R)
variable {ℓ : ℝ} (hℓ : 0 < ℓ) (hT : 20*ℓ < P.period)
  (S : P.HeatFamily (P.smoothFactor ℓ hℓ hT)) (hS : P.RingLimit hℓ hT S)

theorem resolvent_measurable : Measurable (P.resolvent S) := by
  have h : Measurable (fun p : (Coordinates × Coordinates) × ℝ =>
      exp (-1*p.2) * (S.kernel p.2).val p.1) := Measurable.mul (by fun_prop) S.measurable
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The function given by the line kernel solves the equation with a changed right side. -/
theorem line_weak {g : Coordinates → ℝ} (hg : MemLp g 2 (P.coordMeasure (P.smoothFactor ℓ hℓ hT)))
    {q : Coordinates → ℝ} (hqm : Measurable q) {M : ℝ} (hM : ∀ x, ‖q x‖ ≤ M) {s : Coordinates → ℝ}
    (hs : ∀ x, ∫ y, P.perK a K (P.smoothFactor ℓ hℓ hT) x y * q y
      ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT) = s x) :
    ∫ x, (∫ y, P.perK a K (P.smoothFactor ℓ hℓ hT) x y * g y
      ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT)) * q x ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT) =
    ∫ y, g y * s y ∂P.coordMeasure (P.smoothFactor ℓ hℓ hT) := by
  let F := P.smoothFactor ℓ hℓ hT
  let ν := P.coordMeasure F
  have hq : MemLp q 2 ν := MemLp.of_bound hqm.aestronglyMeasurable M (ae_of_all _ hM)
  have h1 : MemLp (fun p : Coordinates × Coordinates => q p.1 * g p.2) 2 (ν.prod ν) := by
    have h2 : MemLp (fun p : Coordinates × Coordinates => g p.2) 2 (ν.prod ν) := hg.comp_snd ν
    refine (h2.const_mul M).of_le
      ((hqm.comp measurable_fst).aestronglyMeasurable.mul h2.aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM _).trans (le_abs_self _)) (norm_nonneg _)
  have h2 : Integrable (fun p : Coordinates × Coordinates =>
      P.perK a K F p.1 p.2 * (q p.1 * g p.2)) (ν.prod ν) :=
    (P.perK_mem a K hℓ hT).integrable_mul h1
  have h3 := integral_integral_swap (f := fun x y => P.perK a K F x y * (q x * g y)) h2
  calc
    _ = ∫ x, ∫ y, P.perK a K F x y * (q x * g y) ∂ν ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; ring)
    _ = _ := h3
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [← hs y,← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [P.perK_symm a K F y x]
      ring

include hS

theorem line_solves {g : Coordinates → ℝ} (hg : MemLp g 2 (P.coordMeasure (P.smoothFactor ℓ hℓ hT))) :
    let F := P.smoothFactor ℓ hℓ hT
    let ν := P.coordMeasure F
    let u := fun x => ∫ y, P.perK a K F x y * g y ∂ν
    u =ᵐ[ν] fun x => ∫ y, P.resolvent S (x,y) * (g y - P.shift F y * u y) ∂ν := by
  intro F ν u
  have hu : MemLp u 2 ν := Zonal.row_mem (P.perK_mem a K hℓ hT) hg
  obtain ⟨M,hM0,hM⟩ := P.shift_bound hℓ hT
  have hθ := P.shift_measurable F
  have hθu : MemLp (fun y => P.shift F y * u y) 2 ν := by
    refine (hu.const_mul M).of_le (hθ.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM y).trans (le_abs_self _)) (norm_nonneg _)
  let r := fun y => g y - P.shift F y * u y
  have hr : MemLp r 2 ν := hg.sub hθu
  let G := fun x => ∫ y, P.resolvent S (x,y) * r y ∂ν
  have hG : MemLp G 2 ν := Zonal.row_mem (Zonal.resolvent_mem P hℓ hT S hS) hr
  have hz := weak_zero P a hℓ hT (hu.sub hG) fun χ hχ pχ e he p k hp => by
    have h3 : ContDiff ℝ 3 χ := by exact_mod_cast contDiff_infty.mp hχ 3
    let m := fun x : Coordinates => Zonal.clockPart P F χ (Zonal.rate k) (P.clock x) *
      p.eval ⟪e,P.direction a x⟫
    let s := fun x : Coordinates => χ (P.clock x) * p.eval ⟪e,P.direction a x⟫
    have em (x : Coordinates) : Zonal.model P F χ (Zonal.rate k) ⟪e,Zonal.pole a⟫ ⟪e,a.w⟫ ⟪e,v⟫ p
        (RingHeat.base P x) = m x := by
      simp only [m,Zonal.direction_height]
      rfl
    have es (x : Coordinates) : Zonal.sample P χ ⟪e,Zonal.pole a⟫ ⟪e,a.w⟫ ⟪e,v⟫ p
        (RingHeat.base P x) = s x := by
      simp only [s,Zonal.direction_height]
      rfl
    have h2 := Zonal.equation P hℓ hT S hS hr h3 pχ (Zonal.frame_square a he) hp
    obtain ⟨X,hX⟩ := (isCompact_Icc (a := (0:ℝ)) (b := P.period)).exists_bound_of_continuousOn
      (Zonal.clock_cont P (F := F) h3 (Zonal.rate k)).continuousOn
    obtain ⟨Y,hY⟩ := (isCompact_Icc (a := (0:ℝ)) (b := P.period)).exists_bound_of_continuousOn
      h3.continuous.continuousOn
    obtain ⟨B,hB⟩ := Zonal.poly_bound p
    have hpe (x : Coordinates) : ‖p.eval ⟪e,P.direction a x⟫‖ ≤ B :=
      hB _ (Zonal.height_le he (P.direction_unit a x))
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hpe 0)
    have hcl (x) := Ico_subset_Icc_self (P.clock_mem x)
    have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX _ (hcl 0))
    have hY0 : 0 ≤ Y := (norm_nonneg _).trans (hY _ (hcl 0))
    have hd : Measurable fun x : Coordinates => p.eval ⟪e,P.direction a x⟫ :=
      p.continuous.measurable.comp ((continuous_const.inner continuous_id).measurable.comp
        (Zonal.direction_measurable a P))
    have mm : Measurable m :=
      ((Zonal.clock_cont P (F := F) h3 (Zonal.rate k)).measurable.comp P.clock_measurable).mul hd
    have ms : Measurable s := (h3.continuous.measurable.comp P.clock_measurable).mul hd
    have bm (x) : ‖m x‖ ≤ X*B := by
      rw [norm_mul]; exact mul_le_mul (hX _ (hcl x)) (hpe x) (norm_nonneg _) hX0
    have bs (x) : ‖s x‖ ≤ Y*B := by
      rw [norm_mul]; exact mul_le_mul (hY _ (hcl x)) (hpe x) (norm_nonneg _) hY0
    have lm : MemLp m 2 ν := MemLp.of_bound mm.aestronglyMeasurable _ (ae_of_all _ bm)
    have ls : MemLp s 2 ν := MemLp.of_bound ms.aestronglyMeasurable _ (ae_of_all _ bs)
    have h4 := P.line_weak a K hℓ hT hg (q := fun x => m x + P.shift F x * s x)
      (mm.add (hθ.mul ms)) (M := X*B + M*(Y*B)) (fun x => (norm_add_le _ _).trans
        (add_le_add (bm x) (by
          rw [norm_mul]; exact mul_le_mul (hM x) (bs x) (norm_nonneg _) hM0))) (s := s) (fun x => by
        refine Eq.trans ?_ (P.perK_inverts a K F h3 pχ he hp x)
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [m,s]
        ring)
    have i1 : Integrable (fun x => u x * m x) ν := hu.integrable_mul lm
    have i2 : Integrable (fun x => G x * m x) ν := hG.integrable_mul lm
    have i3 : Integrable (fun x => P.shift F x * u x * s x) ν := hθu.integrable_mul ls
    have i4 : Integrable (fun x => g x * s x) ν := hg.integrable_mul ls
    have h5 : ∫ x, u x * m x ∂ν = ∫ x, r x * s x ∂ν := by
      have h6 : ∫ x, u x * (m x + P.shift F x * s x) ∂ν =
          (∫ x, u x * m x ∂ν) + ∫ x, P.shift F x * u x * s x ∂ν := by
        rw [← integral_add i1 i3]
        exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)
      have h7 : ∫ x, r x * s x ∂ν = (∫ x, g x * s x ∂ν) - ∫ x, P.shift F x * u x * s x ∂ν := by
        rw [← integral_sub i4 i3]
        exact integral_congr_ae (ae_of_all _ fun x => by simp only [r]; ring)
      rw [h7]
      linarith [h6.symm.trans h4]
    have h8 : ∫ x, G x * m x ∂ν = ∫ y, r y * s y ∂ν := by
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
        (h2.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
      · exact congrArg (G x * ·) (em x).symm
      · exact congrArg (r x * ·) (es x)
    refine Eq.trans (b := ∫ x, (u x - G x) * m x ∂ν)
      (integral_congr_ae (ae_of_all _ fun x => congrArg ((u x - G x) * ·) (em x))) ?_
    simp only [sub_mul]
    rw [integral_sub i1 i2,h5]
    exact sub_eq_zero.mpr h8.symm
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

/-- The resolvent identity in the limit. -/
theorem limit_identity :
    let F := P.smoothFactor ℓ hℓ hT
    let ν := P.coordMeasure F
    let L := fun p : Coordinates × Coordinates => P.perK a K F p.1 p.2
    P.resolvent S - L =ᵐ[ν.prod ν] comp ν (weigh (P.resolvent S) (P.shift F)) L := by
  intro F ν L
  have mL : Measurable L := P.perK_measurable a K F
  have mG := P.resolvent_measurable hℓ hT S
  have hL : MemLp L 2 (ν.prod ν) := P.perK_mem a K hℓ hT
  have hG : MemLp (P.resolvent S) 2 (ν.prod ν) := Zonal.resolvent_mem P hℓ hT S hS
  obtain ⟨M,hM0,hM⟩ := P.shift_bound hℓ hT
  have hθ := P.shift_measurable F
  have mW := weigh_meas mG hθ
  have hW := weigh_mem mG hθ hG hM
  let D := P.resolvent S - L - comp ν (weigh (P.resolvent S) (P.shift F)) L
  have mD : Measurable D := (mG.sub mL).sub (comp_meas mW mL)
  have hD : MemLp D 2 (ν.prod ν) := (hG.sub hL).sub (comp_mem mW mL hW hL)
  have hzero : D =ᵐ[ν.prod ν] 0 := by
    refine Zonal.zero_of_rectangles (hD.integrable one_le_two) fun A B hA hB => ?_
    let g : Coordinates → ℝ := B.indicator 1
    have mg : Measurable g := measurable_one.indicator hB
    have hg : MemLp g 2 ν := MemLp.of_bound mg.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      by_cases hy : y ∈ B <;> simp [g,hy])
    let C : Coordinates × Coordinates → ℝ := fun p => g p.1
    have mC : Measurable C := mg.comp measurable_fst
    have hC : MemLp C 2 (ν.prod ν) := hg.comp_fst ν
    let U := comp ν L C
    have mU : Measurable U := comp_meas mL mC
    have hU : MemLp U 2 (ν.prod ν) := comp_mem mL mC hL hC
    have h1 : U =ᵐ[ν.prod ν] comp ν (P.resolvent S) C - comp ν (weigh (P.resolvent S) (P.shift F)) U := by
      have h2 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae
        (P.line_solves a K hℓ hT S hS hg)
      filter_upwards [h2,middle_int mG mC hG hC,middle_int mW mU hW hU] with p h3 h4 h5
      change (∫ y, L (p.1,y) * g y ∂ν) = (∫ y, P.resolvent S (p.1,y) * C (y,p.2) ∂ν) -
        ∫ y, weigh (P.resolvent S) (P.shift F) (p.1,y) * U (y,p.2) ∂ν
      rw [← integral_sub h4 h5]
      refine h3.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      simp only [weigh,C,U,comp,L]
      ring
    have h2 : comp ν D C =ᵐ[ν.prod ν] 0 := by
      filter_upwards [h1,comp_sub_left (mG.sub mL) (comp_meas mW mL) mC (hG.sub hL)
        (comp_mem mW mL hW hL) hC,comp_sub_left mG mL mC hG hL hC,
        comp_assoc mW mL mC hW hL hC] with p p1 p2 p3 p4
      simp only [D,Pi.sub_apply,Pi.zero_apply,U] at *
      rw [p2,p3,p4]
      linarith
    have h3 : ∀ᵐ x ∂ν, ∫ y, D (x,y) * g y ∂ν = 0 := by
      have h4 := Measure.ae_ae_of_ae_prod h2
      by_cases h0 : ν = 0
      · rw [h0]; simp
      have : NeZero ν := ⟨h0⟩
      filter_upwards [h4] with x hx
      obtain ⟨y,hy⟩ := hx.exists
      exact hy
    rw [← Measure.prod_restrict,integral_prod _ (by
      rw [Measure.prod_restrict]; exact (hD.integrable one_le_two).integrableOn)]
    refine (integral_congr_ae (ae_restrict_of_ae ?_)).trans (integral_zero _ _)
    filter_upwards [h3] with x hx
    rw [← hx,← integral_indicator hB]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ B <;> simp [g,hy]
  filter_upwards [hzero] with p hp
  exact sub_eq_zero.mp hp

end Ordered.Charts.Physical
end
