-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Ordered.Proofs.ProfileBuiltBackKernel
public import Ordered.Proofs.ProfileBuiltBackParts
public import Ordered.Proofs.ProfileBuiltBackSegment
public import Ordered.Proofs.ProfileBuiltBackPath

/-! The backward inequality for the actual path, put together from the parts. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical InnerProductSpace
namespace Ordered.Profile.Built
open Collars Curvature Pressure QuarticField Annular Thermal

section BackMain
variable {k : ℕ} {G : Collars.Grid (Fin k)} {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ}
  {κ β a v : Fin k → ℝ} {A₀ M A c : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem back_class_add {f g : Ω → Fin k → ℝ}
    (hf : MemLp (fun z : Fin k × Ω => f z.2 z.1) 2 (local' G v P M))
    (hg : MemLp (fun z : Fin k × Ω => g z.2 z.1) 2 (local' G v P M)) :
    backLp G v P M (fun x i => f x i + g x i) = backLp G v P M f + backLp G v P M g := by
  apply Lp.ext
  filter_upwards [back_class (f := fun x i => f x i + g x i) (hf.add hg),back_class hf,back_class hg,
    Lp.coeFn_add (backLp G v P M f) (backLp G v P M g)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.add_apply,h₂,h₃]

theorem back_class_sub {f g : Ω → Fin k → ℝ}
    (hf : MemLp (fun z : Fin k × Ω => f z.2 z.1) 2 (local' G v P M))
    (hg : MemLp (fun z : Fin k × Ω => g z.2 z.1) 2 (local' G v P M)) :
    backLp G v P M (fun x i => f x i - g x i) = backLp G v P M f - backLp G v P M g := by
  apply Lp.ext
  filter_upwards [back_class (f := fun x i => f x i - g x i) (hf.sub hg),back_class hf,back_class hg,
    Lp.coeFn_sub (backLp G v P M f) (backLp G v P M g)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.sub_apply,h₂,h₃]

/-- Each site is square integrable, hence integrable. -/
theorem back_site_integrable [IsProbabilityMeasure P] {f : Ω → Fin k → ℝ} {b : ℝ}
    (hf : BackSize G v P M 2 f b) (i : Fin k) : Integrable (fun x => f x i) P := by
  refine ((integrable_const (1:ℝ)).add (hf.moment.2.1 i)).mono' (hf.meas i) (.of_forall fun x => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs]
  linarith [sq_nonneg (|f x i|-1),abs_nonneg (f x i)]

theorem backward_exists (c : ℝ) (c' : ℕ → ℝ) (d : ℝ) : ∃ D : ℝ, ∀ D' ≥ D,
    ∀ {k : ℕ} (G : Collars.Grid (Fin k))
    {L : Fin k → Fin k → ℝ} {T : ℝ → Fin k → Fin k → ℝ} {κ β a v : Fin k → ℝ} {A₀ M A : ℝ}
    (hs : Setting G L T κ β a v A₀ M A c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (F : Flow G hs.heat κ β Ω P),
    (∀ t ≥ 1, (∀ u ∈ Icc (0:ℝ) 1,
        Rough G T v P M t c' (fun x i => F.Y t x i + u*(F.X t x i - F.Y t x i)) ∧
        PolyBounds G a v P M t d (scaled G T κ β hs.heat.symm t) (square G T t)
          (fun x i => F.Y t x i + u*(F.X t x i - F.Y t x i))) ∧
      ∀ (q : ℕ) i, Integrable (fun x => |∑ j, G.w j * square G T t i j * F.g t x j|^q) P ∧
        (∫ x, |∑ j, G.w j * square G T t i j * F.g t x j|^q ∂P) ≤ c' q * t^(-3*(q:ℝ)/4)) →
    ∃ B : Backward (Lp ℝ 2 (local' G v P M)) D', Reads F a v M B := by
  obtain ⟨c₁,hc₁⟩ := back_kernel c
  obtain ⟨C,hC,hparts⟩ := back_parts c c' d c₁
  refine ⟨max C (max c₁ (max d 0)),fun D hD {k} G {L T κ β a v A₀ M A} hs {Ω} _ {P} F H => ?_⟩
  simp only [ge_iff_le,max_le_iff] at hD
  obtain ⟨hD₁,hD₂,hD₃,hD₄⟩ := hD
  have := F.prob
  have hw := hs.heat.hω
  have hv (i) := (hs.weight.positive i).1
  have hM := hs.weight.mass_pos
  let S := scaled G T κ β hs.heat.symm
  let Q := square G T
  let E := BackE G v P M
  let cl := backLp G v P M
  let τ (t : ℝ) := max t 1
  have hτ (t) : 1 ≤ τ t := le_max_right _ _
  have hτ' {t : ℝ} (ht : 1 ≤ t) : τ t = t := max_eq_left ht
  have hell {t : ℝ} (ht : 1 ≤ t) : 1 ≤ ell t := by
    unfold ell; linarith [Real.log_nonneg ht]
  have hX (t i) : AEStronglyMeasurable (fun x => F.X t x i) P :=
    ((measurable_pi_apply i).comp (F.joint.1.comp measurable_prodMk_left)).aestronglyMeasurable
  have hY (t i) : AEStronglyMeasurable (fun x => F.Y t x i) P :=
    ((measurable_pi_apply i).comp (F.joint.2.1.comp measurable_prodMk_left)).aestronglyMeasurable
  have hg (t i) : AEStronglyMeasurable (fun x => F.g t x i) P :=
    ((measurable_pi_apply i).comp (F.joint.2.2.comp measurable_prodMk_left)).aestronglyMeasurable
  have hone (t : ℝ) (ht : 1 ≤ t) : Rough G T v P M t c' (F.X t) ∧
      PolyBounds G a v P M t d (S t) (Q t) (F.X t) := by
    have h := (H t ht).1 1 (right_mem_Icc.mpr zero_le_one)
    simpa only [one_mul,add_sub_cancel] using h
  obtain ⟨hcont,⟨m,hrest⟩,hjoint⟩ := back_path hs F
  obtain ⟨hend,hpaths⟩ := back_endpoint hs F
  have hpart (t : ℝ) (ht : 1 ≤ t) := hparts G hs F.prob t ht (hc₁ G hs t ht)
    (F.X t) (F.g t) (hg t) (hone t ht).1 (H t ht).2 (hone t ht).2
  have hsz {f : Ω → Fin k → ℝ} {b : ℝ} (hf : BackSize G v P M 2 f b) := back_size hw hv hM hf
  have hc₀ : 0 ≤ c₁ := zero_le_one.trans (hc₁ G hs 1 le_rfl).one
  have hpS (t : ℝ) (ht : 1 ≤ t) : BackSize G v P M 2 (fun x => Polynomial.p (S t) (F.X t x))
      (d*t^(3/4:ℝ)) :=
    ⟨fun i => back_meas (F := fun y => Polynomial.p (S t) y i) (back_continuous_p _ i) (hX t),((hone t ht).2.first 2 (by simp)).1⟩
  have hdpS (t : ℝ) (ht : 1 ≤ t) : BackSize G v P M 2
      (fun x i => Polynomial.p (Polynomial.dotted (S t) a) (F.X t x) i / v i) (d*t^(3/4:ℝ)) :=
    ⟨fun i => ((back_meas (F := fun y => Polynomial.p (Polynomial.dotted (S t) a) y i)
      (back_continuous_p _ i) (hX t)).aemeasurable.div_const _).aestronglyMeasurable,
      ((hone t ht).2.first 2 (by simp)).2⟩
  have hrS (t : ℝ) (ht : 1 ≤ t) : BackSize G v P M 2 (fun x => Polynomial.r (S t) (F.X t x))
      (d*t^(1/4:ℝ)*ell t) :=
    ⟨fun i => back_meas (F := fun y => Polynomial.r (S t) y i) (back_continuous_r _ i) (hX t),((hone t ht).2.second 2 (by simp)).1⟩
  have hdrS (t : ℝ) (ht : 1 ≤ t) : BackSize G v P M 2
      (fun x i => Polynomial.dotR (S t) a (F.X t x) i / v i) (d*t^(1/4:ℝ)*ell t) :=
    ⟨fun i => ((back_meas (F := fun y => Polynomial.dotR (S t) a y i)
      (back_continuous_dotR _ a i) (hX t)).aemeasurable.div_const _).aestronglyMeasurable,
      ((hone t ht).2.second 2 (by simp)).2⟩
  have hsum (t : ℝ) (ht : 1 ≤ t) : cl (fun x i => Polynomial.p (S t) (F.X t x) i +
      Polynomial.r (S t) (F.X t x) i) = cl (fun x => Polynomial.p (S t) (F.X t x)) +
        cl (fun x => Polynomial.r (S t) (F.X t x)) :=
    back_class_add (hsz (hpS t ht)).1 (hsz (hrS t ht)).1
  have he (t : ℝ) (ht : 1 ≤ t) : cl (fun x => backRest (S t) (F.X t x) (F.g t x)) = cl (F.g t) -
      (cl (fun x => Polynomial.p (S t) (F.X t x)) + cl (fun x => Polynomial.r (S t) (F.X t x))) := by
    rw [← hsum t ht]
    exact back_class_sub (hpaths t ht).2.2
      ((hsz (hpS t ht)).1.add (hsz (hrS t ht)).1)
  have hey (t : ℝ) (ht : 1 ≤ t) := (hpart t ht).2.2 _
    (back_size_norm hw hv hM (hsz (hrest t ht)).1)
  have htot (t : ℝ) (ht : 1 ≤ t) :
      MemLp (fun z : Fin k × Ω => backTotal (S t) (Q t) (F.X t z.2) (F.g t z.2) z.1) 2
        (local' G v P M) ∧
      cl (fun x => backPr (S t) (Q t) (F.X t x)) + cl (fun x => backPe (S t) (Q t) t (F.X t x) (F.g t x)) +
        cl (fun x => backDet (S t) (Q t) (F.g t x)) +
        cl (fun x => backPoly (S t) (Q t) t (F.X t x) (F.g t x)) +
        cl (fun x => backBad (S t) (Q t) t (F.X t x) (F.g t x)) =
      cl (fun x => backTotal (S t) (Q t) (F.X t x) (F.g t x)) := by
    have h₁ := (hsz (hpart t ht).1).1
    have h₂ := (hsz (hey t ht).1).1
    have h₃ := (hsz (hey t ht).2.1).1
    have h₄ := (hsz (hey t ht).2.2).1
    have h₅ := (hsz (hpart t ht).2.1).1
    have h : (fun x : Ω => backTotal (S t) (Q t) (F.X t x) (F.g t x)) = fun x i =>
        backPr (S t) (Q t) (F.X t x) i + backPe (S t) (Q t) t (F.X t x) (F.g t x) i +
        backDet (S t) (Q t) (F.g t x) i + backPoly (S t) (Q t) t (F.X t x) (F.g t x) i +
        backBad (S t) (Q t) t (F.X t x) (F.g t x) i := by
      funext x i
      exact (back_total (S t) (Q t) t (F.X t x) (F.g t x) i).symm
    constructor
    · have h' := (((h₁.add h₂).add h₃).add h₄).add h₅
      refine h'.ae_eq (.of_forall fun z => ?_)
      exact back_total (S t) (Q t) t (F.X t z.2) (F.g t z.2) z.1
    · rw [h]
      refine .symm ((back_class_add (((h₁.add h₂).add h₃).add h₄) h₅).trans (congrArg (· + _) ?_))
      refine (back_class_add ((h₁.add h₂).add h₃) h₄).trans (congrArg (· + _) ?_)
      refine (back_class_add (h₁.add h₂) h₃).trans (congrArg (· + _) ?_)
      exact back_class_add h₁ h₂
  have hC' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : C*x*y ≤ D*x*y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₁ hx) hy
  have hd' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : d*x*y ≤ D*x*y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD₃ hx) hy
  have hpow {t : ℝ} (ht : 1 ≤ t) (q : ℝ) : 0 ≤ t^q := Real.rpow_nonneg (zero_le_one.trans ht) q
  have hl {t : ℝ} (ht : 1 ≤ t) : 0 ≤ ell t := zero_le_one.trans (hell ht)
  obtain ⟨V,hV⟩ : ∃ V : Hessians E D (fun t => cl (F.g (max t 1)) -
      (cl (fun x => Polynomial.p (S (max t 1)) (F.X (max t 1) x)) +
        cl (fun x => Polynomial.r (S (max t 1)) (F.X (max t 1) x)))),
      ∀ t, V.total t = cl (fun x => backTotal (S (max t 1)) (Q (max t 1)) (F.X (max t 1) x)
        (F.g (max t 1) x)) := by
    refine ⟨{
      pr := fun t => cl (fun x => backPr (S (max t 1)) (Q (max t 1)) (F.X (max t 1) x))
      pe := fun t => cl (fun x => backPe (S (max t 1)) (Q (max t 1)) (max t 1) (F.X (max t 1) x)
        (F.g (max t 1) x))
      det := fun t => cl (fun x => backDet (S (max t 1)) (Q (max t 1)) (F.g (max t 1) x))
      poly := fun t => cl (fun x => backPoly (S (max t 1)) (Q (max t 1)) (max t 1) (F.X (max t 1) x)
        (F.g (max t 1) x))
      bad := fun t => cl (fun x => backBad (S (max t 1)) (Q (max t 1)) (max t 1) (F.X (max t 1) x)
        (F.g (max t 1) x))
      first := fun t ht => ?_
      second := fun t ht => ?_
      cube := fun t ht => ?_
      good := fun t ht => ?_
      tail := fun t ht => ?_ },fun t => (htot _ (le_max_right _ _)).2⟩
    · simp only [max_eq_left ht]
      exact (hsz (hpart t ht).1).2.trans (hC' (hpow ht _) (hl ht))
    · simp only [max_eq_left ht]
      rw [← he t ht]
      exact (hsz (hey t ht).1).2.trans (hC' (hpow ht _) (norm_nonneg _))
    · simp only [max_eq_left ht]
      rw [← he t ht]
      refine (hsz (hey t ht).2.1).2.trans (mul_le_mul_of_nonneg_right (hC' (hpow ht _) (hl ht)) ?_)
      exact add_nonneg (hpow ht _) (norm_nonneg _)
    · simp only [max_eq_left ht]
      rw [← he t ht]
      exact (hsz (hey t ht).2.2).2.trans (hC' (hpow ht _) (add_nonneg (hpow ht _) (norm_nonneg _)))
    · simp only [max_eq_left ht]
      exact (hsz (hpart t ht).2.1).2.trans (mul_le_mul_of_nonneg_right hD₁ (hpow ht _))
  have hVc : Continuous V.total := by
    rw [show V.total = _ from funext hV]
    exact hcont
  have hVf : IntegrableOn V.total (Ioi 1) := by
    have hi := (source_int.const_mul (32*D)).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-11/8:ℝ) < -1) one_pos).const_mul (32*D*m))
    refine Integrable.mono' hi hVc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 1 ≤ t := le_of_lt ht
    refine (V.estimate hD₄ ht).trans ?_
    simp only [max_eq_left ht,Pi.add_apply]
    rw [← he t ht]
    have h := mul_le_mul_of_nonneg_left (hsz (hrest t ht)).2
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hD₄) (hpow ht (-11/8)))
    linarith
  have hQs (t : ℝ) (i j : Fin k) : Q t j i = Q t i j :=
    back_square_symm G T t (fun i j => freeResolvent_symm hs.heat t i j) i j
  have hop (t : ℝ) : ∃ B : E →L[ℝ] E, ‖B‖ ≤ c₁*(max t 1)^(-2:ℝ) ∧ ∀ f, B f =ᵐ[local' G v P M]
      fun z => ∑ j, G.w j * Q (max t 1) z.1 j * f (j,z.2) := by
    have hk := hc₁ G hs (max t 1) (le_max_right _ _)
    refine back_operator hw hv hM (fun i j => ?_) (hQs _) (mul_nonneg hc₀ (hpow (le_max_right _ _) _))
      hk.rowH hk.colH
    exact Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hw l).le (hk.nonneg i l)) (hk.nonneg l j)
  choose Hop hHn hHk using hop
  have hco (t : ℝ) := back_cond hw hv hM (P := P) (F.past (max t 1)) (F.le _)
  choose Co hCn hCk using hco
  let term : Ω → Fin k → ℝ := fun x i => Polynomial.p (final G κ β) (F.Φ x) i +
    Polynomial.r (final G κ β) (F.Φ x) i
  have hterm : cl term =ᵐ[local' G v P M] fun z => term z.2 z.1 := back_class hend
  have hsite {f : E} {g : Ω → Fin k → ℝ} (h : f =ᵐ[local' G v P M] fun z => g z.2 z.1) :
      ∀ i, (fun x => f (i,x)) =ᵐ[P] fun x => g x i := (back_ae hw hv hM).mp h
  have hmom (q : ℕ) (t : ℝ) (ht : 1 ≤ t) (i : Fin k) := ((F.moments q i).choose_spec t ht).1
  refine ⟨{
    X := fun t => cl (F.X (max t 1))
    Y := fun t => cl (F.Y (max t 1))
    g := fun t => cl (F.g (max t 1))
    p := fun t => cl (fun x => Polynomial.p (S (max t 1)) (F.X (max t 1) x))
    r := fun t => cl (fun x => Polynomial.r (S (max t 1)) (F.X (max t 1) x))
    dp := fun t => cl (fun x i => Polynomial.p (Polynomial.dotted (S (max t 1)) a)
      (F.X (max t 1) x) i / v i)
    dr := fun t => cl (fun x i => Polynomial.dotR (S (max t 1)) a (F.X (max t 1) x) i / v i)
    H := Hop
    J := fun t u => M⁻¹ * ∫ x, Polynomial.mixedDot (S (max t 1)) (Q (max t 1)) a
      (fun i => F.Y (max t 1) x i + u*(F.X (max t 1) x i - F.Y (max t 1) x i)) ∂P
    cond := Co
    terminal := cl term
    V := V
    contraction := fun t _ => hCn t
    martingale := fun t ht => ?_
    adapted := fun t ht => ?_
    ito := fun t ht => ?_
    sameNoise := fun t ht => ?_
    continuous := hVc
    finite := hVf
    coef := hD₄
    row := fun t ht => ?_
    first := fun t ht => ?_
    firstDot := fun t ht => ?_
    second := fun t ht => ?_
    secondDot := fun t ht => ?_
    mixed := fun t ht => ?_
    segment := fun t ht => ?_
    gradient := fun t ht => ?_ },?_⟩
  · -- martingale
    have hC := hCk t (cl term)
    simp only [max_eq_left ht] at hC ⊢
    apply Lp.ext
    refine (back_ae hw hv hM).mpr fun i => ?_
    filter_upwards [hC i,condExp_congr_ae (m := F.past t) (hsite hterm i),F.gradient t ht i,
      hsite (back_class (hpaths t ht).2.2) i] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₄,h₃]
  · -- adapted
    have hC := hCk t (cl (fun x => Polynomial.p (S t) (F.X t x)) + cl (fun x => Polynomial.r (S t) (F.X t x)))
    simp only [max_eq_left ht] at hC ⊢
    rw [← hsum t ht] at hC ⊢
    have hc : cl (fun x i => Polynomial.p (S t) (F.X t x) i + Polynomial.r (S t) (F.X t x) i)
        =ᵐ[local' G v P M] fun z => Polynomial.p (S t) (F.X t z.2) z.1 +
          Polynomial.r (S t) (F.X t z.2) z.1 :=
      back_class (f := fun x i => Polynomial.p (S t) (F.X t x) i + Polynomial.r (S t) (F.X t x) i)
        ((hsz (hpS t ht)).1.add (hsz (hrS t ht)).1)
    apply Lp.ext
    refine (back_ae hw hv hM).mpr fun i => ?_
    have hm : Measurable[F.past t] (F.X t) :=
      @measurable_pi_iff _ _ _ (F.past t) _ _ |>.mpr fun j => (F.adapted t ht j).1.measurable
    have hs' : StronglyMeasurable[F.past t] fun x => Polynomial.p (S t) (F.X t x) i +
        Polynomial.r (S t) (F.X t x) i :=
      (((back_continuous_p (S t) i).add (back_continuous_r (S t) i)).measurable.comp hm).stronglyMeasurable
    have hi := (back_site_integrable (hpS t ht) i).add (back_site_integrable (hrS t ht) i)
    have hcond := condExp_of_stronglyMeasurable (F.le t) hs' hi
    have hc := hsite (g := fun x i => Polynomial.p (S t) (F.X t x) i +
      Polynomial.r (S t) (F.X t x) i) hc i
    filter_upwards [hC i,condExp_congr_ae (m := F.past t) hc,hc] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃,hcond]
  · -- ito
    have hfin : IntegrableOn V.total (Ioi t) := hVf.mono_set (Ioi_subset_Ioi ht)
    have := back_finite (G := G) (v := v) (P := P) (M := M)
    have hI := back_integral (φ := fun s z => backTotal (S (max s 1)) (Q (max s 1))
      (F.X (max s 1) z.2) (F.g (max s 1) z.2) z.1) measurableSet_Ioi hjoint hfin fun s _ =>
        (Filter.EventuallyEq.of_eq (congrArg (fun f : E => (f : Fin k × Ω → ℝ)) (hV s))).trans
          (back_class (f := fun x => backTotal (S (max s 1)) (Q (max s 1)) (F.X (max s 1) x)
            (F.g (max s 1) x)) (htot _ (le_max_right _ _)).1)
    have hC := hCk t (cl term - (cl (fun x => Polynomial.p (S (max t 1)) (F.X (max t 1) x)) +
      cl (fun x => Polynomial.r (S (max t 1)) (F.X (max t 1) x))) + ∫ s in Ioi t, V.total s)
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine (back_ae hw hv hM).mpr fun i => ?_
    simp only [max_eq_left ht] at hC ⊢
    refine (hC i).trans ((condExp_congr_ae ?_).trans (F.backward t ht i))
    have h₁ := Lp.coeFn_add (cl term - (cl (fun x => Polynomial.p (S t) (F.X t x)) +
      cl (fun x => Polynomial.r (S t) (F.X t x)))) (∫ s in Ioi t, V.total s)
    have h₂ := Lp.coeFn_sub (cl term) (cl (fun x => Polynomial.p (S t) (F.X t x)) +
      cl (fun x => Polynomial.r (S t) (F.X t x)))
    have h₃ := Lp.coeFn_add (cl (fun x => Polynomial.p (S t) (F.X t x)))
      (cl (fun x => Polynomial.r (S t) (F.X t x)))
    have h₄ := back_class (f := fun x => Polynomial.p (S t) (F.X t x)) (hsz (hpS t ht)).1
    have h₅ := back_class (f := fun x => Polynomial.r (S t) (F.X t x)) (hsz (hrS t ht)).1
    have h : ∀ᵐ z ∂local' G v P M, (cl term - (cl (fun x => Polynomial.p (S t) (F.X t x)) +
        cl (fun x => Polynomial.r (S t) (F.X t x))) + ∫ s in Ioi t, V.total s : E) z =
        term z.2 z.1 - (Polynomial.p (S t) (F.X t z.2) z.1 + Polynomial.r (S t) (F.X t z.2) z.1) +
          ∫ s in Ioi t, backTotal (S (max s 1)) (Q (max s 1)) (F.X (max s 1) z.2)
            (F.g (max s 1) z.2) z.1 := by
      filter_upwards [h₁,h₂,h₃,h₄,h₅,hI,hterm] with z e₁ e₂ e₃ e₄ e₅ e₆ e₇
      rw [e₁,Pi.add_apply,e₂,Pi.sub_apply,e₃,Pi.add_apply,e₆,e₇]
      exact congrArg₂ (fun a b => term z.2 z.1 - (a+b) + _) e₄ e₅
    filter_upwards [(back_ae hw hv hM).mp h i] with x hx
    rw [hx]
    refine congrArg (term x i - (Polynomial.p (S t) (F.X t x) i + Polynomial.r (S t) (F.X t x) i) + ·) ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs : 1 ≤ s := ht.trans (le_of_lt hs)
    simp only [max_eq_left hs]
    rfl
  · -- same noise
    have hb := back_coupling hs F (B := Hop) (fun s hs f => by
      have h := hHk s f
      simp only [max_eq_left hs] at h
      exact h) t ht
    simp only [max_eq_left ht]
    refine hb.trans (congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_))
    simp only [max_eq_left hs.1.le]
    rfl
  · have h := hHn t
    rw [max_eq_left ht] at h
    exact h.trans (mul_le_mul_of_nonneg_right hD₂ (hpow ht _))
  · simp only [max_eq_left ht]
    exact (hsz (hpS t ht)).2.trans (mul_le_mul_of_nonneg_right hD₃ (hpow ht _))
  · simp only [max_eq_left ht]
    exact (hsz (hdpS t ht)).2.trans (mul_le_mul_of_nonneg_right hD₃ (hpow ht _))
  · simp only [max_eq_left ht]
    exact (hsz (hrS t ht)).2.trans (hd' (hpow ht _) (hl ht))
  · simp only [max_eq_left ht]
    exact (hsz (hdrS t ht)).2.trans (hd' (hpow ht _) (hl ht))
  · -- mixed
    have hb := hHk t
    simp only [max_eq_left ht] at hb ⊢
    simp only [one_mul,add_sub_cancel]
    exact back_mixed (S t) (Q t) hw hv hM rfl (hQs t) (hX t) (hone t ht).2 (Hop t) hb
  · simp only [max_eq_left ht]
    exact (back_segment (S t) (Q t) hw hv hM (hX t) (hY t) (fun q i => (hmom q t ht i).1)
      (fun q i => (hmom q t ht i).2.1) fun u hu => ((H t ht).1 u hu).2).1
  · intro u hu
    simp only [max_eq_left ht]
    obtain ⟨w,h₁,h₂⟩ := (back_segment (S t) (Q t) hw hv hM (hX t) (hY t) (fun q i => (hmom q t ht i).1)
      (fun q i => (hmom q t ht i).2.1) fun u hu => ((H t ht).1 u hu).2).2 u hu
    refine ⟨w,h₁,?_⟩
    have h₃ := h₂ _ (back_size_norm hw hv hM ((hpaths t ht).1.sub (hpaths t ht).2.1))
    rw [show backLp G v P M (fun z i => F.X t z i - F.Y t z i) = cl (F.X t) - cl (F.Y t) from
      back_class_sub (hpaths t ht).1 (hpaths t ht).2.1] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_right (hd' (hpow ht _) (hl ht)) (norm_nonneg _))
  · exact {
      paths := fun t ht => by
        simp only [max_eq_left ht]
        exact ⟨back_class (hpaths t ht).1,back_class (hpaths t ht).2.1,back_class (hpaths t ht).2.2⟩
      polynomials := fun t ht => by
        simp only [max_eq_left ht]
        exact ⟨back_class (f := fun x => Polynomial.p (S t) (F.X t x)) (hsz (hpS t ht)).1,
          back_class (f := fun x => Polynomial.r (S t) (F.X t x)) (hsz (hrS t ht)).1,
          back_class (f := fun x i => Polynomial.p (Polynomial.dotted (S t) a) (F.X t x) i / v i)
            (hsz (hdpS t ht)).1,
          back_class (f := fun x i => Polynomial.dotR (S t) a (F.X t x) i / v i) (hsz (hdrS t ht)).1⟩
      kernel := fun t ht f => by
        have h := hHk t f
        simp only [max_eq_left ht] at h
        exact h
      mixed := fun t ht u _ => by simp only [max_eq_left ht]; rfl }

end BackMain

end Ordered.Profile.Built
end
